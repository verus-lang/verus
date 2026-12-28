//! The hand-over check after monomorphization, in the erased compilation (see the module
//! comment of `mir_handover`).
//!
//! The walk starts at each verified function that has no type parameters, and at each verified
//! generic function with its type parameters as they are (where it follows the uses of verified
//! code with arguments that do not depend on them), and follows the verified code that it reaches,
//! as instances with concrete type arguments. Each instance's MIR (the pre-optimization MIR of a
//! function of this crate, the optimized MIR of another crate's generic function) is substituted
//! and normalized with the instance's arguments, and checked by the same per-site rules as in the
//! verification pass, which find a call's callee with `Instance::try_resolve`. A callee that Verus
//! verifies, a verified `Drop` impl that a drop runs, a closure that verified code makes or calls
//! and a function value of a verified function are further instances to check.

use super::*;
use std::collections::VecDeque;

/// How many instances the walk visits before it gives up
const MAX_INSTANCES: usize = 50_000;

#[derive(Default)]
pub(super) struct Work<'tcx> {
    queue: VecDeque<Instance<'tcx>>,
    /// each instance that was queued, with the instance whose body used it, the span of the use,
    /// and its depth
    seen: HashMap<Instance<'tcx>, (Option<Instance<'tcx>>, Span, usize)>,
    /// the instance being checked
    current: Option<Instance<'tcx>>,
    /// each use of an instance: the instance whose body has it, the span, the instance
    edges: Vec<(Option<Instance<'tcx>>, Span, Instance<'tcx>)>,
    /// the instances whose findings are reported at their own sites although they have type
    /// arguments: the generic functions (and closures in them) that the walk checks at their own
    /// type parameters, by their identity arguments, and the mono items that the walk did not
    /// reach
    generic_roots: HashSet<Instance<'tcx>>,
    /// the mono items of this crate that rustc generates code for and that Verus does not verify,
    /// scanned for the verified code that they run (see `check_mono_items`)
    codegen_roots: HashSet<Instance<'tcx>>,
    /// the verified mono items that the walk did not reach
    unreached: HashSet<Instance<'tcx>>,
    /// the instances of functions that Verus does not verify that the bodies use, in the order of
    /// the uses
    noted: Vec<Instance<'tcx>>,
}

/// The start of the messages about what the walk cannot follow (the use is an error, not an
/// acceptance)
const CANNOT_FOLLOW: &str = "Verus cannot follow";

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// Queues the verified function (or closure, or async block) `def` with the generic
    /// arguments `args`, which must be concrete (a use with a type parameter in a generic root
    /// is not an instance: the instances of the generic function are walked where they are made)
    pub(super) fn enqueue(&self, def: DefId, args: GenericArgsRef<'tcx>) -> R {
        let tcx = self.tcx;
        let args = tcx.erase_and_anonymize_regions(args);
        let args = match tcx
            .try_normalize_erasing_regions(self.typing_env(), Unnormalized::new_wip(args))
        {
            Ok(args) if !args.has_non_region_param() && !args.has_non_region_infer() => args,
            _ if self.generic_root.get() => return Ok(()),
            _ => {
                return Err(Why::new(format!(
                    "{CANNOT_FOLLOW} a use of `{}` whose generic arguments could not be resolved: the code that it runs is not examined",
                    tcx.def_path_str(def)
                )));
            }
        };
        // A trait method that the use names (a path of the trait's method as a function value,
        // or code that rustc inlined from such a use) is a declaration: it has no MIR. The impl
        // that the type arguments select is the code that runs.
        if tcx.trait_of_assoc(def).is_some() {
            match self.resolved_callee(def, args) {
                Some((d, a)) if d != def && self.handed_to(d) == HandedTo::Verified => {
                    return self.enqueue(d, a);
                }
                Some((d, _)) if d == def => {}
                _ => {
                    return Err(Why::new(format!(
                        "{CANNOT_FOLLOW} a use of the trait method `{}` whose impl is not known here, or is not verified: the code that it runs is not examined",
                        tcx.def_path_str(def)
                    )));
                }
            }
        }
        let inst = Instance::new_raw(def, args);
        let closures = {
            let mut work = self.mono.as_ref().expect("mono").borrow_mut();
            let from = work.current;
            work.edges.push((from, self.span.get(), inst));
            if work.seen.contains_key(&inst) {
                return Ok(());
            }
            // The limits, as rustc's collector has them: how often a function is on the chain
            // of uses, the length of the types, and in total the number of instances
            let depth = from.map_or(0, |c| work.seen[&c].2 + 1);
            let mut on_chain = 0;
            let mut cur = from;
            while let Some(c) = cur {
                on_chain += (c.def_id() == def) as usize;
                cur = work.seen[&c].0;
            }
            let type_len: usize = args.iter().map(|a| a.walk().count()).sum();
            if work.seen.len() >= MAX_INSTANCES
                || on_chain > tcx.recursion_limit().0
                || type_len > tcx.type_length_limit().0
            {
                return Err(Why::new(format!(
                    "{CANNOT_FOLLOW} the instantiations of `{}` (a chain of uses of verified functions that is too long or has types that are too big): the code beyond it is not examined",
                    tcx.def_path_str(def)
                )));
            }
            work.seen.insert(inst, (from, self.span.get(), depth));
            work.queue.push_back(inst);
            // (a closure among the type arguments is code that runs with them)
            args.iter()
                .flat_map(|a| a.walk())
                .filter_map(|a| self.closure_in(a))
                .collect::<Vec<_>>()
        };
        closures.into_iter().try_for_each(|(d, cargs)| self.enqueue(d, cargs))
    }

    /// The closure, async block or coroutine closure that the generic argument `a` is, if
    /// Verus verifies the function that defines it
    pub(super) fn closure_in(
        &self,
        a: rustc_middle::ty::GenericArg<'tcx>,
    ) -> Option<(DefId, GenericArgsRef<'tcx>)> {
        match a.as_type()?.kind() {
            TyKind::Closure(d, cargs)
            | TyKind::Coroutine(d, cargs)
            | TyKind::CoroutineClosure(d, cargs)
                if self.handed_to(*d) == HandedTo::Verified =>
            {
                Some((*d, *cargs))
            }
            _ => None,
        }
    }

    /// The closures among the types of `tys` (and the types in them) that verified code defines:
    /// instances to check (the function that gets one may call it)
    pub(super) fn enqueue_closures_in(&self, tys: impl Iterator<Item = Ty<'tcx>>) -> R {
        let found: Vec<_> = tys.flat_map(|t| t.walk()).filter_map(|a| self.closure_in(a)).collect();
        found.into_iter().try_for_each(|(d, cargs)| self.enqueue(d, cargs))
    }

    /// `record_use` in the check after monomorphization: the use of the verified function
    /// `callee` with the generic arguments `cargs` is an instance to check. A method that an impl
    /// selects may have type parameters of its own, which `cargs` does not have: its instances
    /// are those among the mono items.
    pub(super) fn enqueue_use(&self, callee: DefId, cargs: GenericArgsRef<'tcx>) -> R {
        let tcx = self.tcx;
        // (a constructor runs no code)
        if matches!(tcx.def_kind(callee), DefKind::Ctor(..)) {
            return Ok(());
        }
        if cargs.len() < tcx.generics_of(callee).count() {
            if tcx.generics_of(callee).own_requires_monomorphization() {
                return Ok(());
            }
            let args = rustc_middle::ty::GenericArgs::for_item(tcx, callee, |param, _| {
                cargs.get(param.index as usize).copied().unwrap_or(tcx.lifetimes.re_erased.into())
            });
            return self.enqueue(callee, args);
        }
        self.enqueue(callee, cargs)
    }

    /// A use of the function `callee`, which Verus does not verify, with the generic arguments
    /// `cargs`: not checked itself, but a mono item whose verified code is reported at this use
    /// (the walk records the use only)
    pub(super) fn note_unverified_use(&self, callee: DefId, cargs: GenericArgsRef<'tcx>) {
        let tcx = self.tcx;
        if self.generic_root.get() {
            return;
        }
        let Ok(args) = tcx.try_normalize_erasing_regions(
            self.typing_env(),
            Unnormalized::new_wip(tcx.erase_and_anonymize_regions(cargs)),
        ) else {
            return;
        };
        if args.has_non_region_param() || args.has_non_region_infer() {
            return;
        }
        let mut work = self.mono.as_ref().expect("mono").borrow_mut();
        let from = work.current;
        let inst = Instance::new_raw(callee, args);
        work.edges.push((from, self.span.get(), inst));
        work.noted.push(inst);
    }

    /// The findings to report, from those in the bodies of the instances: a finding in an instance
    /// that has no type parameters is at the site. A finding in an instance of a generic function
    /// (or of code that it reaches) is at each use of that instance in an instance that has none:
    /// the instantiation that makes the code hand the pointer over, with where it does.
    pub(super) fn report(
        &self,
        found_in: Vec<(Instance<'tcx>, Vec<HandoverFinding>)>,
    ) -> Vec<HandoverFinding> {
        let tcx = self.tcx;
        let work = self.mono.as_ref().expect("mono").borrow();
        let mut out = vec![];
        let n_in: usize = found_in.iter().map(|(_, fs)| fs.len()).sum();
        let mut n_direct = 0;
        // (a finding in code that does not depend on a type parameter is at its site; so is one
        // that says the walk could not follow the code)
        let found_in: Vec<(Instance<'tcx>, Vec<HandoverFinding>)> = found_in
            .into_iter()
            .filter_map(|(inst, fs)| {
                let direct = !self.is_generic(inst) || work.generic_roots.contains(&inst);
                let (here, rest): (Vec<_>, Vec<_>) =
                    fs.into_iter().partition(|f| direct || f.msg.starts_with(CANNOT_FOLLOW));
                n_direct += here.len();
                out.extend(here.into_iter().map(|f| {
                    if work.unreached.contains(&inst) {
                        HandoverFinding {
                            help: f.help,
                            span: f.span,
                            msg: format!(
                                "{} (in `{inst}`, which rustc generates code for and which the check of the verified code did not reach by a use)",
                                f.msg
                            ),
                        }
                    } else {
                        f
                    }
                }));
                (!rest.is_empty()).then_some((inst, rest))
            })
            .collect();
        // (the instances with a finding in them, or in one that they use)
        let mut tainted: HashSet<Instance<'tcx>> = found_in.iter().map(|(i, _)| *i).collect();
        loop {
            let mut changed = false;
            for (from, _, to) in work.edges.iter() {
                if let Some(from) = from
                    && tainted.contains(to)
                {
                    changed |= tainted.insert(*from);
                }
            }
            if !changed {
                break;
            }
        }
        // the first finding that `inst` or the instances that it uses lead to
        let first = |inst: Instance<'tcx>| -> Option<(Instance<'tcx>, &HandoverFinding)> {
            let mut seen = HashSet::new();
            let mut todo = vec![inst];
            while let Some(i) = todo.pop() {
                if !seen.insert(i) {
                    continue;
                }
                if let Some((_, fs)) = found_in.iter().find(|(j, _)| *j == i) {
                    return fs.first().map(|f| (i, f));
                }
                todo.extend(
                    work.edges
                        .iter()
                        .rev()
                        .filter(|(f, _, t)| *f == Some(i) && tainted.contains(t))
                        .map(|(_, _, t)| *t),
                );
            }
            None
        };
        let mut done = HashSet::new();
        // the instances whose first finding some use reports
        let mut covered: HashSet<Instance<'tcx>> = HashSet::new();
        // (a use with no instance is a root's: an impl that inherits a default method)
        // (a mono item that a use reaches is reported at that use)
        let used: HashSet<Instance<'tcx>> = work.edges.iter().map(|(_, _, t)| *t).collect();
        let reports_at = |from: &Instance<'tcx>| {
            !self.is_generic(*from)
                || (work.generic_roots.contains(from)
                    && !(work.codegen_roots.contains(from) && used.contains(from)))
        };
        for (from, span, to) in work.edges.iter() {
            if from.as_ref().is_none_or(|from| reports_at(from))
                && self.is_generic(*to)
                && tainted.contains(to)
                && let Some((inst, f)) = first(*to)
                && done.insert((*span, *to))
            {
                covered.insert(inst);
                let place = tcx.sess.source_map().span_to_diagnostic_string(f.span);
                // (the use is in a function that rustc generates code for, with its own type
                // arguments: say which)
                let mut via = String::new();
                if inst != *to {
                    via += &format!(" through `{to}`");
                }
                if let Some(from) = from
                    && work.codegen_roots.contains(from)
                {
                    via += &format!(
                        ", in `{from}`, a function that rustc generates code for with these type arguments"
                    );
                }
                out.push(HandoverFinding {
                    help: f.help,
                    span: *span,
                    msg: format!(
                        "{} (in `{inst}`, which this use instantiates{via}; the pointer is handed over at {place})",
                        f.msg
                    ),
                });
            }
        }
        // Every finding is reported: a use is where a finding is reported when there is one,
        // and the finding's own site otherwise (no use that reports leads to the instance, for
        // example when only a function pointer or a `dyn` method, which the walk does not
        // follow, reaches it)
        let mut n_site = 0;
        for (inst, fs) in found_in.iter() {
            for (k, f) in fs.iter().enumerate() {
                if k == 0 && covered.contains(inst) {
                    continue;
                }
                n_site += 1;
                out.push(HandoverFinding {
                    help: f.help,
                    span: f.span,
                    msg: format!("{} (in the instance `{inst}`)", f.msg),
                });
            }
        }
        debug_assert_eq!(
            n_in,
            n_direct + n_site + covered.len(),
            "each finding is reported, at a use or at its site"
        );
        out.sort_by_key(|f| (f.span.lo(), f.span.hi()));
        out
    }

    /// Whether the instance `inst` has type arguments (a closure counts by its function)
    fn is_generic(&self, inst: Instance<'tcx>) -> bool {
        let root = self.tcx.typeck_root_def_id(inst.def_id());
        self.tcx.generics_of(root).requires_monomorphization(self.tcx)
    }
}

/// Whether a function was asked for whose MIR is not available (so that the note about MIR is
/// only given for the errors that it explains)
static MIR_MISSING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Overrides `is_mir_available` to record that a function that has a body has no MIR
pub(crate) fn watch_missing_mir(providers: &mut rustc_middle::util::Providers) {
    fn missing<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) {
        if matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
            && tcx.intrinsic(def).is_none()
            && !tcx.is_foreign_item(def)
        {
            MIR_MISSING.store(true, std::sync::atomic::Ordering::Relaxed);
        }
    }
    providers.queries.is_mir_available = |tcx, def| {
        let available =
            (rustc_interface::DEFAULT_QUERY_PROVIDERS.queries.is_mir_available)(tcx, def);
        if !available {
            missing(tcx, def.to_def_id());
        }
        available
    };
    providers.extern_queries.is_mir_available = |tcx, def| {
        let available =
            (rustc_interface::DEFAULT_QUERY_PROVIDERS.extern_queries.is_mir_available)(tcx, def);
        if !available {
            missing(tcx, def);
        }
        available
    };
}

/// In a run that generates no code, rustc's collector would start at no function (it takes the
/// functions that the crate exports, which it computes only when it generates code). Overrides
/// `is_reachable_non_generic` to answer there as it does in a run that generates code, so that
/// the same functions are the roots in both: the entry point, and the non-generic functions that
/// the crate exports (those that a crate that uses it can reach).
pub(crate) fn collect_as_compile(providers: &mut rustc_middle::util::Providers) {
    providers.queries.is_reachable_non_generic = |tcx, def| {
        if (rustc_interface::DEFAULT_QUERY_PROVIDERS.queries.is_reachable_non_generic)(tcx, def) {
            return true;
        }
        if tcx.sess.opts.output_types.should_codegen() {
            return false;
        }
        // (as `reachable_non_generics` selects, with the export level of the crate types)
        let did = def.to_def_id();
        if !tcx.reachable_set(()).contains(&def) {
            return false;
        }
        match tcx.def_kind(did) {
            DefKind::Fn | DefKind::AssocFn
                if tcx.constness(did) == rustc_hir::Constness::Const { always: true } =>
            {
                return false;
            }
            DefKind::Fn | DefKind::Static { .. } => {}
            DefKind::AssocFn if tcx.impl_of_assoc(did).is_some() => {}
            _ => return false,
        }
        if tcx.generics_of(did).requires_monomorphization(tcx)
            || Instance::mono(tcx, did).def.requires_inline(tcx)
            || tcx.cross_crate_inlinable(did)
        {
            return false;
        }
        let rlib = tcx.crate_types().iter().any(|t| {
            matches!(t, rustc_structures::CrateType::Rlib | rustc_structures::CrateType::Dylib)
        });
        rlib || tcx.codegen_fn_attrs(did).contains_extern_indicator()
    };
}

/// The MIR of the closures and async blocks, kept when rustc makes it: rustc can take the body
/// from `mir_drops_elaborated_and_const_checked` (it computes the layout of a coroutine, which
/// optimizes its MIR) before the check runs, and a taken body cannot be read.
static SNAPSHOTS: std::sync::Mutex<Option<HashMap<rustc_span::def_id::LocalDefId, usize>>> =
    std::sync::Mutex::new(None);

pub(crate) fn forget_snapshots() {
    // (the bodies stay allocated: the session that made them ends with the process or the pass)
    *SNAPSHOTS.lock().unwrap() = None;
}

/// Overrides `mir_drops_elaborated_and_const_checked` to keep a copy of the body of each closure
/// and async block
pub(crate) fn snapshot_coroutine_mir(providers: &mut rustc_middle::util::Providers) {
    providers.queries.mir_drops_elaborated_and_const_checked = |tcx, def| {
        let steal = (rustc_interface::DEFAULT_QUERY_PROVIDERS
            .queries
            .mir_drops_elaborated_and_const_checked)(tcx, def);
        if matches!(tcx.def_kind(def), DefKind::Closure) && !steal.is_stolen() {
            let copy = Box::leak(Box::new(steal.borrow().clone()));
            // SAFETY: the pointer is read back only as `&'tcx Body<'tcx>` of the same session
            // (the map is emptied when a session starts); the copy is never freed
            SNAPSHOTS
                .lock()
                .unwrap()
                .get_or_insert_with(HashMap::new)
                .insert(def, copy as *const Body<'_> as usize);
        }
        steal
    };
}

/// The MIR that `mir_drops_elaborated_and_const_checked` made for `def`
fn local_mir<'tcx>(tcx: TyCtxt<'tcx>, def: rustc_span::def_id::LocalDefId) -> Body<'tcx> {
    let steal = tcx.mir_drops_elaborated_and_const_checked(def);
    if !steal.is_stolen() {
        return steal.borrow().clone();
    }
    let ptr = SNAPSHOTS.lock().unwrap().as_ref().and_then(|m| m.get(&def).copied());
    match ptr {
        // SAFETY: see `snapshot_coroutine_mir`
        Some(ptr) => unsafe { &*(ptr as *const Body<'tcx>) }.clone(),
        None => tcx.optimized_mir(def.to_def_id()).clone(),
    }
}

/// The path of `did` in the erased pass: made the same way as the verification pass makes it, but
/// not through the cache of the verification pass, whose def ids belong to another session
fn erased_path<'tcx>(tcx: TyCtxt<'tcx>, verus_items: &VerusItems, did: DefId) -> Path {
    crate::rust_to_vir_path::unchecked_def_id_to_vir_path(tcx, verus_items, did).unwrap_or_else(
        || {
            // (a def id without a path: no fact matches it)
            std::sync::Arc::new(vir::ast::PathX {
                krate: vir::ast::CrateId::Internal,
                segments: std::sync::Arc::new(vec![vir::ast::Segment::T(
                    std::sync::Arc::new(format!("{did:?}")),
                    0,
                )]),
            })
        },
    )
}

/// Compares the functions of the erased pass with the facts, by path and source line
/// (`VERUS_HANDOVER_KEYCHECK`)
fn key_check<'tcx>(tcx: TyCtxt<'tcx>, facts: &HandoverFacts, verus_items: &VerusItems, to: &str) {
    let mut found: HashMap<Path, String> = HashMap::new();
    let mut dup = 0;
    for local in tcx.hir_crate_items(()).definitions() {
        let did = local.to_def_id();
        if matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn) {
            let p = erased_path(tcx, verus_items, did);
            if found.insert(p, ident_line(tcx, did)).is_some() {
                dup += 1;
            }
        }
    }
    let mut by_line: HashMap<&String, Vec<&Path>> = HashMap::new();
    for (p, l) in found.iter() {
        by_line.entry(l).or_default().push(p);
    }
    let mut missing = vec![];
    let mut moved = vec![];
    let mut same = 0;
    for (p, line) in facts.lines.iter() {
        let info = facts.funs[p];
        if !info.exec {
            continue;
        }
        match found.get(p) {
            None => missing.push(format!(
                "{} ({line}); the erased pass has there: {:?}; raw paths {:?}",
                vir::ast_util::path_as_friendly_rust_name(p),
                by_line.get(line).map(|v| v
                    .iter()
                    .map(|q| vir::ast_util::path_as_friendly_rust_name(q))
                    .collect::<Vec<_>>()),
                (
                    p.segments.iter().map(|s| format!("{s:?}")).collect::<Vec<_>>(),
                    by_line.get(line).map(|v| v
                        .iter()
                        .map(|q| q.segments.iter().map(|s| format!("{s:?}")).collect::<Vec<_>>())
                        .collect::<Vec<_>>())
                )
            )),
            Some(l) if l != line => moved.push(format!(
                "{}: verification pass {line}, erased pass {l}",
                vir::ast_util::path_as_friendly_rust_name(p)
            )),
            Some(_) => same += 1,
        }
    }
    let exec_mode: HashMap<Path, DefId> = tcx
        .hir_crate_items(())
        .definitions()
        .map(|l| l.to_def_id())
        .filter(|d| matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn))
        .filter(|d| {
            #[allow(deprecated)]
            let attrs = tcx.get_all_attrs(*d);
            crate::attributes::get_mode(Mode::Exec, attrs) == Mode::Exec
        })
        .map(|d| (erased_path(tcx, verus_items, d), d))
        .collect();
    let extra: Vec<String> = found
        .iter()
        .filter(|(p, _)| !facts.funs.contains_key(*p) && exec_mode.contains_key(*p))
        .map(|(p, l)| format!("{} ({l})", vir::ast_util::path_as_friendly_rust_name(p)))
        .collect();
    let nonexec: Vec<String> = found
        .iter()
        .filter(|(p, _)| facts.funs.get(*p).is_some_and(|i| !i.exec))
        .map(|(p, l)| format!("{} ({l})", vir::ast_util::path_as_friendly_rust_name(p)))
        .collect();
    let mut out = String::new();
    use std::fmt::Write;
    writeln!(
        out,
        "keycheck: crate {}: {} erased fns ({dup} duplicate paths), {} exec facts of this crate: {same} match, {} missing, {} moved; {} exec-mode erased fns without a fact, {} erased fns that the facts call non-exec",
        tcx.crate_name(rustc_span::def_id::LOCAL_CRATE),
        found.len(),
        facts.lines.keys().filter(|p| facts.funs[*p].exec).count(),
        missing.len(),
        moved.len(),
        extra.len(),
        nonexec.len()
    )
    .unwrap();
    for (what, v) in [("missing", &missing), ("moved", &moved), ("no fact", &extra)] {
        for x in v.iter().take(200) {
            writeln!(out, "keycheck {what}: {x}").unwrap();
        }
    }
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(to) {
        use std::io::Write as _;
        let _ = f.write_all(out.as_bytes());
    }
}

/// The check in the erased pass: the findings
pub(crate) fn check_erased<'tcx>(tcx: TyCtxt<'tcx>, facts: &HandoverFacts) {
    let start = std::time::Instant::now();
    let verus_items = crate::verus_items::from_diagnostic_items(tcx);
    if let Ok(to) = std::env::var("VERUS_HANDOVER_KEYCHECK") {
        key_check(tcx, facts, &verus_items, &to);
    }
    let walk_start = std::time::Instant::now();
    let path_of = |d: DefId| erased_path(tcx, &verus_items, d);
    let mut cx = Cx {
        tcx,
        verus_items: &verus_items,
        funs: facts.funs.clone(),
        path_of: &path_of,
        compiling_vstd_as_core: facts.compiling_vstd_as_core,
        body_id: rustc_span::def_id::CRATE_DEF_ID.to_def_id(),
        in_bound_signature: std::cell::Cell::new(false),
        erasing: std::cell::RefCell::new(HashMap::new()),
        dyn_method_depth: std::cell::Cell::new(0),
        dyn_by_traits: std::cell::Cell::new(false),
        span: std::cell::Cell::new(rustc_span::DUMMY_SP),
        drop_coroutines: std::cell::RefCell::new(HashSet::new()),
        drop_coroutines_done: std::cell::RefCell::new(HashSet::new()),
        holds_coroutines: std::cell::RefCell::new(Vec::new()),
        mono: Some(Default::default()),
        generic_root: std::cell::Cell::new(false),
        only_queue: std::cell::Cell::new(false),
    };
    let mut findings = vec![];
    // the findings in the body of each instance, in the order of the walk
    let mut found_in: Vec<(Instance<'tcx>, Vec<HandoverFinding>)> = vec![];
    // The roots: the verified functions that have no type parameters
    for local in tcx.hir_body_owners() {
        let did: DefId = local.to_def_id();
        if matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn)
            && cx.is_verified_fn(did)
            && !tcx.generics_of(did).requires_monomorphization(tcx)
        {
            cx.span.set(tcx.def_span(did));
            if let Err(msg) =
                cx.enqueue(did, rustc_middle::ty::GenericArgs::identity_for_item(tcx, did))
            {
                findings.push(HandoverFinding {
                    span: tcx.def_span(did),
                    msg: msg.msg,
                    help: msg.help,
                });
            }
        }
    }
    // The default methods that a trait impl with no type parameters inherits: the impl's own
    // methods are roots above, and an inherited method runs with the impl's type as `Self`
    for imp in tcx.all_local_trait_impls(()).values().flatten() {
        let imp = imp.to_def_id();
        if tcx.generics_of(imp).requires_monomorphization(tcx) {
            continue;
        }
        let tr = tcx.impl_trait_ref(imp).instantiate_identity().skip_norm_wip();
        let Ok(ancestors) = tcx.trait_def(tr.def_id).ancestors(tcx, imp) else {
            continue;
        };
        for item in tcx.associated_items(tr.def_id).in_definition_order() {
            if !item.is_fn() || !is_exec_fn(tcx, item.def_id) {
                continue;
            }
            let Some(leaf) = ancestors.leaf_def(tcx, item.def_id) else {
                continue;
            };
            let m = leaf.item.def_id;
            // (one with its own type parameters is generic: a generic root below)
            if leaf.item.container_id(tcx) != tr.def_id
                || cx.handed_to(m) != HandedTo::Verified
                || tcx.generics_of(m).own_requires_monomorphization()
            {
                continue;
            }
            cx.span.set(tcx.def_span(imp));
            cx.mono.as_ref().expect("mono").borrow_mut().current = None;
            if let Err(msg) = cx.enqueue(m, tr.args) {
                findings.push(HandoverFinding {
                    span: tcx.def_span(imp),
                    msg: msg.msg,
                    help: msg.help,
                });
            }
        }
    }
    // The generic roots: each verified generic function, and the closures in it, at its own type
    // parameters (as the verification pass checks it), where the verified functions that it
    // uses with arguments that do not depend on its parameters are instances to check. The
    // function's instances with other arguments are walked where they are made.
    for local in tcx.hir_body_owners() {
        let did: DefId = local.to_def_id();
        let root = tcx.typeck_root_def_id(did);
        let is_root = match tcx.def_kind(did) {
            DefKind::Fn | DefKind::AssocFn => true,
            DefKind::Closure => matches!(tcx.def_kind(root), DefKind::Fn | DefKind::AssocFn),
            _ => false,
        };
        if !is_root
            || !cx.is_verified_fn(root)
            || !tcx.generics_of(root).requires_monomorphization(tcx)
        {
            continue;
        }
        let inst =
            Instance::new_raw(did, rustc_middle::ty::GenericArgs::identity_for_item(tcx, did));
        {
            let mut work = cx.mono.as_ref().expect("mono").borrow_mut();
            work.seen.insert(inst, (None, tcx.def_span(did), 0));
            work.generic_roots.insert(inst);
            work.current = Some(inst);
        }
        cx.body_id = did;
        cx.generic_root.set(true);
        let mut found = vec![];
        if matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn) {
            cx.check_opaque_defs(local, None, &mut found);
        }
        cx.check_body(&local_mir(tcx, local), &mut found);
        cx.generic_root.set(false);
        if !found.is_empty() {
            found_in.push((inst, found));
        }
    }
    // The initializers of statics and constants (with no type parameters): their function items
    // and closures run when the program reads them. They are roots that only queue.
    for local in tcx.hir_body_owners() {
        let did: DefId = local.to_def_id();
        if !matches!(
            tcx.def_kind(did),
            DefKind::Static { .. } | DefKind::Const | DefKind::AssocConst
        ) || tcx.generics_of(did).requires_monomorphization(tcx)
        {
            continue;
        }
        let inst =
            Instance::new_raw(did, rustc_middle::ty::GenericArgs::identity_for_item(tcx, did));
        {
            let mut work = cx.mono.as_ref().expect("mono").borrow_mut();
            work.seen.insert(inst, (None, tcx.def_span(did), 0));
            work.current = Some(inst);
        }
        cx.body_id = did;
        let mut found = vec![];
        cx.check_body(&tcx.mir_for_ctfe(did).clone(), &mut found);
        found.retain(|f| f.msg.starts_with(CANNOT_FOLLOW));
        if !found.is_empty() {
            found_in.push((inst, found));
        }
    }
    // The roots that Verus does not verify (`main`, `external_body` functions, items outside
    // `verus!`, and the closures in them): code that runs verified code. Their own sites are not
    // reported (what they do with pointers is not Verus's to check); they only queue the verified
    // instances that they create.
    for local in tcx.hir_body_owners() {
        let did: DefId = local.to_def_id();
        let root = tcx.typeck_root_def_id(did);
        let is_root = match tcx.def_kind(did) {
            DefKind::Fn | DefKind::AssocFn => true,
            DefKind::Closure => matches!(tcx.def_kind(root), DefKind::Fn | DefKind::AssocFn),
            _ => false,
        };
        // (spec and proof functions do not run)
        if !is_root
            || cx.is_verified_fn(root)
            || cx.info(root).is_some_and(|i| !i.exec)
            || !is_exec_fn(tcx, root)
        {
            continue;
        }
        let generic = tcx.generics_of(root).requires_monomorphization(tcx);
        let inst =
            Instance::new_raw(did, rustc_middle::ty::GenericArgs::identity_for_item(tcx, did));
        {
            let mut work = cx.mono.as_ref().expect("mono").borrow_mut();
            work.seen.insert(inst, (None, tcx.def_span(did), 0));
            if generic {
                work.generic_roots.insert(inst);
            }
            work.current = Some(inst);
        }
        cx.body_id = did;
        cx.generic_root.set(generic);
        let mut found = vec![];
        cx.check_body(&local_mir(tcx, local), &mut found);
        cx.generic_root.set(false);
        found.retain(|f| f.msg.starts_with(CANNOT_FOLLOW));
        if !found.is_empty() {
            found_in.push((inst, found));
        }
    }
    drain(tcx, &mut cx, &mut found_in, &mut findings);
    // (after a finding of the walk the program is rejected: rustc's collector would only stop at
    // the same limits, with its own errors)
    if findings.is_empty() && found_in.is_empty() {
        check_mono_items(tcx, &mut cx, &mut found_in, &mut findings);
    }
    if let Ok(to) = std::env::var("VERUS_HANDOVER_KEYCHECK")
        && let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(to)
    {
        use std::io::Write as _;
        let _ = writeln!(
            f,
            "keycheck time: crate {}: {} instances, walk {} us, with key check {} us",
            tcx.crate_name(rustc_span::def_id::LOCAL_CRATE),
            cx.mono.as_ref().expect("mono").borrow().seen.len(),
            walk_start.elapsed().as_micros(),
            start.elapsed().as_micros()
        );
    }
    findings.extend(cx.report(found_in));
    if findings.is_empty() {
        return;
    }
    for f in findings {
        let help = help_applies(&f.msg);
        let mut err = tcx.dcx().struct_span_err(f.span, f.msg);
        if help {
            err = err.with_help(f.help);
        }
        err.emit();
    }
    tcx.dcx().abort_if_errors();
}

/// Checks the instances in the work list, and those that they queue in turn
fn drain<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    cx: &mut Cx<'a, 'tcx>,
    found_in: &mut Vec<(Instance<'tcx>, Vec<HandoverFinding>)>,
    findings: &mut Vec<HandoverFinding>,
) {
    loop {
        let inst = {
            let mut work = cx.mono.as_ref().expect("mono").borrow_mut();
            let Some(inst) = work.queue.pop_front() else {
                break;
            };
            work.current = Some(inst);
            inst
        };
        let def = inst.def_id();
        // (a function of another crate that has no type parameters was checked there)
        if !def.is_local() && !cx.is_generic(inst) {
            continue;
        }
        if !def.is_local() && !tcx.is_mir_available(def) {
            // (a crate that Verus verifies keeps the MIR of all its functions, but one built by
            // another version, or by another compiler, may not)
            let span = cx.mono.as_ref().expect("mono").borrow().seen[&inst].1;
            findings.push(HandoverFinding {
                help: HELP,
                span,
                msg: format!(
                    "{CANNOT_FOLLOW} this use of `{}`: the crate `{}` that defines this verified function has no MIR for it, which Verus needs to check the function with its type arguments; rebuild the crate with this version of Verus",
                    tcx.def_path_str(def),
                    tcx.crate_name(def.krate)
                ),
            });
            continue;
        }
        cx.body_id = def;
        let body = match def.as_local() {
            Some(l) => local_mir(tcx, l),
            None => tcx.optimized_mir(def).clone(),
        };
        let body = inst.instantiate_mir_and_normalize_erasing_regions(
            tcx,
            TypingEnv::fully_monomorphized(),
            rustc_middle::ty::EarlyBinder::bind(tcx, body),
        );
        let mut found = vec![];
        if let Some(l) = def.as_local()
            && matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
        {
            cx.check_opaque_defs(l, Some(inst.args), &mut found);
        }
        // (a verified `Drop` impl of an upstream crate: the verification pass of its own crate
        // checks it, which a crate built by another version may not have done. A local impl is
        // checked there, for its own type parameters, which lend: stricter than any instance)
        if !def.is_local()
            && let Some(mut f) = cx.verified_drop_lends(def)
        {
            f.span = cx.mono.as_ref().expect("mono").borrow().seen[&inst].1;
            found.push(f);
        }
        cx.check_body(&body, &mut found);
        if !found.is_empty() {
            found_in.push((inst, found));
        }
    }
}

/// The check of rustc's mono items: the functions that the crate's code runs, with their type
/// arguments (in a run that generates no code, the collector starts at the same functions as in
/// one that does: see `collect_as_compile`).
///
/// Each mono item of a function that Verus does not verify (std's too) is read from its
/// optimized MIR with its type arguments, and the verified code that it runs is queued: the
/// verified instances that it calls, makes or drops, wherever their code lives (one that it takes
/// from another crate's shared generics too, also when plain rustc compiled that crate), and the
/// verified code that rustc inlined into it (the scopes of the inlined code say which
/// instances). What the function itself does is not reported, as for the roots that Verus does
/// not verify. Then each verified mono item that nothing reached is checked from its optimized
/// MIR, where the code that rustc inlined from functions that Verus does not verify is found by
/// its scope (`inlined_unverified`); with `VERUS_HANDOVER_UNVISITED=<file>` (for Verus's tests),
/// each such item is also appended to the file and an error.
fn check_mono_items<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    cx: &mut Cx<'a, 'tcx>,
    found_in: &mut Vec<(Instance<'tcx>, Vec<HandoverFinding>)>,
    findings: &mut Vec<HandoverFinding>,
) {
    let strict = std::env::var("VERUS_HANDOVER_UNVISITED").ok();
    let mut items = vec![];
    // (rustc stops with a fatal error for an instance whose code it has no MIR for)
    MIR_MISSING.store(false, std::sync::atomic::Ordering::Relaxed);
    let mono = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        tcx.collect_and_partition_mono_items(())
    })) {
        Ok(m) => m,
        Err(payload) => {
            if payload.is::<rustc_errors::FatalErrorMarker>()
                && MIR_MISSING.load(std::sync::atomic::Ordering::Relaxed)
            {
                tcx.dcx().err(
                    "Verus needs the MIR of the functions of the crates that this crate uses: if the error above says that a crate has no optimized MIR, rebuild that crate with `cargo verus`, or with `-Zalways-encode-mir`",
                );
            }
            std::panic::resume_unwind(payload)
        }
    };
    for cgu in mono.codegen_units {
        for item in cgu.items().keys() {
            let rustc_middle::mono::MonoItem::Fn(inst) = item else {
                continue;
            };
            // (a shim's code is rustc's: the instance of the function that it calls is an item
            // too)
            let InstanceKind::Item(def) = inst.def else {
                continue;
            };
            items.push(Instance::new_raw(def, tcx.erase_and_anonymize_regions(inst.args)));
        }
    }
    // (the order of the collector's tables is not stable)
    items.sort_by_key(|i| (tcx.def_path_hash(i.def_id()), format!("{i}")));
    let mut scanned: HashSet<Instance<'tcx>> = items.iter().copied().collect();
    for &inst in items.iter() {
        // (a verified item is queued below, if nothing reaches it before)
        // (a constructor runs no code)
        let def = inst.def_id();
        if cx.is_verified_fn(tcx.typeck_root_def_id(def))
            || matches!(tcx.def_kind(def), DefKind::Ctor(..))
        {
            continue;
        }
        scan_item(tcx, cx, inst, found_in, findings);
    }
    // The generic instances that the code above and the verified code use, which rustc does not
    // make here: it takes them from the shared generics of another crate (also one that plain
    // rustc compiled), and their code is read from the MIR too
    loop {
        drain(tcx, cx, found_in, findings);
        let noted = std::mem::take(&mut cx.mono.as_ref().expect("mono").borrow_mut().noted);
        let mut any = false;
        for inst in noted {
            // (the function that the use runs: an impl's method, or a shim, whose code is rustc's
            // and whose callees are instances of their own)
            let inst = match Instance::try_resolve(
                tcx,
                TypingEnv::fully_monomorphized(),
                inst.def_id(),
                inst.args,
            ) {
                Ok(Some(i)) => match i.def {
                    InstanceKind::Item(def) => {
                        Instance::new_raw(def, tcx.erase_and_anonymize_regions(i.args))
                    }
                    _ => continue,
                },
                _ => inst,
            };
            let def = inst.def_id();
            if !cx.is_generic(inst)
                || !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
                || tcx.intrinsic(def).is_some()
                || tcx.is_foreign_item(def)
                || cx.is_verified_fn(tcx.typeck_root_def_id(def))
                || !scanned.insert(inst)
            {
                continue;
            }
            any = true;
            scan_item(tcx, cx, inst, found_in, findings);
        }
        if !any {
            break;
        }
    }
    drain(tcx, cx, found_in, findings);
    // the verified items that neither the walk nor the code above reached
    let mut missed = vec![];
    for key in items {
        let def = key.def_id();
        // (a function of another crate that has no type parameters was checked there)
        if !cx.is_verified_fn(tcx.typeck_root_def_id(def))
            || (!def.is_local() && !cx.is_generic(key))
        {
            continue;
        }
        let mut work = cx.mono.as_ref().expect("mono").borrow_mut();
        if work.seen.contains_key(&key) {
            continue;
        }
        work.seen.insert(key, (None, tcx.def_span(def), 0));
        work.queue.push_back(key);
        // (no use of it in the walk to report a finding at: it is reported at its site)
        work.generic_roots.insert(key);
        work.unreached.insert(key);
        missed.push(key);
    }
    if let Some(to) = &strict {
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(to) {
            use std::io::Write as _;
            for m in missed.iter() {
                let _ = writeln!(
                    f,
                    "unvisited: crate {}: {} ({})",
                    tcx.crate_name(rustc_span::def_id::LOCAL_CRATE),
                    tcx.def_path_str(m.def_id()),
                    m
                );
            }
        }
        for m in missed.iter() {
            findings.push(HandoverFinding {
                help: HELP,
                span: tcx.def_span(m.def_id()),
                msg: format!(
                    "{CANNOT_FOLLOW} a route to `{m}`: rustc generates code for it, and the hand-over check did not reach it",
                ),
            });
        }
    }
    drain(tcx, cx, found_in, findings);
}

/// Reads the optimized MIR of the instance `inst` of a function that Verus does not verify, which
/// rustc generates code for (here or in another crate), and queues the verified code that it
/// runs
fn scan_item<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    cx: &mut Cx<'a, 'tcx>,
    inst: Instance<'tcx>,
    found_in: &mut Vec<(Instance<'tcx>, Vec<HandoverFinding>)>,
    findings: &mut Vec<HandoverFinding>,
) {
    let def = inst.def_id();
    let span = tcx.def_span(def);
    if !tcx.is_mir_available(def) {
        // (rustc has the MIR of every other function that it generates code for)
        findings.push(HandoverFinding {
            help: HELP,
            span,
            msg: format!(
                "{CANNOT_FOLLOW} `{inst}`: the crate `{}` that defines it has no MIR for it, which Verus needs to check the code that it runs; rebuild the crate with this version of Verus",
                tcx.crate_name(def.krate)
            ),
        });
        return;
    }
    {
        let mut work = cx.mono.as_ref().expect("mono").borrow_mut();
        if let std::collections::hash_map::Entry::Vacant(e) = work.seen.entry(inst) {
            e.insert((None, span, 0));
            work.codegen_roots.insert(inst);
            work.generic_roots.insert(inst);
        }
        work.current = Some(inst);
    }
    cx.body_id = def;
    let mut found = vec![];
    let env = TypingEnv::fully_monomorphized();
    let raw = tcx.optimized_mir(def);
    // the verified code that rustc inlined into the body: each is an instance of its own
    let mut inlined: Vec<(Instance<'tcx>, Span)> = vec![];
    for data in raw.source_scopes.iter() {
        let Some((callee, call_span)) = data.inlined else {
            continue;
        };
        if cx.handed_to(callee.def_id()) != HandedTo::Verified {
            continue;
        }
        match inst.try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            env,
            rustc_middle::ty::EarlyBinder::bind(tcx, callee),
        ) {
            Ok(c) if !inlined.iter().any(|(i, _)| *i == c) => inlined.push((c, call_span)),
            Ok(_) => {}
            Err(_) => found.push(HandoverFinding {
                help: HELP,
                span: call_span,
                msg: format!(
                    "{CANNOT_FOLLOW} the code that rustc inlined from `{}` into `{inst}`: its type arguments could not be resolved",
                    tcx.def_path_str(callee.def_id())
                ),
            }),
        }
    }
    for (callee, call_span) in inlined {
        cx.span.set(call_span);
        if let Err(msg) = cx.enqueue(callee.def_id(), callee.args) {
            found.push(HandoverFinding { span: call_span, msg: msg.msg, help: msg.help });
        }
    }
    let body = inst.instantiate_mir_and_normalize_erasing_regions(
        tcx,
        env,
        rustc_middle::ty::EarlyBinder::bind(tcx, raw.clone()),
    );
    cx.only_queue.set(true);
    cx.check_body(&body, &mut found);
    cx.only_queue.set(false);
    // (what the function does with pointers is not Verus's to check, if it is not verified)
    found.retain(|f| f.msg.starts_with(CANNOT_FOLLOW));
    if !found.is_empty() {
        found_in.push((inst, found));
    }
}

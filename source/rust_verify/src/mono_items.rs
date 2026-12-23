//! The function instances that the crate runs, from rustc's mono item collector.
//!
//! An instance is a function with its type arguments (`foo::<u8>`), after monomorphization. A
//! check on the code that the crate runs, not on the generic code that the programmer wrote, goes
//! through the instances: the types in an instance's MIR are concrete.
//!
//! The list has the instances that rustc's collector lists and the instances that MIR inlining
//! removed from the list (the callee of an inlined call is not a mono item of its own, but its
//! code runs): these are in the `inlined` scopes of the MIR of the instance that got the callee
//! inlined. For each instance there is the index of the uses that formed it, so that an error can
//! name the code that uses it.
//!
//! The list covers the code that the verification pass compiles. Code that only the erased pass
//! compiles (`#[cfg(not(verus_keep_ghost_body))]`, which Verus does not see and does not verify;
//! `--no-cheating` rejects the cfg in the crate's source) is not in it, so a verified function that
//! only such code calls is missing, and the calls of such code are calls from unverified code.
//! The list also covers what this crate codegens, not all code that the program runs: a
//! non-generic exported function of an imported crate is compiled in its own crate and is not
//! listed. A check that relies on the list relies on every imported verified crate having been
//! checked with its own list (the export format version makes Verus-built crates carry the
//! facts for it).
//!
//! MIR of a function of another crate is in that crate's metadata only if it was built to keep it
//! (Verus does that for the crates it builds, `driver.rs`); `instance_mir` says whether it is
//! there.
//!
//! This module only lists. What an instance means for a check (whether the function is verified,
//! what the check needs of its MIR, what to do with an instance whose MIR is missing) is for the
//! check to decide.

use rustc_hir::def::DefKind;
use rustc_middle::mono::{CollectionMode, MonoItem};
use rustc_middle::ty::{self, Instance, InstanceKind, TyCtxt, TypingEnv};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

static ENABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether this run needs the instance list (set before rustc starts; the overrides of the
/// providers are installed only then, so that nothing else changes behaviour)
pub(crate) fn set_enabled(enabled: bool) {
    ENABLED.store(enabled, std::sync::atomic::Ordering::Relaxed);
}

pub(crate) fn enabled() -> bool {
    ENABLED.load(std::sync::atomic::Ordering::Relaxed)
}

/// Options of the verification pass that make the list a superset of the instances that the
/// erased pass (the one that generates the code) runs, whatever the optimization level:
///
/// * No MIR inlining. The verification pass has code that the erased pass does not (the ghost
///   shadow of a `&mut` local is initialized by a call of `erased_ghost_value`, whose body is
///   `unimplemented!()`); inlining it makes the code after it unreachable, and the optimized MIR
///   that the collector reads is cut there. Without inlining every call of a body stays a call,
///   so the collector lists every callee of every function it lists. The erased pass's inlining
///   only replaces a call by the callee's body, whose calls are calls in the callee's own MIR (an
///   instance of the list), so it adds no callee that the list lacks. (What other crates' MIR
///   inlined is found by the `inlined` scope walk in `collect`.)
/// * No sharing of generic instances with upstream crates (rustc's default at `-Copt-level` 0
///   and 1): the collector does not list an instance that an upstream crate exports, so the
///   list would depend on how the dependencies were built.
pub(crate) fn configure(opts: &mut rustc_session::config::Options) {
    opts.unstable_opts.inline_mir = Some(false);
    opts.unstable_opts.share_generics = Some(false);
}

/// Set while the collector runs (see `skip_borrowck`)
static COLLECTING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The collector asks for the optimized MIR of every function that the crate runs, including those
/// that the lifetime checks skipped (`#[verifier::external]`, `external_body`, consts), and that
/// builds the MIR after borrow checking. Verus's MIR of such a function still has the ghost code
/// that the erased program lacks (`requires foo(x) && bar(x)` with `x` by move is two moves), and
/// rustc's borrow checker would reject it, although the program that is compiled is fine. So while
/// the collector runs, a function whose borrow check has not run yet gets an empty result: the
/// lifetime checks have run before the collector, and what they checked is memoized. The provider
/// of `mir_borrowck` in the verification pass asks `skip_borrowck` first.
pub(crate) fn skip_borrowck() -> bool {
    COLLECTING.load(std::sync::atomic::Ordering::Relaxed)
}

/// A use of an instance: the instance whose code uses it, and where
#[derive(Clone, Copy, Debug)]
pub(crate) struct Use<'tcx> {
    pub(crate) user: Instance<'tcx>,
    pub(crate) span: Span,
    /// The instance was inlined into `user` by MIR inlining (`span` is the span of the inlined call)
    pub(crate) inlined: bool,
}

/// An inlined callee whose instance cannot be formed (the type arguments of the call in the
/// inlined body do not normalize). Its code runs, and it is not in the list.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UnresolvedInlined<'tcx> {
    pub(crate) host: Instance<'tcx>,
    pub(crate) callee: DefId,
    pub(crate) span: Span,
}

pub(crate) struct MonoItems<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// The instances, sorted (the collector's order is not stable)
    pub(crate) instances: Vec<Instance<'tcx>>,
    /// The instances of `instances` that MIR inlining removed from the collector's list
    inlined: HashSet<Instance<'tcx>>,
    inlined_uses: HashMap<Instance<'tcx>, Vec<Use<'tcx>>>,
    pub(crate) unresolved_inlined: Vec<UnresolvedInlined<'tcx>>,
    /// The instances of `instances` whose MIR is missing: the instances that they run are not in
    /// the list
    pub(crate) missing_mir: Vec<Instance<'tcx>>,
    /// All items of the collector, shims too: the uses go through them
    collected: Vec<Instance<'tcx>>,
    /// the uses of each instance, and whether the uses of some item are not known
    users: OnceCell<(HashMap<Instance<'tcx>, Vec<Use<'tcx>>>, bool)>,
}

fn sort_key<'tcx>(
    tcx: TyCtxt<'tcx>,
    i: &Instance<'tcx>,
) -> (rustc_span::def_id::DefPathHash, String) {
    (tcx.def_path_hash(i.def_id()), format!("{i}"))
}

/// The function-like definitions whose MIR is a function's code
fn is_fn_like(tcx: TyCtxt<'_>, def: DefId) -> bool {
    matches!(
        tcx.def_kind(def),
        DefKind::Fn | DefKind::AssocFn | DefKind::Closure | DefKind::SyntheticCoroutineBody
    )
}

/// Whether the MIR of `def` is available: for a function of another crate, whether it is in the
/// crate's metadata (whatever the override of `provide_missing_mir` answers to `is_mir_available`)
fn mir_in_metadata(tcx: TyCtxt<'_>, def: DefId) -> bool {
    if def.is_local() {
        tcx.is_mir_available(def)
    } else {
        (rustc_interface::DEFAULT_QUERY_PROVIDERS.extern_queries.is_mir_available)(tcx, def)
    }
}

/// Why an instance has no MIR to examine
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NoMir {
    /// The function belongs to a crate whose metadata has no MIR for it (the crate was not built
    /// by Verus, or was built before MIR was kept). What it runs is unknown, and the instances
    /// that it would run are missing from the list: the list is incomplete.
    MissingMir,
    /// An intrinsic: the compiler implements it, there is no body
    Intrinsic,
    /// A call through a vtable: there is no body, and the possible callees are the vtable's
    /// entries, which are items of the list
    Virtual,
    /// The definition is not a function (a constant, a static)
    NotFn,
}

impl NoMir {
    pub(crate) fn describe(self) -> &'static str {
        match self {
            NoMir::MissingMir => "missing (not in the crate's metadata)",
            NoMir::Intrinsic => "none (intrinsic)",
            NoMir::Virtual => "none (virtual call)",
            NoMir::NotFn => "none (not a function)",
        }
    }
}

/// The MIR of an instance, before it is instantiated with the instance's arguments, or the
/// reason why there is none.
///
/// **A caller that has to examine the code of an instance must treat every `Err` as a failure**
/// (the code is unknown, so it is not known to be fine), not skip the instance; it may accept
/// `Intrinsic` and `Virtual` if its check has a rule for them. `MissingMir` also means that the
/// list is incomplete (see `MonoItems::is_incomplete`).
pub(crate) fn instance_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    inst: Instance<'tcx>,
) -> Result<&'tcx rustc_middle::mir::Body<'tcx>, NoMir> {
    match inst.def {
        InstanceKind::Item(def) => {
            if !is_fn_like(tcx, def) && !matches!(tcx.def_kind(def), DefKind::Ctor(..)) {
                return Err(NoMir::NotFn);
            }
            if !mir_in_metadata(tcx, def) {
                return Err(NoMir::MissingMir);
            }
        }
        InstanceKind::Intrinsic(_) => return Err(NoMir::Intrinsic),
        InstanceKind::Virtual(..) => return Err(NoMir::Virtual),
        _ => {}
    }
    Ok(tcx.instance_mir(inst.def))
}

impl<'tcx> MonoItems<'tcx> {
    /// Runs the collector. This takes the MIR of the crate's functions (it steals queries that
    /// the compiler does not run again), so it comes after everything else that needs the MIR.
    pub(crate) fn collect(tcx: TyCtxt<'tcx>) -> MonoItems<'tcx> {
        struct Collecting;
        impl Drop for Collecting {
            fn drop(&mut self) {
                COLLECTING.store(false, std::sync::atomic::Ordering::Relaxed);
            }
        }
        COLLECTING.store(true, std::sync::atomic::Ordering::Relaxed);
        let _collecting = Collecting;
        let mono = tcx.collect_and_partition_mono_items(());
        let mut collected: Vec<Instance<'tcx>> = vec![];
        let mut instances: Vec<Instance<'tcx>> = vec![];
        for cgu in mono.codegen_units {
            for item in cgu.items().keys() {
                // (a shim's code is rustc's: the instances of the functions that it calls are
                // items too)
                let MonoItem::Fn(inst) = item else { continue };
                collected.push(*inst);
                if matches!(inst.def, InstanceKind::Item(_)) {
                    instances.push(*inst);
                }
            }
        }
        instances.sort_by_cached_key(|i| sort_key(tcx, i));
        instances.dedup();
        collected.sort_by_cached_key(|i| sort_key(tcx, i));
        collected.dedup();

        // The instances that MIR inlining removed from the list: the callee of each `inlined`
        // scope of an instance's body, with the instance's arguments; to a fixpoint (the
        // optimized MIR of another crate's function has the scopes of what was inlined into it)
        let mut inlined = HashSet::new();
        let mut inlined_uses: HashMap<Instance<'tcx>, Vec<Use<'tcx>>> = HashMap::new();
        let mut unresolved_inlined = vec![];
        let mut missing_mir = vec![];
        let env = TypingEnv::fully_monomorphized();
        let mut seen: HashSet<Instance<'tcx>> = instances.iter().copied().collect();
        let mut work = instances.clone();
        while let Some(inst) = work.pop() {
            let InstanceKind::Item(def) = inst.def else { continue };
            if !is_fn_like(tcx, def) {
                continue;
            }
            // (a function without MIR has no callees that we can see: the list is incomplete)
            let body = match instance_mir(tcx, inst) {
                Ok(body) => body,
                Err(NoMir::MissingMir) => {
                    missing_mir.push(inst);
                    continue;
                }
                Err(_) => continue,
            };
            for data in body.source_scopes.iter() {
                let Some((callee, call_span)) = data.inlined else { continue };
                match inst.try_instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    env,
                    ty::EarlyBinder::bind(tcx, callee),
                ) {
                    Ok(c) => {
                        inlined_uses.entry(c).or_default().push(Use {
                            user: inst,
                            span: call_span,
                            inlined: true,
                        });
                        if seen.insert(c) {
                            inlined.insert(c);
                            work.push(c);
                        }
                    }
                    Err(_) => unresolved_inlined.push(UnresolvedInlined {
                        host: inst,
                        callee: callee.def_id(),
                        span: call_span,
                    }),
                }
            }
        }
        instances.extend(inlined.iter().copied());
        instances.sort_by_cached_key(|i| sort_key(tcx, i));
        missing_mir.sort_by_cached_key(|i| sort_key(tcx, i));
        missing_mir.dedup();
        MonoItems {
            tcx,
            instances,
            inlined,
            inlined_uses,
            unresolved_inlined,
            missing_mir,
            collected,
            users: OnceCell::new(),
        }
    }

    /// Whether the list may lack instances that the crate runs: the MIR of an instance is missing
    /// (what it runs is not listed), or an inlined callee could not be resolved. **A check that
    /// relies on the list being every instance that runs must fail when this is true.**
    pub(crate) fn is_incomplete(&self) -> bool {
        !self.missing_mir.is_empty() || !self.unresolved_inlined.is_empty()
    }

    /// Whether MIR inlining removed the instance from the collector's list
    pub(crate) fn is_inlined(&self, inst: Instance<'tcx>) -> bool {
        self.inlined.contains(&inst)
    }

    /// The uses that formed an instance: the items of the collector that use it (for each, the
    /// span of the use in its code), and the instances that got it inlined (the span of the
    /// inlined call). Built on first use.
    pub(crate) fn users_of(&self, inst: Instance<'tcx>) -> Vec<Use<'tcx>> {
        let (users, _) = self.users();
        let mut out: Vec<Use<'tcx>> = users.get(&inst).cloned().unwrap_or_default();
        out.extend(self.inlined_uses.get(&inst).into_iter().flatten().copied());
        out.sort_by_cached_key(|u| (sort_key(self.tcx, &u.user), u.span.lo(), u.inlined));
        out
    }
}

impl<'tcx> MonoItems<'tcx> {
    fn users(&self) -> &(HashMap<Instance<'tcx>, Vec<Use<'tcx>>>, bool) {
        self.users.get_or_init(|| {
            let mut users: HashMap<Instance<'tcx>, Vec<Use<'tcx>>> = HashMap::new();
            let mut unknown = false;
            for &user in &self.collected {
                match self.tcx.items_of_instance((user, CollectionMode::UsedItems)) {
                    Ok((used, _)) => {
                        for u in used.iter() {
                            if let MonoItem::Fn(i) = u.node {
                                users.entry(i).or_default().push(Use {
                                    user,
                                    span: u.span,
                                    inlined: false,
                                });
                            }
                        }
                    }
                    Err(_) => unknown = true,
                }
            }
            (users, unknown)
        })
    }

    /// Whether the uses of some item of the collector are not known (rustc could not compute
    /// them): an instance that no known use leads to may still be used through such an item
    pub(crate) fn users_unknown(&self) -> bool {
        self.users().1
    }

    /// The text of `--log mono-items`: one block per instance, in the list's order
    /// (`facts` describes the facts about an instance's function, if the table has them)
    pub(crate) fn log_text(&self, facts: &dyn Fn(Instance<'tcx>) -> String) -> String {
        use std::fmt::Write;
        let mut out = String::new();
        if self.is_incomplete() {
            let _ = writeln!(out, "incomplete: yes (a check that needs every instance must fail)");
            for i in &self.missing_mir {
                let _ = writeln!(out, "  because the MIR of {i} is missing");
            }
            for u in &self.unresolved_inlined {
                let _ = writeln!(
                    out,
                    "  because the inlined callee {} in {} is unresolved",
                    self.tcx.def_path_str(u.callee),
                    u.host
                );
            }
        } else {
            let _ = writeln!(
                out,
                "incomplete: no (the list covers the code that the verification pass compiles; \
                 code under `cfg(not(verus_keep_ghost_body))` is only in the erased pass and is \
                 outside it)"
            );
        }
        for &inst in &self.instances {
            let _ = writeln!(out, "instance {inst}");
            let _ = writeln!(
                out,
                "  from: {}",
                if self.is_inlined(inst) { "inlined" } else { "collector" }
            );
            let _ = writeln!(out, "  facts: {}", facts(inst));
            let _ = writeln!(
                out,
                "  mir: {}",
                match instance_mir(self.tcx, inst) {
                    Ok(_) => "available",
                    Err(why) => why.describe(),
                }
            );
            for u in self.users_of(inst) {
                let _ = writeln!(
                    out,
                    "  used by: {}{}",
                    u.user,
                    if u.inlined { " (inlined call)" } else { "" }
                );
            }
        }
        for u in &self.unresolved_inlined {
            let _ = writeln!(
                out,
                "unresolved inlined callee {} in {} (line {})",
                self.tcx.def_path_str(u.callee),
                u.host,
                self.tcx.sess.source_map().lookup_char_pos(u.span.lo()).line
            );
        }
        out
    }
}

/// The collector stops with a fatal error at a function of another crate whose MIR is not in the
/// crate's metadata (a crate built by `cargo check` does not keep the MIR of generic functions).
/// Makes it go on: `is_mir_available` of such a function is true and `optimized_mir` is a body of
/// one unreachable block, so the instances that the function itself runs are not in the list.
/// `instance_mir` does not hand this body out. Only for a run that generates no code (the
/// verification pass never generates any).
pub(crate) fn provide_missing_mir(providers: &mut rustc_middle::util::Providers) {
    providers.extern_queries.is_mir_available = |tcx, def| {
        (rustc_interface::DEFAULT_QUERY_PROVIDERS.extern_queries.is_mir_available)(tcx, def)
            || matches!(
                tcx.def_kind(def),
                DefKind::Fn | DefKind::AssocFn | DefKind::Closure | DefKind::SyntheticCoroutineBody
            )
    };
    providers.extern_queries.optimized_mir = |tcx, def| {
        if mir_in_metadata(tcx, def) {
            return (rustc_interface::DEFAULT_QUERY_PROVIDERS.extern_queries.optimized_mir)(
                tcx, def,
            );
        }
        tcx.arena.alloc(stand_in_body(tcx, def))
    };
}

/// A body of one unreachable block
fn stand_in_body<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> rustc_middle::mir::Body<'tcx> {
    use rustc_middle::mir::*;
    let span = tcx.def_span(def);
    let source_info = SourceInfo::outermost(span);
    let block = BasicBlockData::new(
        Some(Terminator {
            source_info,
            kind: TerminatorKind::Unreachable,
            attributes: Default::default(),
        }),
        false,
    );
    let mut body = Body::new(
        MirSource::item(def),
        rustc_index::IndexVec::from_elem_n(block, 1),
        rustc_index::IndexVec::from_elem_n(
            SourceScopeData {
                span,
                parent_scope: None,
                inlined: None,
                inlined_parent_scope: None,
                local_data: ClearCrossCrate::Clear,
            },
            1,
        ),
        rustc_index::IndexVec::from_elem_n(LocalDecl::new(tcx.types.unit, span), 1),
        rustc_index::IndexVec::new(),
        0,
        vec![],
        span,
        None,
        None,
    );
    body.set_required_consts(vec![]);
    body.set_mentioned_items(vec![]);
    body.phase = MirPhase::Runtime(RuntimePhase::Optimized);
    body
}

/// In a run that generates no code, rustc's collector would start at no function (it takes the
/// functions that the crate exports, which it computes only when it generates code). Overrides
/// `is_reachable_non_generic` to answer there as it does in a run that generates code, so that
/// the same functions are the roots in both: the entry point, and the non-generic functions that
/// the crate exports (those that a crate that uses it can reach).
pub(crate) fn provide_roots(providers: &mut rustc_middle::util::Providers) {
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

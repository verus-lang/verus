//! The reachability check for rust-lang/rust#84366, in the verification pass, on the instance
//! list of `mono_items`.
//!
//! rustc's outlives components of a closure, function item or coroutine type leave out regions
//! of its signature, so rustc accepts `<F as Tr>::A: 'a` from `F: 'a` for such an `F` that has a
//! shorter region in its signature. A function that Verus does not check (or whose check does
//! not see the instantiation) can use the projection with that proof, and run with a type
//! that has such a hidden region. This check takes every function instance that the crate runs
//! (`mono_items`: rustc's mono item collector, with the instances that MIR inlining removed from
//! its list), and rejects an instance of an unchecked function whose generic arguments contain a
//! closure, function item or coroutine with a hidden region (`hidden_region_reason`).
//!
//! A function is unchecked when Verus does not check its body:
//! - a function of a crate that Verus verified, or of this crate, that is not an executable
//!   function with a body that is not `external_body` and not specified by an
//!   `assume_specification`, or that is a function of a crate built without lifetime checking, or
//!   whose check against this rule was incomplete (`fun_facts` says which);
//! - any function of a crate that Verus does not build and that is not std, core, alloc, Verus's
//!   builtin crate or vstd.
//!
//! An instance is reported only where verified code uses it: a verified function, or an
//! instance of a verified generic function (whoever made the closure that is its argument), or a
//! trusted or unchecked function that passes such a type on to the instance (`walk_users`). Code
//! that Verus does not verify and that calls other code that it does not verify is outside the
//! guarantee, as everywhere else in Verus.
//!
//! A function whose MIR the collector cannot read (a crate built by `cargo check` without the MIR of
//! generic functions: `MonoItems::missing_mir`) counts as unchecked. Its body is unknown, so what
//! it runs is not in the list; an instance that it runs with a type that it made is outside the
//! guarantee (unchecked code made it), and one that it runs with a type of its arguments has the
//! type in its own arguments, which the check rejects. Where the list is incomplete for another
//! reason (an inlined callee that cannot be resolved), the check fails closed.
//!
//! Trusted (as in the rest of the rules): std, core, alloc, builtin and vstd. Ghost functions
//! (the facts say `exec` is false) do not run in the erased program.

use crate::fun_facts::FunFactsTable;
use crate::mono_items::MonoItems;
use crate::rustc_implied_bounds::hidden_region_reason;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{
    Instance, InstanceKind, Ty, TyCtxt, TypeSuperVisitable, TypeVisitable, TypeVisitor,
};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::{HashMap, HashSet, VecDeque};

/// How many instances the check examines before it gives up (fail closed)
const MAX_INSTANCES: usize = 500_000;

/// The crate numbers of the standard library's crates (`core`, `alloc`, `std`) and of Verus's
/// builtin crate. Each is identified by an item that only it defines, not by its name: any crate
/// can be compiled with `--crate-name core`.
fn std_crates<'tcx>(tcx: TyCtxt<'tcx>) -> [Option<rustc_span::def_id::CrateNum>; 4] {
    let lang = tcx.lang_items();
    let krate = |d: Option<DefId>| d.map(|d| d.krate);
    [
        krate(lang.sized_trait()),
        krate(lang.owned_box()),
        krate(lang.start_fn()),
        krate(
            tcx.get_diagnostic_item(rustc_span::Symbol::intern(
                BUILTIN_IDENTIFYING_DIAGNOSTIC_ITEM,
            )),
        ),
    ]
}

/// A diagnostic item that only Verus's builtin crate defines
const BUILTIN_IDENTIFYING_DIAGNOSTIC_ITEM: &str = "verus::verus_builtin::admit";

/// Is the crate `krate` std's (`core`, `alloc` or `std`, or a crate that they depend on, such as
/// `hashbrown`), Verus's builtin crate, or vstd?
pub(crate) fn is_trusted_crate<'tcx>(
    tcx: TyCtxt<'tcx>,
    krate: rustc_span::def_id::CrateNum,
) -> bool {
    if matches!(crate::rust_to_vir_path::mk_crate_id(tcx, krate), vir::ast::CrateId::Vstd) {
        return true;
    }
    let std = std_crates(tcx);
    let mut krate = krate;
    // (a crate that std depends on was loaded as a dependency of a std crate)
    for _ in 0..16 {
        if std.contains(&Some(krate)) {
            return true;
        }
        if krate == rustc_span::def_id::LOCAL_CRATE {
            return false;
        }
        match tcx.extern_crate(krate) {
            Some(e) if e.dependency_of != rustc_span::def_id::LOCAL_CRATE => {
                krate = e.dependency_of
            }
            _ => return false,
        }
    }
    false
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Class {
    /// std, core, alloc, builtin, vstd
    Trusted,
    /// a function that does not run in the erased program (spec and proof functions)
    Ghost,
    /// a function whose body Verus verifies
    Verified,
    /// a function that was verified, but in a crate that was built without lifetime checks
    /// (`--no-lifetime`): nothing is known about its body, so it is judged as a function of
    /// another crate is by the caller-side rule: by its where-clauses and signature (see
    /// `reach_generic::hazard_params`)
    NoLifetimeChecks,
    /// any other function
    Unchecked,
}

/// A function whose body leaves a bound to its instantiations (see
/// `rustc_implied_bounds::take_obligations`)
pub(crate) struct Obligation {
    /// the type parameters (by index in the generics of the function and its impl) that no
    /// hidden-region type may instantiate
    pub(crate) params: Vec<u32>,
    /// the projections that the bounds are about, for the messages
    pub(crate) aliases: Vec<String>,
}

pub(crate) struct Cx<'a, 'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    facts: &'a FunFactsTable,
    verus_items: &'a crate::verus_items::VerusItems,
    classes: std::cell::RefCell<HashMap<DefId, Class>>,
    /// the parameters that count for a `NoLifetimeChecks` function, by function
    hazards: std::cell::RefCell<HashMap<DefId, HashSet<u32>>>,
    /// The functions whose MIR the collector could not read
    missing_mir: HashSet<DefId>,
    /// The obligations that rule 1 left to the instantiations, by function (for the messages)
    base_obligations: HashMap<DefId, Obligation>,
    /// The type parameters of each verified generic function of the crate that no type with a
    /// hidden region may instantiate (the obligations that `check_generic_bodies` finds: those
    /// that rule 1 left to the instantiations, and those that functions pass on to them)
    pub(crate) obligations: std::cell::RefCell<HashMap<DefId, HashSet<u32>>>,
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// The class of the function `def` (a closure or coroutine has its enclosing function's class)
    pub(crate) fn class(&self, def: DefId) -> Class {
        let tcx = self.tcx;
        let root = tcx.typeck_root_def_id(def);
        if let Some(c) = self.classes.borrow().get(&root) {
            return *c;
        }
        let missing = self.missing_mir.contains(&def) || self.missing_mir.contains(&root);
        let c = if missing {
            // (the collector could not read the function's MIR: its body is unknown, so it is
            // not known to be checked)
            Class::Unchecked
        } else if is_trusted_crate(tcx, root.krate) {
            Class::Trusted
        } else {
            let path =
                crate::rust_to_vir_path::def_id_to_vir_path_option(tcx, self.verus_items, root);
            match path.and_then(|p| self.facts.get(&p)) {
                None if self.is_spec_of_trait_method(root) => Class::Ghost,
                Some(i) if !i.exec => Class::Ghost,
                Some(i)
                    if !i.checks.lifetime
                        && i.exec
                        && !i.external_body
                        && !i.assume_specification
                        && !i.incomplete_check
                        && (i.has_body || !root.is_local()) =>
                {
                    Class::NoLifetimeChecks
                }
                Some(i)
                    if i.checks.lifetime
                        && !i.external_body
                        && !i.assume_specification
                        && !i.incomplete_check
                        && (i.has_body || !root.is_local()) =>
                {
                    Class::Verified
                }
                _ => Class::Unchecked,
            }
        };
        self.classes.borrow_mut().insert(root, c);
        c
    }

    /// What to say about an unchecked function in the message: its crate was built without
    /// lifetime checks, or (otherwise) Verus does not verify it
    fn unchecked_description(&self, def: DefId) -> &'static str {
        if self.class(def) == Class::NoLifetimeChecks {
            "which was verified in a crate that was built without lifetime checks"
        } else {
            "which Verus does not verify"
        }
    }

    /// The parameters of the function `def` (a `NoLifetimeChecks` one) that a type with a hidden
    /// region must not instantiate
    fn hazard_params_of(&self, def: DefId) -> HashSet<u32> {
        let root = self.tcx.typeck_root_def_id(def);
        if let Some(h) = self.hazards.borrow().get(&root) {
            return h.clone();
        }
        let h = crate::reach_generic::hazard_params(self, root);
        self.hazards.borrow_mut().insert(root, h.clone());
        h
    }

    /// A type with a hidden region in the arguments of `inst` that the callee can use (those at
    /// `hazard_params_of`; the whole argument is searched)
    fn hidden_in_hazard_args(&self, inst: Instance<'tcx>) -> Option<(Ty<'tcx>, &'static str)> {
        let h = self.hazard_params_of(inst.def_id());
        let mut v = Find { found: None };
        for (i, a) in inst.args.iter().enumerate() {
            if h.contains(&(i as u32)) {
                a.visit_with(&mut v);
            }
        }
        v.found
    }

    /// Whether `def` is the `VERUS_SPEC__` copy of a trait method that Verus knows (the copy holds
    /// the method's specification; only the verification pass has it, the erased program does
    /// not, and it is not a VIR function of its own)
    fn is_spec_of_trait_method(&self, def: DefId) -> bool {
        let tcx = self.tcx;
        let Some(name) = tcx.opt_item_name(def) else { return false };
        let Some(method) = name.as_str().strip_prefix(vir::def::VERUS_SPEC) else { return false };
        let Some(tr) = tcx.trait_of_assoc(def) else { return false };
        tcx.associated_items(tr)
            .filter_by_name_unhygienic(rustc_span::Symbol::intern(method))
            .filter(|item| item.is_fn())
            .filter_map(|item| {
                crate::rust_to_vir_path::def_id_to_vir_path_option(
                    tcx,
                    self.verus_items,
                    item.def_id,
                )
            })
            .any(|p| self.facts.get(&p).is_some())
    }

    /// The obligation that the verification pass recorded for the function `def` (rule 1 leaves a
    /// bound to its instantiations)
    pub(crate) fn base_obligation(&self, def: DefId) -> Option<&Obligation> {
        self.base_obligations.get(&def)
    }

    /// The first closure, function item or coroutine with a hidden region in the type arguments
    /// of `inst`, walked in full
    fn hidden_in_args(&self, inst: Instance<'tcx>) -> Option<(Ty<'tcx>, &'static str)> {
        let mut v = Find { found: None };
        for a in inst.args.iter() {
            a.visit_with(&mut v);
        }
        v.found
    }

    /// The reason to reject the instance `inst`: it is an instance of an unchecked function with
    /// such a type in its arguments, or (the last component, `true`) an instance of a verified
    /// function with such a type at a type parameter that the function leaves a bound to
    fn offends(&self, inst: Instance<'tcx>) -> Option<(Ty<'tcx>, &'static str, bool)> {
        // (a shim is not an item: it runs the instances that the collector lists as items too,
        // and the `inlined` scopes of the bodies that it runs are examined with them)
        let InstanceKind::Item(def) = inst.def else {
            return None;
        };
        // (a constructor runs no code)
        if matches!(self.tcx.def_kind(def), DefKind::Ctor(..)) {
            return None;
        }
        match self.class(def) {
            Class::Unchecked => {
                return self.hidden_in_args(inst).map(|(t, why)| (t, why, false));
            }
            Class::NoLifetimeChecks => {
                return self.hidden_in_hazard_args(inst).map(|(t, why)| (t, why, false));
            }
            _ => {}
        }
        let obligations = self.obligations.borrow();
        let set = obligations.get(&self.tcx.typeck_root_def_id(def))?;
        let mut v = Find { found: None };
        for (i, a) in inst.args.iter().enumerate() {
            if set.contains(&(i as u32)) {
                a.visit_with(&mut v);
            }
        }
        v.found.map(|(t, why)| (t, why, true))
    }
}

struct Find<'tcx> {
    found: Option<(Ty<'tcx>, &'static str)>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Find<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if self.found.is_some() {
            return;
        }
        if let Some(why) = hidden_region_reason(t) {
            self.found = Some((t, why));
            return;
        }
        t.super_visit_with(self);
    }
}

struct Offender<'tcx> {
    inst: Instance<'tcx>,
    ty: Ty<'tcx>,
    why: &'static str,
    /// the instance of a verified function that leaves a bound to its instantiations
    obligation: bool,
}

/// The check on the instances of `mono` (its errors are reported through rustc's diagnostics; the
/// caller stops the pass if there are errors). It runs after the lifetime checks, which record
/// the obligations that rule 1 leaves to the instantiations.
pub(crate) fn check_reach<'tcx>(
    tcx: TyCtxt<'tcx>,
    mono: &MonoItems<'tcx>,
    facts: &FunFactsTable,
    verus_items: &crate::verus_items::VerusItems,
) {
    // (vstd's and std's own code is trusted, and there is no other crate whose instances it runs)
    if is_trusted_crate(tcx, rustc_span::def_id::LOCAL_CRATE) {
        return;
    }
    let mut base_obligations: HashMap<DefId, Obligation> = HashMap::new();
    for (root, params, alias) in crate::rustc_implied_bounds::take_obligations() {
        let o = base_obligations
            .entry(root.to_def_id())
            .or_insert_with(|| Obligation { params: vec![], aliases: vec![] });
        o.params.extend(params);
        o.params.sort();
        o.params.dedup();
        o.aliases.push(alias);
    }
    let cx = Cx {
        tcx,
        facts,
        verus_items,
        classes: Default::default(),
        hazards: Default::default(),
        missing_mir: mono.missing_mir.iter().map(|i| i.def_id()).collect(),
        base_obligations,
        obligations: Default::default(),
    };
    crate::reach_generic::check_generic_bodies(&cx);
    if mono.instances.len() > MAX_INSTANCES {
        tcx.dcx().err(format!(
            "Verus cannot check the {} function instances of this crate against rust-lang/rust#84366 (the limit is {MAX_INSTANCES})",
            mono.instances.len()
        ));
        tcx.dcx().abort_if_errors();
    }
    // An inlined callee whose type arguments cannot be resolved runs code that is not in the
    // list: fail closed
    for u in &mono.unresolved_inlined {
        tcx.dcx().span_err(
            u.span,
            format!(
                "Verus cannot follow the code that rustc inlined from `{}` into `{}`: its type arguments could not be resolved",
                tcx.def_path_str(u.callee),
                u.host
            ),
        );
    }

    let mut offenders: Vec<Offender<'tcx>> = vec![];
    for &inst in &mono.instances {
        if let Some((ty, why, obligation)) = cx.offends(inst) {
            offenders.push(Offender { inst, ty, why, obligation });
        }
    }

    let mut reported: HashSet<(Span, String)> = HashSet::new();
    for o in offenders {
        // Only a use in verified code is reported (an instantiation of a verified generic
        // function is verified code, whoever made its arguments). Code that Verus does not
        // verify and that calls other code that it does not verify is outside the guarantee,
        // as everywhere else.
        let span = match walk_users(&cx, mono, o.inst) {
            Use::Verified(span) => span,
            // (the body of an instance with an obligation is verified code, whoever made its
            // arguments)
            Use::Unverified if !mono.users_unknown() && !o.obligation => continue,
            // (the uses of some item are not known: an offender that no known user leads to may
            // be used from verified code through it, so it is reported where it is defined)
            Use::Unverified => tcx.def_span(o.inst.def_id()),
            // (nothing in the crate uses the instance: report it where it is defined)
            Use::None => tcx.def_span(o.inst.def_id()),
        };
        if !reported.insert((span, format!("{}", o.ty))) {
            continue;
        }
        let what = if o.obligation {
            let base = cx.base_obligation(tcx.typeck_root_def_id(o.inst.def_id()));
            let relies = match base {
                Some(b) => format!(
                    "whose body relies on a bound that rustc proves from the components of \
                     the type arguments (for `{}`) and that the function leaves to its \
                     instantiations",
                    b.aliases.join("`, `")
                ),
                None => "which passes the type on to a function that leaves such a bound \
                         to its instantiations"
                    .to_string(),
            };
            format!("this code runs `{}`, {relies}, with the type `{}`: {}. ", o.inst, o.ty, o.why)
        } else {
            format!(
                "this code runs `{}`, {}, with the type `{}`: {}. ",
                o.inst,
                cx.unchecked_description(o.inst.def_id()),
                o.ty,
                o.why
            )
        };
        tcx.dcx().span_err(
            span,
            format!(
                "{what}rustc does not include the regions of the signature of a closure, \
                 function item or coroutine in its outlives components, so a bound `F: 'a` on \
                 such a type `F` holds even when the signature mentions a shorter region, and \
                 rustc then proves that a projection `<F as Trait>::Assoc` outlives `'a` from \
                 it (rust-lang/rust#84366): code that does not verify that can use the \
                 projection after the region has ended. Verus rejects such a type as an \
                 argument of that code (use a closure or a function whose signature has only \
                 lifetimes that it binds)"
            ),
        );
    }
}

/// Whether an instance is used from verified code
enum Use {
    /// by a verified function (an instance of it, also one with a hidden-region type among its
    /// arguments), at this span
    Verified(Span),
    /// only by code that Verus does not verify
    Unverified,
    /// by nothing
    None,
}

/// The use of `inst` that the verified code makes, or that leads to it: through the functions
/// that pass the instance on (those whose arguments contain such a type: instances of generic
/// functions, trusted or not) up to a verified function. A use of an instance that MIR inlining
/// removed from the collector's list is the use of the instance that had it inlined, at the
/// inlined call (`MonoItems::users_of`).
fn walk_users<'a, 'tcx>(cx: &Cx<'a, 'tcx>, mono: &MonoItems<'tcx>, inst: Instance<'tcx>) -> Use {
    if mono.users_of(inst).is_empty() {
        return Use::None;
    }
    let mut queue = VecDeque::new();
    let mut seen = HashSet::new();
    queue.push_back(inst);
    while let Some(item) = queue.pop_front() {
        for u in mono.users_of(item) {
            if !seen.insert(u.user) {
                continue;
            }
            match cx.class(u.user.def_id()) {
                Class::Verified => return Use::Verified(u.span),
                // (does not run)
                Class::Ghost => {}
                // (code that passes the type on)
                Class::Trusted => queue.push_back(u.user),
                Class::Unchecked if cx.hidden_in_args(u.user).is_some() => queue.push_back(u.user),
                Class::NoLifetimeChecks if cx.hidden_in_hazard_args(u.user).is_some() => {
                    queue.push_back(u.user)
                }
                // (unverified code made the type: not a use in verified code)
                Class::Unchecked | Class::NoLifetimeChecks => {}
            }
        }
    }
    Use::Unverified
}

//! The check of generic bodies for rust-lang/rust#84366, in the verification pass (after the
//! lifetime checks).
//!
//! `reach` rejects an instance of a function that Verus does not check when the instance has a
//! closure, function item or coroutine type with a hidden region among its generic arguments. It
//! sees the instances that the crate itself runs. A verified generic function of a library can
//! also be instantiated by a crate that Verus does not build, and no Verus run sees that
//! instance. So the body of a verified generic function (and of its closures and coroutines) is
//! checked here without instances: a type is a candidate when it contains
//! - a closure, function item or coroutine type with a hidden region (`hidden_region_reason`), or
//! - a closure, coroutine or async closure type whose signature mentions a type parameter or a
//!   projection (it has a hidden region in an instance that instantiates the parameter with a
//!   reference), or
//! - an opaque type whose hidden type is such a type (revealed here, as the collector sees the
//!   revealed type),
//!
//! and a candidate is rejected where the body passes it, also inside another type, to code that
//! Verus does not check:
//! - a callee that `Instance::try_resolve` resolves in the body's typing environment to an
//!   unchecked function (all generic arguments of the resolved instance), including the impls
//!   that an unsizing coercion to a `dyn` type dispatches to and the `Drop` impls that dropping a
//!   value runs;
//! - a callee that resolves to a verified function: at the type parameters that the callee's
//!   body passes on in the same way (`leak`: a fixpoint over the verified generic functions of
//!   this crate; for a verified function of another crate and for a trusted function, the
//!   parameters that a where-clause mentions: `hazard`, as in the caller-side rule that the
//!   reachability check replaced);
//! - a callee that cannot be resolved because it depends on a type parameter (a method of a trait
//!   on `T`): at the parameters that `hazard` gives for the trait's item.
//!
//! The soundness argument is in the commit message of the change that added this file.
//!
//! Obligations on instantiations: where rule 1 (`rustc_implied_bounds::unstated_outlives_of_alias`)
//! finds that a body needs a bound on a projection of its type parameters that no where-clause
//! states, and the function is one that only this crate can run (`is_open` is false), the bound is
//! left to its instantiations (`rustc_implied_bounds::OBLIGATIONS`). Such a
//! function's obligated parameters must not be instantiated with a type that holds a closure,
//! function item or coroutine with a hidden region: `reach` rejects such an instance, and this
//! check propagates the obligation to the verified generic callers in the crate that are not open
//! (`Checker::oblig`, in the same fixpoint as `leak`), and rejects a use in an open function
//! that passes a type that mentions its parameters. The argument is in the commit message of the
//! change that added the obligations.

use crate::reach::{Class, Cx};
use crate::rustc_implied_bounds::{hidden_region_reason, implied_bound_types};
use rustc_hir::def::DefKind;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{self, CastKind, Rvalue, TerminatorKind};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    self, ClauseKind, GenericArgsRef, Instance, InstanceKind, Ty, TyCtxt, TyKind,
    TypeSuperVisitable, TypeVisitable, TypeVisitableExt, TypeVisitor, TypingEnv,
};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::{HashMap, HashSet};

/// A callee (or a function item) with its generic arguments, in a generic body
struct Callee<'tcx> {
    span: Span,
    def: DefId,
    args: GenericArgsRef<'tcx>,
}

/// The uses in one body: the callees that it can run, with the types that it passes to them
#[derive(Default)]
struct Uses<'tcx> {
    callees: Vec<Callee<'tcx>>,
}

/// Collects, from the MIR of a body, every function item type that occurs in it (a call, a
/// function item value, a function item inside another type), the types whose `Drop` impls the
/// body can run, and the sources of unsizing coercions to `dyn` types
struct Collect<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    env: TypingEnv<'tcx>,
    span: Span,
    uses: Uses<'tcx>,
    seen_tys: HashSet<Ty<'tcx>>,
}

struct FnDefs<'tcx>(Vec<(DefId, GenericArgsRef<'tcx>)>);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for FnDefs<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if let TyKind::FnDef(def, args) = t.kind() {
            self.0.push((*def, args.skip_binder()));
        }
        t.super_visit_with(self);
    }
}

impl<'a, 'tcx> Collect<'a, 'tcx> {
    fn push(&mut self, def: DefId, args: GenericArgsRef<'tcx>) {
        let args = self.tcx.normalize_erasing_regions(self.env, ty::Unnormalized::new_wip(args));
        self.uses.callees.push(Callee { span: self.span, def, args });
    }

    /// The `Drop` impls that dropping a value of the type `ty` runs: those of the types in it
    fn drops(&mut self, ty: Ty<'tcx>) {
        struct Adts<'tcx>(Vec<(DefId, GenericArgsRef<'tcx>)>);
        impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Adts<'tcx> {
            fn visit_ty(&mut self, t: Ty<'tcx>) {
                if let TyKind::Adt(def, args) = t.kind() {
                    self.0.push((def.did(), args));
                }
                t.super_visit_with(self);
            }
        }
        let mut v = Adts(Vec::new());
        ty.visit_with(&mut v);
        for (adt, args) in v.0 {
            if let Some(dtor) = self.tcx.adt_destructor(adt) {
                self.push(dtor.did, args);
            }
        }
    }

    /// The pairs `(source, dyn type)` of an unsizing coercion from `src` to `tgt`
    fn unsized_pairs(&self, src: Ty<'tcx>, tgt: Ty<'tcx>, out: &mut Vec<(Ty<'tcx>, Ty<'tcx>)>) {
        if let TyKind::Dynamic(..) = tgt.kind() {
            if !matches!(src.kind(), TyKind::Dynamic(..)) {
                out.push((src, tgt));
            }
            return;
        }
        if let (Some(s), Some(t)) = (src.builtin_deref(true), tgt.builtin_deref(true)) {
            return self.unsized_pairs(s, t, out);
        }
        if let (TyKind::Adt(sd, sa), TyKind::Adt(td, ta)) = (src.kind(), tgt.kind())
            && sd == td
        {
            for (a, b) in sa.iter().zip(ta.iter()) {
                if let (Some(a), Some(b)) = (a.as_type(), b.as_type())
                    && a != b
                {
                    self.unsized_pairs(a, b, out);
                }
            }
        }
    }

    /// The methods of the traits of the `dyn` type `dyn_ty` that a value of the type `src`
    /// dispatches to, and the destructor of `src`
    fn dyn_source(&mut self, src: Ty<'tcx>, dyn_ty: Ty<'tcx>) {
        let tcx = self.tcx;
        self.drops(src);
        let TyKind::Dynamic(preds, _) = dyn_ty.kind() else { return };
        let Some(principal) = preds.principal() else { return };
        let trait_ref = principal.with_self_ty(tcx, src);
        for tr in rustc_infer::traits::util::supertraits(tcx, trait_ref) {
            let tr = tcx.instantiate_bound_regions_with_erased(tr);
            for item in tcx.associated_items(tr.def_id).in_definition_order() {
                if item.is_fn()
                    && !tcx.generics_require_sized_self(item.def_id)
                    && tcx
                        .generics_of(item.def_id)
                        .own_params
                        .iter()
                        .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                {
                    self.push(item.def_id, tr.args);
                }
            }
        }
    }
}

impl<'a, 'tcx> Visitor<'tcx> for Collect<'a, 'tcx> {
    fn visit_ty(&mut self, ty: Ty<'tcx>, _: mir::visit::TyContext) {
        if !self.seen_tys.insert(ty) {
            return;
        }
        let mut v = FnDefs(Vec::new());
        ty.visit_with(&mut v);
        for (def, args) in v.0 {
            self.push(def, args);
        }
    }

    fn visit_statement(&mut self, st: &mir::Statement<'tcx>, loc: mir::Location) {
        self.span = st.source_info.span;
        self.super_statement(st, loc);
    }

    fn visit_terminator(&mut self, term: &mir::Terminator<'tcx>, loc: mir::Location) {
        self.span = term.source_info.span;
        if let TerminatorKind::Drop { place, .. } = &term.kind {
            let ty = place.ty(&self.body.local_decls, self.tcx).ty;
            self.drops(ty);
        }
        self.super_terminator(term, loc);
    }

    fn visit_rvalue(&mut self, rv: &Rvalue<'tcx>, loc: mir::Location) {
        if let Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), op, tgt) = rv {
            let src = op.ty(&self.body.local_decls, self.tcx);
            let mut pairs = Vec::new();
            self.unsized_pairs(src, *tgt, &mut pairs);
            for (s, d) in pairs {
                let s = self.tcx.normalize_erasing_regions(self.env, ty::Unnormalized::new_wip(s));
                self.dyn_source(s, d);
            }
        }
        self.super_rvalue(rv, loc);
    }
}

/// The type parameters (by index) that occur in a type. A closure, coroutine or async closure
/// type is entered at its signature and captures: its own generic arguments are those of the
/// enclosing item, which the type does not use by that.
struct ParamsIn(HashSet<u32>);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for ParamsIn {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        match t.kind() {
            TyKind::Param(p) => {
                self.0.insert(p.index);
            }
            TyKind::Closure(_, args) => {
                let c = args.as_closure();
                c.sig().visit_with(self);
                c.tupled_upvars_ty().visit_with(self);
            }
            TyKind::Coroutine(_, args) => {
                let c = args.as_coroutine();
                c.return_ty().visit_with(self);
                c.yield_ty().visit_with(self);
                c.resume_ty().visit_with(self);
                c.tupled_upvars_ty().visit_with(self);
            }
            TyKind::CoroutineClosure(_, args) => {
                let c = args.as_coroutine_closure();
                c.coroutine_closure_sig().visit_with(self);
                c.tupled_upvars_ty().visit_with(self);
            }
            _ => t.super_visit_with(self),
        }
    }
}

/// A closure, function item or coroutine type that has a hidden region, or can have one in an
/// instance (its signature mentions a type parameter or a projection), also behind an opaque
/// type
/// How many opaque types `Candidate` reveals one inside the other (more counts as a candidate)
const OPAQUE_DEPTH: u32 = 8;

struct Candidate<'tcx> {
    tcx: TyCtxt<'tcx>,
    found: Option<(Ty<'tcx>, &'static str)>,
    seen: HashSet<Ty<'tcx>>,
    depth: u32,
}

fn mentions_param<'tcx, T: TypeVisitable<TyCtxt<'tcx>>>(v: &T) -> bool {
    v.has_type_flags(
        ty::TypeFlags::HAS_PARAM
            | ty::TypeFlags::HAS_TY_PROJECTION
            | ty::TypeFlags::HAS_TY_OPAQUE
            | ty::TypeFlags::HAS_TY_INHERENT
            | ty::TypeFlags::HAS_TY_FREE_ALIAS,
    )
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Candidate<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if self.found.is_some() || !self.seen.insert(t) {
            return;
        }
        if let Some(why) = hidden_region_reason(t) {
            self.found = Some((t, why));
            return;
        }
        let mentions = match t.kind() {
            TyKind::Closure(_, args) => mentions_param(&args.as_closure().sig()),
            TyKind::Coroutine(_, args) => {
                let c = args.as_coroutine();
                mentions_param(&c.return_ty())
                    || mentions_param(&c.yield_ty())
                    || mentions_param(&c.resume_ty())
            }
            TyKind::CoroutineClosure(_, args) => {
                mentions_param(&args.as_coroutine_closure().coroutine_closure_sig())
            }
            _ => false,
        };
        if mentions {
            self.found = Some((
                t,
                "its signature mentions a type parameter, so an instance that instantiates the \
                 parameter with a reference gives it a region in its signature",
            ));
            return;
        }
        if let TyKind::Alias(_, alias) = t.kind()
            && let ty::AliasTyKind::Opaque { def_id } = alias.kind
        {
            if self.depth >= OPAQUE_DEPTH {
                // (fail closed: a chain of opaque types that is this long is not followed, so
                // the type counts as one that holds a closure with a hidden region)
                self.found = Some((
                    t,
                    "it is an opaque type that is nested too deeply for Verus to reveal, so it \
                     may hold a closure, function item or coroutine with a hidden region",
                ));
                return;
            }
            // (the collector sees the revealed type)
            let hidden = self.tcx.type_of(def_id).instantiate(self.tcx, alias.args).skip_norm_wip();
            self.depth += 1;
            hidden.visit_with(self);
            self.depth -= 1;
        }
        t.super_visit_with(self);
    }
}

struct Checker<'a, 'tcx> {
    cx: &'a Cx<'a, 'tcx>,
    /// the type parameters of each verified generic function of the crate that its body passes
    /// to code that Verus does not check (by index)
    leak: HashMap<DefId, HashSet<u32>>,
    hazards: HashMap<DefId, HashSet<u32>>,
    /// the type parameters of each verified generic function of the crate that a type with a
    /// hidden region must not instantiate (see `Cx::obligations`)
    oblig: HashMap<DefId, HashSet<u32>>,
}

impl<'a, 'tcx> Checker<'a, 'tcx> {
    /// The parameters of the item `def` that its code can use through a projection (rust-lang/rust#84366):
    /// for a trusted item (std, vstd: its body is trusted not to derive the outlives bound of a
    /// projection from the components of its arguments) the parameters that occur in a projection
    /// type of its signature, fields or where-clauses that no where-clause normalizes; for any other
    /// item the parameters that a where-clause mentions other than by `Sized` or an outlives
    /// bound (only through a clause can code use an operation or a projection of a parameter, and
    /// any clause lets it pass a type that contains the parameter on), and for an item of another
    /// crate also the parameters with an implied outlives bound.
    fn hazard(&mut self, def: DefId) -> &HashSet<u32> {
        if !self.hazards.contains_key(&def) {
            let h = hazard_params(self.cx, def);
            self.hazards.insert(def, h);
        }
        &self.hazards[&def]
    }

    fn positions(
        &self,
        args: GenericArgsRef<'tcx>,
        which: &HashSet<u32>,
        obligation: bool,
        out: &mut Vec<(Ty<'tcx>, bool)>,
    ) {
        for (i, a) in args.iter().enumerate() {
            if which.contains(&(i as u32))
                && let Some(t) = a.as_type()
            {
                out.push((t, obligation));
            }
        }
    }

    /// The types that the use `(def, args)` passes to code that Verus does not check, or (the
    /// second component, `true`) to a type parameter that the callee's body leaves a bound to
    fn sinks(
        &mut self,
        env: TypingEnv<'tcx>,
        def: DefId,
        args: GenericArgsRef<'tcx>,
    ) -> Vec<(Ty<'tcx>, bool)> {
        let cx = self.cx;
        let tcx = cx.tcx;
        let mut out = Vec::new();
        match Instance::try_resolve(tcx, env, def, args) {
            Ok(Some(inst)) => match inst.def {
                InstanceKind::Item(d) => {
                    if matches!(tcx.def_kind(d), DefKind::Ctor(..)) {
                        return out;
                    }
                    match cx.class(d) {
                        Class::Unchecked => {
                            out.extend(
                                inst.args.iter().filter_map(|a| a.as_type()).map(|t| (t, false)),
                            );
                        }
                        Class::Ghost => {}
                        Class::Trusted | Class::NoLifetimeChecks => {
                            let h = self.hazard(d).clone();
                            self.positions(inst.args, &h, false, &mut out);
                        }
                        Class::Verified => {
                            let root = tcx.typeck_root_def_id(d);
                            let o = self.oblig.get(&root).cloned().unwrap_or_default();
                            let h = match self.leak.get(&root) {
                                Some(l) => l.clone(),
                                None => self.hazard(d).clone(),
                            };
                            self.positions(inst.args, &o, true, &mut out);
                            self.positions(
                                inst.args,
                                &h.difference(&o).copied().collect(),
                                false,
                                &mut out,
                            );
                        }
                    }
                }
                // Not a use of an item: a call through a `dyn` object runs the methods that the
                // coercion that made the object selected (`Collect::dyn_source` reports them
                // there); an intrinsic runs no Rust code; a shim (closure-once, fn-pointer,
                // clone, drop glue, reify) runs only the closure body (checked with its
                // function), the function item types that occur in the body (collected as uses)
                // and the `Drop` impls of the types in it (`Collect::drops`).
                _ => {}
            },
            // (the callee depends on a type parameter)
            _ => {
                let h = self.hazard(def).clone();
                self.positions(args, &h, false, &mut out);
            }
        }
        out
    }
}

pub(crate) fn hazard_params<'a, 'tcx>(cx: &Cx<'a, 'tcx>, def: DefId) -> HashSet<u32> {
    struct Params {
        out: HashSet<u32>,
        in_projection: bool,
        normalized: Vec<String>,
        inside: bool,
    }
    impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Params {
        fn visit_ty(&mut self, t: Ty<'tcx>) {
            match t.kind() {
                TyKind::Param(p) if !self.in_projection || self.inside => {
                    self.out.insert(p.index);
                }
                TyKind::Alias(_, alias)
                    if self.in_projection
                        && matches!(alias.kind, ty::AliasTyKind::Projection { .. })
                        && !self.normalized.contains(&format!("{alias:?}")) =>
                {
                    let saved = self.inside;
                    self.inside = true;
                    t.super_visit_with(self);
                    self.inside = saved;
                    return;
                }
                _ => {}
            }
            t.super_visit_with(self);
        }
    }
    let tcx = cx.tcx;
    let external = !def.is_local() && cx.class(def) == Class::Trusted;
    let mut params = Params {
        out: HashSet::new(),
        in_projection: external,
        normalized: Vec::new(),
        inside: false,
    };
    let env = tcx.param_env(def);
    if external {
        for clause in env.caller_bounds() {
            if let ClauseKind::Projection(p) = clause.kind().skip_binder()
                && matches!(p.projection_term.kind, ty::AliasTermKind::ProjectionTy { .. })
            {
                params.normalized.push(format!("{:?}", p.projection_term.expect_ty()));
            }
        }
        match tcx.def_kind(def) {
            DefKind::Fn | DefKind::AssocFn | DefKind::Ctor(..) => {
                tcx.fn_sig(def).instantiate_identity().skip_norm_wip().visit_with(&mut params);
            }
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                for variant in tcx.adt_def(def).variants() {
                    for field in &variant.fields {
                        tcx.type_of(field.did)
                            .instantiate_identity()
                            .skip_norm_wip()
                            .visit_with(&mut params);
                    }
                }
            }
            _ => {}
        }
    }
    for clause in env.caller_bounds() {
        match clause.kind().skip_binder() {
            ClauseKind::TypeOutlives(_) | ClauseKind::RegionOutlives(_) => continue,
            ClauseKind::Trait(p)
                if [
                    tcx.lang_items().sized_trait(),
                    tcx.lang_items().meta_sized_trait(),
                    tcx.lang_items().pointee_sized_trait(),
                ]
                .contains(&Some(p.def_id())) =>
            {
                continue;
            }
            _ => {}
        }
        clause.visit_with(&mut params);
    }
    if !def.is_local() && !external {
        // (an implied outlives bound of a function of another crate)
        for (t, _) in implied_bound_types(tcx, def) {
            if let TyKind::Param(p) = t.kind() {
                params.out.insert(p.index);
            } else {
                t.visit_with(&mut params);
            }
        }
    }
    params.out
}

/// Whether code that Verus does not see can run the function `def` of the crate: it is reachable
/// from outside the crate (a public item, or an item of a public type or trait), exported by name,
/// or a method of a trait or of a trait impl (code of another crate can dispatch to it for a
/// type that it makes)
fn is_open(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let Some(local) = def.as_local() else { return true };
    if tcx.def_kind(def) == DefKind::AssocFn
        && (tcx.trait_of_assoc(def).is_some() || tcx.trait_impl_of_assoc(def).is_some())
    {
        return true;
    }
    tcx.effective_visibilities(()).is_reachable(local)
        || tcx.codegen_fn_attrs(def).contains_extern_indicator()
}

/// The bodies of the verified generic function `root`: it, and the closures, coroutines and
/// constant blocks in it (a local body always has MIR, so the filter on `is_mir_available`
/// drops nothing that runs; a nested `const` item or `static` has no generic parameters of
/// `root`, so it runs no instance that depends on them)
fn bodies<'tcx>(tcx: TyCtxt<'tcx>, root: rustc_span::def_id::LocalDefId) -> Vec<DefId> {
    std::iter::once(root.to_def_id())
        .chain(tcx.nested_bodies_within(root).iter().map(|d| d.to_def_id()))
        .filter(|d| {
            matches!(
                tcx.def_kind(*d),
                DefKind::Fn
                    | DefKind::AssocFn
                    | DefKind::Closure
                    | DefKind::SyntheticCoroutineBody
                    | DefKind::AnonConst
            ) && tcx.is_mir_available(*d)
        })
        .collect()
}

fn uses_of_body<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> (Uses<'tcx>, TypingEnv<'tcx>) {
    let env = TypingEnv::post_analysis(tcx, def);
    let body = tcx.optimized_mir(def);
    let mut c = Collect {
        tcx,
        body,
        env,
        span: body.span,
        uses: Uses::default(),
        seen_tys: HashSet::new(),
    };
    c.visit_body(body);
    // (the functions that MIR inlining removed from the body: the callee of each `inlined` scope)
    for data in body.source_scopes.iter() {
        // (MIR inlining inlines only items, never shims: another kind of instance does not
        // occur in `inlined`)
        if let Some((callee, span)) = data.inlined
            && let InstanceKind::Item(d) = callee.def
        {
            c.span = span;
            c.push(d, callee.args);
        }
    }
    (c.uses, env)
}

/// Checks the bodies of the verified generic functions of the crate (see the module's
/// documentation). Errors are reported through rustc's diagnostics.
pub(crate) fn check_generic_bodies<'a, 'tcx>(cx: &Cx<'a, 'tcx>) {
    let tcx = cx.tcx;
    let mut roots = Vec::new();
    for local in tcx.hir_body_owners() {
        let def = local.to_def_id();
        if tcx.is_typeck_child(def)
            || !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
            || !tcx.generics_of(def).requires_monomorphization(tcx)
            || cx.class(def) != Class::Verified
        {
            continue;
        }
        roots.push(local);
    }
    if roots.is_empty() {
        return;
    }
    let mut ck =
        Checker { cx, leak: HashMap::new(), hazards: HashMap::new(), oblig: HashMap::new() };
    let mut uses: Vec<(DefId, Vec<(Uses<'tcx>, TypingEnv<'tcx>)>)> = Vec::new();
    for &r in &roots {
        ck.leak.insert(r.to_def_id(), HashSet::new());
        // The bounds that rule 1 left to the instantiations (`rustc_implied_bounds::OBLIGATIONS`)
        // are obligations only where every instance of the function is one that this crate
        // makes
        let base = cx.base_obligation(r.to_def_id());
        if let Some(b) = base {
            if is_open(tcx, r.to_def_id()) {
                tcx.dcx().span_err(
                    tcx.def_span(r),
                    format!(
                        "this function needs that `{}` outlives a region, and the where-clauses of \
                         the item do not say so. rustc proves such a bound from the components of \
                         the arguments of the projection (`F: 'a` for `<F as Trait>::Assoc: 'a`), \
                         which is wrong for a closure, function item or coroutine `F` whose \
                         signature mentions a shorter region (rust-lang/rust#84366). A crate that \
                         Verus does not build can run this function, so it cannot leave the bound \
                         to the callers. Add a where-clause `{}: 'r` for the region `'r` (the \
                         callers must then prove it), or make the function private",
                        b.aliases.join("`, `"),
                        b.aliases.first().cloned().unwrap_or_default()
                    ),
                );
            } else {
                ck.oblig.insert(r.to_def_id(), b.params.iter().copied().collect());
            }
        }
        uses.push((
            r.to_def_id(),
            bodies(tcx, r).into_iter().map(|d| uses_of_body(tcx, d)).collect(),
        ));
    }
    // The parameters of each function that its body passes on, to a fixpoint (a function's
    // summary depends on those of its callees)
    loop {
        let mut changed = false;
        for (root, bodies) in &uses {
            for (u, env) in bodies {
                for c in &u.callees {
                    for (t, obligation) in ck.sinks(*env, c.def, c.args) {
                        let mut p = ParamsIn(HashSet::new());
                        t.visit_with(&mut p);
                        // (an open function cannot pass its parameter on to an obligation: that
                        // is an error below)
                        if obligation && !is_open(tcx, *root) {
                            let set = ck.oblig.entry(*root).or_default();
                            for i in &p.0 {
                                changed |= set.insert(*i);
                            }
                        }
                        let set = ck.leak.get_mut(root).unwrap();
                        for i in p.0 {
                            changed |= set.insert(i);
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    *cx.obligations.borrow_mut() = ck.oblig.clone();
    // A generic function of the crate that Verus does not verify and that code of another crate
    // can run is not checked above, and its instances are not seen: it must not pass a type that
    // mentions its parameters to a function with an obligation
    if !ck.oblig.is_empty() {
        for local in tcx.hir_body_owners() {
            let def = local.to_def_id();
            if tcx.is_typeck_child(def)
                || !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
                || !tcx.generics_of(def).requires_monomorphization(tcx)
                || matches!(cx.class(def), Class::Verified | Class::Ghost)
                || !is_open(tcx, def)
            {
                continue;
            }
            for b in bodies(tcx, local) {
                let (u, _) = uses_of_body(tcx, b);
                for c in &u.callees {
                    let Some(o) = ck.oblig.get(&tcx.typeck_root_def_id(c.def)) else { continue };
                    let passes_param = c.args.iter().enumerate().any(|(i, a)| {
                        o.contains(&(i as u32)) && a.as_type().is_some_and(|t| mentions_param(&t))
                    });
                    if passes_param {
                        tcx.dcx().span_err(
                            c.span,
                            format!(
                                "this generic code, which Verus does not verify and which a crate \
                                 that Verus does not build can run, passes a type that mentions \
                                 its type parameters to `{}`, whose body leaves a bound to its \
                                 callers: it holds when the type has no closure, function item or \
                                 coroutine with a hidden region (rust-lang/rust#84366). Make this \
                                 function private, or state the bound in a where-clause of `{}`",
                                tcx.def_path_str(c.def),
                                tcx.def_path_str(c.def)
                            ),
                        );
                    }
                }
            }
        }
    }
    // The check
    let mut reported: HashSet<(Span, String)> = HashSet::new();
    for (root, bodies) in &uses {
        for (u, env) in bodies {
            for c in &u.callees {
                for (t, obligation) in ck.sinks(*env, c.def, c.args) {
                    let mut p = ParamsIn(HashSet::new());
                    t.visit_with(&mut p);
                    if obligation && !p.0.is_empty() && is_open(tcx, *root) {
                        if reported.insert((c.span, format!("{t}"))) {
                            tcx.dcx().span_err(
                                c.span,
                                format!(
                                    "this code passes the type `{t}` to `{}`, whose body leaves a \
                                     bound to its callers: it holds when the type has no closure, \
                                     function item or coroutine with a hidden region \
                                     (rust-lang/rust#84366). A crate that Verus does not build \
                                     can run this function with such a type, so the function must \
                                     be private, or `{}` must state the bound in a where-clause",
                                    tcx.def_path_str(c.def),
                                    tcx.def_path_str(c.def)
                                ),
                            );
                        }
                        continue;
                    }
                    let mut v = Candidate { tcx, found: None, seen: HashSet::new(), depth: 0 };
                    t.visit_with(&mut v);
                    let Some((ty, why)) = v.found else { continue };
                    if !reported.insert((c.span, format!("{ty}"))) {
                        continue;
                    }
                    tcx.dcx().span_err(
                        c.span,
                        format!(
                            "this generic code can run code that Verus does not verify with the \
                             type `{ty}`: {why}. A crate that Verus does not build can instantiate \
                             the function so that the type has a region in its signature. \
                             rustc does not include the regions of the signature of a closure, \
                             function item or coroutine in its outlives components, so a bound \
                             `F: 'a` on such a type `F` holds even when the signature mentions a \
                             shorter region, and rustc then proves that a projection \
                             `<F as Trait>::Assoc` outlives `'a` from it (rust-lang/rust#84366): \
                             code that Verus does not verify can use the projection after the \
                             region has ended. Verus rejects such a type as an argument of code \
                             that it does not verify (use a closure or a function whose \
                             signature has only lifetimes that it binds)"
                        ),
                    );
                }
            }
        }
    }
}

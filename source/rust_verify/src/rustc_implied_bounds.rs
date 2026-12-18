//! Rejects the shapes through which open rustc soundness bugs let verified code prove false
//! `ensures` (rust-lang/rust#100051, #164416, #84591).
//!
//! Verus relies on rustc's lifetime and borrow check for exec code. rustc checks the body of an
//! item under the outlives bounds that the item's assumed-well-formed types imply (the types of
//! its signature, the self type and trait arguments of its impl), and a caller of the item
//! proves them by the well-formedness of the types it passes. When rustc computes these bounds
//! from a type that it has not normalized, the item assumes a bound that no caller proves
//! (#100051, #164416). When rustc elaborates a higher-ranked predicate to a predicate of a
//! supertrait, the supertrait predicate can lose the implied bound of the arguments of the
//! subtrait predicate, which the bound-variable instances then lack (#84591).
//!
//! The bounds are computed by rustc: the types are given to its `implied_outlives_bounds`
//! query (the well-formedness obligations of the type, normalized), the same query that rustc's
//! borrow checker calls. The computation fails closed (a failing query or normalization, a region
//! that the computation cannot place and a type it cannot handle are errors), and the shapes that
//! the rules recognize are rejected. The list of shapes is not complete.
use rustc_data_structures::smallvec::SmallVec;
use rustc_infer::infer::canonical::OriginalQueryValues;
use rustc_infer::infer::{InferCtxt, InferOk, TyCtxtInferExt};
use rustc_infer::traits::query::OutlivesBound;
use rustc_infer::traits::query::type_op::ImpliedOutlivesBounds;
use rustc_middle::infer::canonical::QueryRegionConstraints;
use rustc_middle::traits::ObligationCause;
use rustc_middle::ty::outlives::{Component, push_outlives_components};
use rustc_middle::ty::{
    self, ClauseKind, ParamEnv, Region, RegionKind, Ty, TyCtxt, TyKind, TypeSuperVisitable,
    TypeVisitable, TypeVisitableExt, TypeVisitor, TypingMode, Unnormalized,
};
use rustc_span::def_id::DefId;
use rustc_trait_selection::traits::ObligationCtxt;

type Bound<'tcx> = OutlivesBound<'tcx>;

/// Asks rustc for the implied outlives bounds of the types of `ty` (as its borrow checker does
/// for the types of a signature). An error means the computation failed.
fn query_bounds<'tcx>(
    infcx: &InferCtxt<'tcx>,
    param_env: ParamEnv<'tcx>,
    ty: Ty<'tcx>,
) -> Result<Vec<Bound<'tcx>>, ()> {
    let tcx = infcx.tcx;
    let mut vals = OriginalQueryValues::default();
    let canonical =
        infcx.canonicalize_query(param_env.and(ImpliedOutlivesBounds { ty }), &mut vals);
    let Ok(response) = tcx.implied_outlives_bounds((canonical, false)) else {
        return Err(());
    };
    let mut constraints = QueryRegionConstraints::default();
    let Ok(InferOk { value: bounds, .. }) = infcx
        .instantiate_nll_query_response_and_region_obligations(
            &ObligationCause::dummy(),
            param_env,
            &vals,
            response,
            &mut constraints,
        )
    else {
        return Err(());
    };
    Ok(bounds)
}

/// `sup: sub` between two regions, or the bound on a type
fn is_trivial(b: &Bound<'_>) -> bool {
    match b {
        OutlivesBound::RegionSubRegion(sub, sup) => {
            sub == sup || matches!(sup.kind(), RegionKind::ReStatic)
        }
        _ => false,
    }
}

/// With `binder`, a lifetime bound by a higher-ranked predicate is shown by its name, and an
/// elided one as `'_` (otherwise an elided lifetime is shown with its index, which tells apart
/// the elided lifetimes of one item).
fn show_region<'tcx>(tcx: TyCtxt<'tcx>, r: Region<'tcx>, binder: bool) -> String {
    match r.kind() {
        RegionKind::ReLateParam(lp) => match lp.kind {
            ty::LateParamRegionKind::Named(d) => {
                let n = tcx.item_name(d).to_string();
                // (all elided lifetimes are called `'_`)
                if n == "'_" && !binder { format!("'_#{}", d.index.as_u32()) } else { n }
            }
            ty::LateParamRegionKind::NamedAnon(_, n) => n.to_string(),
            ty::LateParamRegionKind::Anon(i) => format!("'_{i}"),
            ty::LateParamRegionKind::ClosureEnv => "'env".to_string(),
        },
        _ => format!("{r}"),
    }
}

fn show_bound<'tcx>(tcx: TyCtxt<'tcx>, b: &Bound<'tcx>, binder: bool) -> String {
    match b {
        OutlivesBound::RegionSubRegion(sub, sup) => {
            format!("`{}: {}`", show_region(tcx, *sup, binder), show_region(tcx, *sub, binder))
        }
        OutlivesBound::RegionSubParam(sub, p) => {
            format!("`{p}: {}`", show_region(tcx, *sub, binder))
        }
        OutlivesBound::RegionSubAlias(sub, a) => {
            format!("`{a}: {}`", show_region(tcx, *sub, binder))
        }
    }
}

/// A type parameter, or a projection whose self type is one (`T`, `<T as Trait>::A`)
fn is_param_rooted<'tcx>(ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        TyKind::Param(_) => true,
        TyKind::Alias(_, a) if matches!(a.kind, ty::AliasTyKind::Projection { .. }) => {
            is_param_rooted(a.self_ty())
        }
        _ => false,
    }
}

struct MentionsRegion(bool);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for MentionsRegion {
    fn visit_region(&mut self, r: Region<'tcx>) {
        if !matches!(r.kind(), RegionKind::ReStatic) {
            self.0 = true;
        }
    }
}

/// The environment in which a caller normalizes: the predicates of the item that a caller
/// cannot discharge by an impl, and that the item can rely on.
///
/// A caller instantiates the type parameters of the item with its own types and proves each
/// trait and projection predicate of the item by impls. Inside the item such a predicate can
/// make a projection rigid (rustc prefers where-clauses to impls) that the caller normalizes
/// (rust-lang/rust#100051). Dropping a predicate only makes the check stricter. Kept are:
/// * the predicates other than trait and projection predicates (outlives, well-formedness);
/// * the trait and projection predicates that mention no lifetime (`[T]: Index<I>`): such a
///   predicate makes rigid only projections whose arguments are the types and parameters of
///   the predicate, which contain no lifetime, so the item and a caller (which proves the
///   well-formedness of the types it passes) cannot differ in the outlives bounds of the
///   projection. (A predicate that mentions a lifetime, also a bound one, can make a
///   projection with lifetimes rigid, which is the hole.)
/// * the trait and projection predicates whose self type is a type parameter or a projection on
///   one (`T: Trait`, `<T as Trait>::A == X`), without them a projection on a type parameter
///   cannot be normalized in any environment, and only if the types of the predicate imply no
///   outlives bound that the explicit bounds of the item and the input types of an `Fn` trait
///   reference of the predicate do not state: a caller does not prove the bound that the
///   arguments imply either (`T: Trait<&'b &'a ()>` with a blanket impl; plain rustc accepts
///   this and reads freed memory).
/// Every other trait or projection predicate (`for<'a, 'b> &'a &'b T: Trait`, `Vec<&'a T>:
/// Trait`) is dropped, also when it mentions a type parameter.
fn caller_env<'tcx>(
    tcx: TyCtxt<'tcx>,
    infcx: &InferCtxt<'tcx>,
    param_env: ParamEnv<'tcx>,
) -> ParamEnv<'tcx> {
    let keep = param_env.caller_bounds().filter(|c| {
        let self_ty = match c.kind().skip_binder() {
            ClauseKind::Trait(p) => p.trait_ref.self_ty(),
            ClauseKind::Projection(p) => p.projection_term.self_ty(),
            _ => return true,
        };
        let mut m = MentionsRegion(false);
        c.kind().visit_with(&mut m);
        !m.0 || (is_param_rooted(self_ty)
            && matches!(unproven_clause_bounds(tcx, infcx, param_env, *c, false), Ok(v) if v.is_empty()))
    });
    ParamEnv::new(tcx, keep)
}

/// The bounds that the explicit predicates of the typing environment state
fn env_bounds<'tcx>(tcx: TyCtxt<'tcx>, param_env: ParamEnv<'tcx>) -> Vec<Bound<'tcx>> {
    let mut out = Vec::new();
    for clause in param_env.caller_bounds() {
        if let Some(c) = clause.as_region_outlives_clause() {
            if let Some(ty::OutlivesClause(a, b)) = c.no_bound_vars() {
                out.push(OutlivesBound::RegionSubRegion(b, a));
            }
        } else if let Some(c) = clause.as_type_outlives_clause() {
            if let Some(ty::OutlivesClause(t, r)) = c.no_bound_vars() {
                let mut comps: SmallVec<[Component<TyCtxt<'tcx>>; 4]> = SmallVec::new();
                push_outlives_components(tcx, t, &mut comps);
                for comp in comps {
                    match comp {
                        Component::Region(r1) => out.push(OutlivesBound::RegionSubRegion(r, r1)),
                        Component::Param(p) => out.push(OutlivesBound::RegionSubParam(r, p)),
                        Component::Alias(_, a) => out.push(OutlivesBound::RegionSubAlias(r, a)),
                        _ => {}
                    }
                }
            }
        }
    }
    out
}

/// Whether `sup: sub` follows from the region bounds `known` (reflexive, transitive, and
/// `'static` outlives everything)
fn region_outlives<'tcx>(known: &[Bound<'tcx>], sup: Region<'tcx>, sub: Region<'tcx>) -> bool {
    let mut seen = vec![sup];
    let mut i = 0;
    while i < seen.len() {
        let r = seen[i];
        i += 1;
        if r == sub || matches!(r.kind(), RegionKind::ReStatic) {
            return true;
        }
        for b in known {
            if let OutlivesBound::RegionSubRegion(s, p) = b {
                if *p == r && !seen.contains(s) {
                    seen.push(*s);
                }
            }
        }
    }
    false
}

/// Whether the bound `b` follows from `known`
fn implied_by<'tcx>(known: &[Bound<'tcx>], b: &Bound<'tcx>) -> bool {
    if is_trivial(b) {
        return true;
    }
    match b {
        OutlivesBound::RegionSubRegion(sub, sup) => region_outlives(known, *sup, *sub),
        OutlivesBound::RegionSubParam(sub, p) => known.iter().any(|k| {
            matches!(k, OutlivesBound::RegionSubParam(s, q) if q == p && region_outlives(known, *s, *sub))
        }),
        OutlivesBound::RegionSubAlias(sub, a) => known.iter().any(|k| {
            matches!(k, OutlivesBound::RegionSubAlias(s, b) if b == a && region_outlives(known, *s, *sub))
        }),
    }
}

/// A type contains a projection one of whose arguments contains a higher-ranked `dyn` type
/// (`dyn for<'h> Tr<'h>`; the object type has bound variables), rust-lang/rust#164416
struct ProjectionThroughHigherRankedDyn<'tcx> {
    in_projection: u32,
    found: Option<Ty<'tcx>>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for ProjectionThroughHigherRankedDyn<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        match t.kind() {
            TyKind::Alias(_, ty::AliasTy { kind: ty::AliasTyKind::Projection { .. }, .. }) => {
                self.in_projection += 1;
                t.super_visit_with(self);
                self.in_projection -= 1;
            }
            TyKind::Dynamic(preds, _) => {
                if self.in_projection > 0
                    && self.found.is_none()
                    && preds.iter().any(|p| !p.bound_vars().is_empty())
                {
                    self.found = Some(t);
                }
                t.super_visit_with(self);
            }
            _ => t.super_visit_with(self),
        }
    }
}

pub(crate) fn unnormalized_bound_msg(
    what: &str,
    ty: &str,
    bound: &str,
    kind: &str,
    is_const: bool,
) -> String {
    if is_const {
        // rustc assumes no types for a const when it checks the const; the check is about the
        // uses of the const (rust-lang/rust#164506)
        return format!(
            "{what}: the type `{ty}` {kind}. rustc checks the initializer of a const without \
             assuming the bounds that its type implies, but computes the bounds that a use of \
             the const assumes from the type before normalization (this matters for a type with a \
             function pointer type in it), so no user proves {bound} (rust-lang/rust#164506). \
             Verus rejects such a type in every const, associated const and static, and does \
             not support function pointer types. State the type with the projection \
             normalized, or state the bound in the where-clauses of the impl"
        );
    }
    format!(
        "{what}: the type `{ty}` {kind}. rustc assumes the outlives bounds that the types of an \
         item imply when it checks the item, and a caller proves them by the well-formedness of \
         the types it passes, but rustc computes part of these bounds from the type before \
         normalization, so no caller proves {bound} (rust-lang/rust#100051, #164416). \
         Verus relies on rustc's lifetime check and rejects such an item"
    )
}

/// The item `id` (a function, or an impl) assumes the types `tcx.assumed_wf_types(id)` to be
/// well-formed. Returns an error message when one of them implies an outlives bound that is
/// neither implied by the same type after normalization nor by the explicit predicates of the
/// item, or when the computation fails, or when a projection goes through a higher-ranked `dyn`.
/// For a const, an associated const or a static, the type of the item is checked too.
pub(crate) fn unnormalized_implied_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: DefId,
    what: &str,
) -> Option<String> {
    let local = id.as_local()?;
    let param_env = tcx.param_env(id);
    let infcx = tcx.infer_ctxt().build(TypingMode::non_body_analysis());
    let mut tys: Vec<Ty<'tcx>> = tcx.assumed_wf_types(local).iter().map(|(t, _)| *t).collect();
    // The type of a const, an associated const or a static is not among the assumed types
    // (rustc assumes nothing for it), but it is checked in the same way: rustc computes the bounds
    // it implies before normalization (rust-lang/rust#164506 has the shape of #100051 there).
    let is_const = matches!(
        tcx.def_kind(id),
        rustc_hir::def::DefKind::Const
            | rustc_hir::def::DefKind::AssocConst
            | rustc_hir::def::DefKind::Static { .. }
    );
    if is_const {
        tys.push(tcx.type_of(id).instantiate_identity().skip_norm_wip());
    }
    let fail = |ty: Ty<'tcx>, why: &str| {
        Some(unnormalized_bound_msg(
            what,
            &format!("{ty}"),
            "the bounds it implies",
            &format!("has implied bounds that cannot be computed ({why}); this is rejected"),
            is_const,
        ))
    };
    // The bounds that the types imply after normalization (all of them: a caller proves the
    // well-formedness of the types of all its arguments), and the unnormalized ones to check.
    // A caller normalizes in its own environment, which can differ from the item's: in the
    // item, a where-clause can make a projection rigid that normalizes with an impl in a caller
    // (rust-lang/rust#100051), so the bounds must follow after normalization in the
    // environment of the item and in an environment without the trait predicates that a caller
    // proves by impls (those that mention no type parameter).
    let mut unnormalized_bounds: Vec<(Ty<'tcx>, Vec<Bound<'tcx>>)> = Vec::new();
    for ty in &tys {
        let ty = *ty;
        let mut v = ProjectionThroughHigherRankedDyn { in_projection: 0, found: None };
        ty.visit_with(&mut v);
        if let Some(d) = v.found {
            return Some(format!(
                "{what}: the type `{ty}` contains a projection whose arguments go through the \
                 higher-ranked trait object type `{d}`. rustc computes the outlives bounds that \
                 the type implies before normalizing the projection, and assumes bounds that no \
                 caller proves (rust-lang/rust#164416). Verus relies on rustc's lifetime check \
                 and rejects such a signature"
            ));
        }
        if !ty.has_free_regions() {
            continue;
        }
        if ty.has_escaping_bound_vars() || ty.has_non_region_infer() {
            return fail(ty, "escaping bound variables");
        }
        let Ok(unnormalized) = query_bounds(&infcx, param_env, ty) else {
            return fail(ty, "the query failed");
        };
        unnormalized_bounds.push((ty, unnormalized));
    }
    for normalization_env in [param_env, caller_env(tcx, &infcx, param_env)] {
        let mut known = env_bounds(tcx, param_env);
        for (ty, unnormalized) in &unnormalized_bounds {
            let ty = *ty;
            if !ty.has_aliases() {
                // (without aliases, normalization does not change the type)
                known.extend(unnormalized.iter().cloned());
                continue;
            }
            let ocx = ObligationCtxt::new(&infcx);
            let normalized = match ocx.deeply_normalize(
                &ObligationCause::dummy(),
                normalization_env,
                Unnormalized::new_wip(ty),
            ) {
                Ok(n) => infcx.deeply_resolve_ignoring_regions(n),
                Err(_) => return fail(ty, "normalization failed"),
            };
            if normalized == ty {
                known.extend(unnormalized.iter().cloned());
                continue;
            }
            if normalized.has_non_region_infer() {
                return fail(ty, "normalization left inference variables");
            }
            match query_bounds(&infcx, param_env, normalized) {
                Ok(b) => known.extend(b),
                Err(()) => return fail(ty, "the query failed on the normalized type"),
            }
        }
        for (ty, unnormalized) in &unnormalized_bounds {
            for b in unnormalized {
                if !implied_by(&known, b) {
                    return Some(unnormalized_bound_msg(
                        what,
                        &format!("{ty}"),
                        &show_bound(tcx, b, false),
                        "implies an outlives bound that does not follow from the types after \
                         normalization or from the where-clauses",
                        is_const,
                    ));
                }
            }
        }
    }
    None
}

/// Whether a region is bound by the binder that is liberated by `liberate_binder`
fn is_own<'tcx>(r: Region<'tcx>) -> bool {
    match r.kind() {
        RegionKind::ReLateParam(lp) => lp.scope == rustc_span::def_id::CRATE_DEF_ID.to_def_id(),
        _ => false,
    }
}

struct HasOwn {
    found: bool,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for HasOwn {
    fn visit_region(&mut self, r: Region<'tcx>) {
        if is_own(r) {
            self.found = true;
        }
    }
}

fn involves_own<'tcx>(b: &Bound<'tcx>) -> bool {
    match b {
        OutlivesBound::RegionSubRegion(sub, sup) => is_own(*sub) || is_own(*sup),
        OutlivesBound::RegionSubParam(sub, _) => is_own(*sub),
        OutlivesBound::RegionSubAlias(sub, a) => {
            let mut v = HasOwn { found: false };
            a.args.visit_with(&mut v);
            is_own(*sub) || v.found
        }
    }
}

/// The types among the arguments of a trait or projection predicate, from which rustc implies
/// bounds
fn clause_types<'tcx>(kind: ClauseKind<'tcx>) -> Option<Vec<Ty<'tcx>>> {
    match kind {
        ClauseKind::Trait(p) => Some(p.trait_ref.args.types().collect()),
        ClauseKind::Projection(p) => {
            let mut v: Vec<Ty<'tcx>> = p.projection_term.args.types().collect();
            if let Some(t) = p.term.as_type() {
                v.push(t);
            }
            Some(v)
        }
        _ => None,
    }
}

/// The bounds implied by the types of the predicate (with the binder liberated)
fn clause_bounds<'tcx>(
    infcx: &InferCtxt<'tcx>,
    param_env: ParamEnv<'tcx>,
    kind: ClauseKind<'tcx>,
) -> Result<Vec<Bound<'tcx>>, ()> {
    let mut out = Vec::new();
    for ty in clause_types(kind).ok_or(())? {
        if ty.has_escaping_bound_vars() || ty.has_non_region_infer() {
            return Err(());
        }
        if ty.has_free_regions() {
            out.extend(query_bounds(infcx, param_env, ty)?);
        }
    }
    Ok(out)
}

/// The input types of a clause that is a trait or projection predicate of `Fn`, `FnMut` or
/// `FnOnce` (the tuple of the arguments)
fn fn_input_tuple<'tcx>(tcx: TyCtxt<'tcx>, kind: ClauseKind<'tcx>) -> Option<Ty<'tcx>> {
    match kind {
        ClauseKind::Trait(p) => {
            tcx.fn_trait_kind_from_def_id(p.trait_ref.def_id).map(|_| p.trait_ref.args.type_at(1))
        }
        ClauseKind::Projection(p) => {
            let trait_id = p.projection_term.trait_def_id(tcx);
            tcx.fn_trait_kind_from_def_id(trait_id).map(|_| p.projection_term.args.type_at(1))
        }
        _ => None,
    }
}

/// The non-trivial outlives bounds that the types of the trait or projection predicate `clause`
/// imply (its binder liberated; with `only_own`, only those that involve a lifetime of the
/// binder) and that follow neither from the explicit outlives predicates of `param_env` nor
/// from the bounds that the input types of an `Fn`/`FnMut`/`FnOnce` trait reference in the
/// predicate imply.
///
/// Why the input types of an `Fn` trait reference are exempt: `for<'a> F: Fn<(&'a T,)>` implies
/// `T: 'a` for every instance of `'a`. Every use of the predicate for a lifetime `'x` is a
/// call or a projection `<F as FnOnce<(&'x T,)>>::Output` that names the input type `&'x T`,
/// and rustc checks a named type for well-formedness, so the code that uses the predicate has
/// `T: 'x` proven. (The output types are not exempt: `Fn(&'a ()) -> &'a &'b ()` implies `'b:
/// 'a` through the output, which nobody names.) The exemption is for the bounds of the
/// predicate's own input types only, so it does not help a different predicate in the item.
/// Returns an error when the bounds cannot be computed.
fn unproven_clause_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    infcx: &InferCtxt<'tcx>,
    param_env: ParamEnv<'tcx>,
    clause: ty::Clause<'tcx>,
    only_own: bool,
) -> Result<Vec<Bound<'tcx>>, ()> {
    let own_scope = rustc_span::def_id::CRATE_DEF_ID.to_def_id();
    let kind = tcx.liberate_late_bound_regions(own_scope, clause.kind());
    if clause_types(kind).is_none() {
        return Ok(Vec::new());
    }
    let mut bounds = clause_bounds(infcx, param_env, kind)?;
    bounds.retain(|b| !is_trivial(b) && (!only_own || involves_own(b)));
    if bounds.is_empty() {
        return Ok(bounds);
    }
    let mut known = env_bounds(tcx, param_env);
    if let Some(tuple) = fn_input_tuple(tcx, kind) {
        if tuple.has_escaping_bound_vars() || tuple.has_non_region_infer() {
            return Err(());
        }
        if tuple.has_free_regions() {
            known.extend(query_bounds(infcx, param_env, tuple)?);
        }
    }
    bounds.retain(|b| !implied_by(&known, b));
    Ok(bounds)
}

/// rust-lang/rust#84591: `S: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()>` implies the bound
/// `'a: 'b` by its arguments, and rustc elaborates the predicate to
/// `S: for<'a, 'b> Supertrait<'a, 'b>` (under the same binder), whose arguments imply nothing.
/// Callers prove the predicate by an impl, without proving the implied bound for each pair of
/// regions, and the supertrait predicate then holds for regions that do not satisfy it.
///
/// For a higher-ranked trait or projection predicate `clause`, replaces the variables of its
/// binder by regions of no item, and for each predicate that rustc elaborates from it (the
/// supertraits, transitively) compares the outlives bounds that the arguments imply. Returns
/// an error message when the original arguments imply a non-trivial bound that involves a
/// lifetime of the binder, and the elaborated predicate neither implies it nor do the
/// explicit predicates of the item. (`F: Fn(&T)`, that is, `for<'a> Fn<(&'a T,)>`, implies
/// `T: 'a`, and so do its elaborated predicates `FnMut`, `FnOnce`, which take the same
/// arguments.)
pub(crate) fn higher_ranked_elaboration_loses_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    param_env_src: DefId,
    clause: ty::Clause<'tcx>,
    what: &str,
) -> Option<String> {
    if clause.kind().bound_vars().is_empty() {
        return None;
    }
    if clause_types(clause.kind().skip_binder()).is_none() {
        return None;
    }
    let own_scope = rustc_span::def_id::CRATE_DEF_ID.to_def_id();
    let param_env = tcx.param_env(param_env_src);
    let infcx = tcx.infer_ctxt().build(TypingMode::non_body_analysis());
    let env = env_bounds(tcx, param_env);
    let liberate = |c: ty::Clause<'tcx>| tcx.liberate_late_bound_regions(own_scope, c.kind());
    let fail = |why: &str| {
        Some(format!(
            "{what}: the higher-ranked predicate `{clause}` has implied outlives bounds that \
             cannot be computed ({why}); this is rejected (rust-lang/rust#84591)"
        ))
    };
    // Every higher-ranked predicate: a bound that its types imply for the bound lifetimes must
    // be stated by the item or implied by the input types of an `Fn` trait reference of the
    // predicate. Callers prove the predicate by an impl or a closure type without proving the
    // implied bound for each instance of the binder, so nothing else proves it
    // (rust-lang/rust#84591, #152489).
    match unproven_clause_bounds(tcx, &infcx, param_env, clause, true) {
        Err(()) => return fail("the query failed"),
        Ok(unproven) => {
            if let Some(b) = unproven.first() {
                return Some(format!(
                    "{what}: the higher-ranked predicate `{clause}` implies the outlives bound {} \
                     through its arguments, which involves a lifetime bound by the predicate (an elided \
                     lifetime is shown as `'_`). A \
                     caller proves the predicate without proving the bound for each instance of \
                     the bound lifetimes (and rustc may normalize a closure or trait object type \
                     to a type that is not well-formed), and code that uses the predicate can \
                     assume a bound that nobody proves (rust-lang/rust#84591 and rust-lang/rust#152489). The \
                     bound is about a lifetime that the predicate introduces, so it cannot be \
                     stated in a where-clause. For an `Fn`, `FnMut` or `FnOnce` bound whose \
                     output borrows a type parameter `B` that no input type mentions \
                     (`F: Fn(&A) -> &B`), either require `B: 'static`, or mention `B` in an \
                     input type (`F: Fn(&Pair<A, B>) -> &B`), or, if the output does not borrow \
                     from the argument, give the output a lifetime of the item \
                     (`F: Fn(&A) -> &'x B`; this changes which closures are accepted). For any \
                     other predicate, write its types so that they do not imply the bound. \
                     See the section on higher-ranked bounds in the chapter on the trusted \
                     computing base of the guide. Verus relies on rustc's lifetime check and \
                     rejects such a predicate",
                    show_bound(tcx, b, true)
                ));
            }
        }
    }
    let Ok(orig_bounds) = clause_bounds(&infcx, param_env, liberate(clause)) else {
        return fail("the query failed");
    };
    let orig_bounds: Vec<Bound<'tcx>> =
        orig_bounds.into_iter().filter(|b| !is_trivial(b) && involves_own(b)).collect();
    if orig_bounds.is_empty() {
        return None;
    }
    for elab in rustc_infer::traits::util::elaborate(tcx, [clause]) {
        if elab == clause || clause_types(elab.kind().skip_binder()).is_none() {
            continue;
        }
        let elab_kind = liberate(elab);
        // (a predicate that mentions no lifetime of the binder, such as `F: Sized`, is the same
        // for every instance of the bound lifetimes: no instance can lack a bound)
        let mut mentions = HasOwn { found: false };
        elab_kind.visit_with(&mut mentions);
        if !mentions.found {
            continue;
        }
        let Ok(mut known) = clause_bounds(&infcx, param_env, elab_kind) else {
            return fail("the query failed on an elaborated predicate");
        };
        known.extend(env.iter().cloned());
        for b in &orig_bounds {
            if !implied_by(&known, b) {
                return Some(format!(
                    "{what}: the higher-ranked predicate `{clause}` implies the outlives bound {} \
                     through its arguments, which involves a lifetime bound by the predicate, but \
                     the predicate `{elab}` that rustc elaborates from it does not imply it. A \
                     bound that is not proven for each instance of the bound lifetimes can be \
                     assumed by code that uses the elaborated predicate (rust-lang/rust#84591). \
                     Verus relies on rustc's lifetime check and rejects such a predicate",
                    show_bound(tcx, b, true)
                ));
            }
        }
    }
    None
}

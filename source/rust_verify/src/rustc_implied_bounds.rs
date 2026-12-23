//! Rejects the shapes through which open rustc soundness bugs let verified code prove false
//! `ensures` (rust-lang/rust#100051, #164416, #84591, #84366).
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
//!
//! The outlives components of a closure, function item or coroutine type leave out the regions of
//! its signature (#84366); `hidden_region_type_in` rejects such a type where a callee or
//! another type can use a projection of it. (rust-lang/rust#97405, which is closed, was the
//! other path to the same bound: #97406 made rustc's two outlives paths agree on the permissive
//! rule that #84366 is about.)
use rustc_data_structures::smallvec::SmallVec;
use rustc_infer::infer::canonical::OriginalQueryValues;
use rustc_infer::infer::{InferCtxt, InferOk, TyCtxtInferExt};
use rustc_infer::traits::query::OutlivesBound;
use rustc_infer::traits::query::type_op::ImpliedOutlivesBounds;
use rustc_middle::infer::canonical::QueryRegionConstraints;
use rustc_middle::traits::ObligationCause;
use rustc_middle::ty::outlives::{Component, push_outlives_components};
use rustc_middle::ty::{
    self, ClauseKind, IsRigid, ParamEnv, Region, RegionKind, Ty, TyCtxt, TyKind, TypeFoldable,
    TypeSuperVisitable, TypeVisitable, TypeVisitableExt, TypeVisitor, TypingMode, Unnormalized,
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
            // (a region that stands for an erased one, see `distinct_erased_regions`)
            ty::LateParamRegionKind::Anon(i) if i >= FRESH_REGION_BASE => "'_".to_string(),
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
/// (`dyn for<'h> Tr<'h>`; the object type has bound variables), rust-lang/rust#164416, or a
/// higher-ranked function pointer type (`for<'h> fn(&'h ())`, the same mechanism through the
/// `FnOnce::Output` of the pointer; Verus does not convert function pointer types, but one can be
/// written inside a projection that rustc normalizes away)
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
            TyKind::FnPtr(sig_tys, _) => {
                if self.in_projection > 0
                    && self.found.is_none()
                    && !sig_tys.bound_vars().is_empty()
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
                 higher-ranked type `{d}`. rustc computes the outlives bounds that \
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
    // (the `dyn` and function pointer types in the types of the item, also those that a
    // projection normalizes away, see `higher_ranked_types_lose_bound`)
    for ty in &tys {
        if let Some(msg) = higher_ranked_types_lose_bound(tcx, id, ty, what) {
            return Some(msg);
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

// `dyn` types with associated type bindings (`dyn Fn(&A) -> B`, `dyn for<'h> Tr<'h, A = X>`) and
// function pointer types are higher-ranked types that stand for predicates of their values (`dyn for<'h> Tr<'h, A = X>` for `for<'h> D: Tr<'h>` and
// `for<'h> <D as Tr<'h>>::A == X`; `for<'h> fn(&'h ()) -> X` for `for<'h> F: Fn<(&'h (),)>` and
// `for<'h> <F as FnOnce<(&'h (),)>>::Output == X`), and rustc normalizes a projection on them to
// the instantiated binding or output without checking that it is well-formed
// (rust-lang/rust#152489), so rule 2 is applied to each of these predicates. Such a type can be
// written inside a projection that normalizes it away (`<<dyn for<'h> Tr<'h, A = X> as
// Tr<'_>>::A as Ext>::f`), where Verus never converts it, so the types are also found where they
// are written: in the types and predicates of items, and in the types written in bodies.

/// The `Fn` predicate and the `FnOnce::Output` projection of a callable type whose signature is
/// `sig` (the tuple of the inputs and the output, under the signature's binder), with a dummy self
/// type, as rustc's built-in impls give them
fn fn_trait_predicates<'tcx>(
    tcx: TyCtxt<'tcx>,
    sig: ty::Binder<'tcx, (Ty<'tcx>, Ty<'tcx>)>,
) -> Vec<ty::Clause<'tcx>> {
    let dummy = tcx.types.trait_object_dummy_self;
    let (Some(fn_trait), Some(fn_once_output)) =
        (tcx.lang_items().fn_trait(), tcx.lang_items().fn_once_output())
    else {
        return Vec::new();
    };
    let trait_pred: ty::PolyExistentialPredicate<'tcx> = sig.map_bound(|(tuple, _)| {
        ty::ExistentialPredicate::Trait(ty::ExistentialTraitRef::new(tcx, fn_trait, [tuple]))
    });
    let output_pred: ty::PolyExistentialPredicate<'tcx> = sig.map_bound(|(tuple, output)| {
        ty::ExistentialPredicate::Projection(ty::ExistentialProjection::new(
            tcx,
            fn_once_output,
            [tuple],
            output.into(),
        ))
    });
    vec![trait_pred.with_self_ty(tcx, dummy), output_pred.with_self_ty(tcx, dummy)]
}

/// The predicates that a value of the higher-ranked type `ty` satisfies by the type alone (by
/// rustc's built-in impls), with a dummy self type: the existential predicates of a `dyn` type;
/// for a safe function pointer, a safe function item and a closure, the `Fn` predicate and the
/// `FnOnce::Output` projection of its signature. An unsafe function pointer or function has no
/// `Fn` impl.
fn predicates_of_higher_ranked_type<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
) -> Vec<ty::Clause<'tcx>> {
    let dummy = tcx.types.trait_object_dummy_self;
    match ty.kind() {
        TyKind::Dynamic(preds, _) => preds.iter().map(|p| p.with_self_ty(tcx, dummy)).collect(),
        TyKind::FnPtr(sig_tys, hdr) if !hdr.safety().is_unsafe() => fn_trait_predicates(
            tcx,
            sig_tys.map_bound(|s| (Ty::new_tup(tcx, s.inputs()), s.output())),
        ),
        TyKind::FnDef(def_id, args) => {
            let sig = tcx.fn_sig(*def_id).instantiate(tcx, args.skip_binder()).skip_norm_wip();
            if sig.safety().is_unsafe() {
                return Vec::new();
            }
            fn_trait_predicates(tcx, sig.map_bound(|s| (Ty::new_tup(tcx, s.inputs()), s.output())))
        }
        TyKind::Closure(_, args) => {
            // (the inputs of a closure's signature are one tuple)
            let sig = args.as_closure().sig();
            match sig.skip_binder().inputs() {
                [_] => fn_trait_predicates(tcx, sig.map_bound(|s| (s.inputs()[0], s.output()))),
                _ => Vec::new(),
            }
        }
        _ => Vec::new(),
    }
}

/// The index of the first region of `distinct_erased_regions` (above the indices of the
/// anonymous late-bound regions of an item)
const FRESH_REGION_BASE: u32 = 1 << 30;

/// Replaces each erased region in `ty` by a free region of its own. The types that rustc's type
/// check records for a body have their free regions erased, and all erased regions are equal, so
/// the rule would take a bound on one of them (from the input types of an `Fn` predicate, say
/// `'h: 'x` from `&'x &'h ()`) as proof of a bound on another (`'h: 'a` from `&'a &'h ()` in the
/// output). With a region of its own for each occurrence, no bound on an erased region follows
/// from another one (stricter: the same lifetime written twice counts as two).
fn distinct_erased_regions<'tcx>(tcx: TyCtxt<'tcx>, scope: DefId, ty: Ty<'tcx>) -> Ty<'tcx> {
    let mut next = FRESH_REGION_BASE;
    rustc_type_ir::fold_regions(tcx, ty, |r, _| match r.kind() {
        RegionKind::ReErased => {
            next += 1;
            Region::new_late_param(tcx, scope, ty::LateParamRegionKind::Anon(next))
        }
        _ => r,
    })
}

/// Rule 2 for the predicates that the higher-ranked type `ty` stands for (see
/// `predicates_of_higher_ranked_type`), in the typing environment of `param_env_src`. `place`
/// names where the type occurs (`None`: the error is reported at the type). A lifetime of an
/// enclosing binder (a late-bound lifetime of the function whose signature contains `ty`, or a
/// lifetime of a higher-ranked type or predicate that contains `ty`) and an erased region (in a
/// body) count as regions of their own (`distinct_erased_regions`).
pub(crate) fn higher_ranked_type_loses_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    param_env_src: DefId,
    ty: Ty<'tcx>,
    place: Option<&str>,
) -> Option<String> {
    let kind = match ty.kind() {
        TyKind::Dynamic(..) => "trait object type",
        TyKind::FnPtr(..) => "function pointer type",
        TyKind::FnDef(..) => "function item type",
        TyKind::Closure(..) => "closure type",
        _ => return None,
    };
    let what = match place {
        None => format!("this {kind} `{ty}` has a higher-ranked bound"),
        Some(place) => format!("{place}: the {kind} `{ty}` has a higher-ranked bound"),
    };
    let erased = tcx.lifetimes.re_erased;
    let ty = rustc_type_ir::fold_regions(tcx, ty, |r, depth| match r.kind() {
        RegionKind::ReBound(ty::BoundVarIndexKind::Bound(db), _) if db >= depth => erased,
        _ => r,
    });
    let ty = distinct_erased_regions(tcx, param_env_src, ty);
    if ty.has_escaping_bound_vars() {
        return Some(format!(
            "{what}: the type has bound variables of an enclosing binder that are not \
             lifetimes; its implied outlives bounds cannot be computed (rust-lang/rust#152489)"
        ));
    }
    for clause in predicates_of_higher_ranked_type(tcx, ty) {
        if let Some(msg) = higher_ranked_elaboration_loses_bound(tcx, param_env_src, clause, &what)
        {
            return Some(msg);
        }
    }
    None
}

/// Collects the `dyn`, function pointer, function item and closure types in a type or predicate
/// (also inside projections, other such types, and binders)
struct HigherRankedTypes<'tcx> {
    found: Vec<Ty<'tcx>>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for HigherRankedTypes<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if matches!(
            t.kind(),
            TyKind::Dynamic(..) | TyKind::FnPtr(..) | TyKind::FnDef(..) | TyKind::Closure(..)
        ) {
            self.found.push(t);
        }
        t.super_visit_with(self);
    }
}

/// Rule 2 for every `dyn` and function pointer type in `value` (the types of an item, a predicate
/// of an item, a type written in a body). A lifetime of an enclosing binder (a `dyn` type in the
/// signature of a higher-ranked function pointer type that mentions its lifetimes) counts as a
/// region of its own, about which nothing is known (see `higher_ranked_type_loses_bound`).
pub(crate) fn higher_ranked_types_lose_bound<'tcx, T: TypeVisitable<TyCtxt<'tcx>>>(
    tcx: TyCtxt<'tcx>,
    param_env_src: DefId,
    value: &T,
    place: &str,
) -> Option<String> {
    let mut v = HigherRankedTypes { found: Vec::new() };
    value.visit_with(&mut v);
    for ty in v.found {
        if let Some(msg) = higher_ranked_type_loses_bound(tcx, param_env_src, ty, Some(place)) {
            return Some(msg);
        }
    }
    None
}

/// Finds the types written in a body (and in its closures and constant blocks), with the types
/// that rustc's type check recorded for them
struct WrittenTypes<'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: Vec<&'tcx ty::TypeckResults<'tcx>>,
    found: Vec<(rustc_span::Span, Option<Ty<'tcx>>)>,
}

impl<'tcx> rustc_hir::intravisit::Visitor<'tcx> for WrittenTypes<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_nested_body(&mut self, id: rustc_hir::BodyId) {
        // closures share the results of their typeck root; constant blocks have their own
        let owner = self.tcx.hir_body_owner_def_id(id);
        self.typeck.push(self.tcx.typeck(owner));
        let body = self.tcx.hir_body(id);
        self.visit_body(body);
        self.typeck.pop();
    }

    fn visit_ty(&mut self, t: &'tcx rustc_hir::Ty<'tcx, rustc_hir::AmbigArg>) {
        let ty = self.typeck.last().and_then(|r| r.node_type_opt(t.hir_id));
        self.found.push((t.span, ty));
        rustc_hir::intravisit::walk_ty(self, t);
    }
}

/// Rule 2 for the `dyn` and function pointer types in the types written in the body `body_id` of
/// the item `owner` (also through a type alias). In a body, rustc normalizes a projection on such
/// a type without Verus converting the type (`<<dyn for<'h> Fn(&'h ()) -> X as
/// FnOnce<(&(),)>>::Output as Tr>::f`), so the types are taken where they are written. rustc's
/// type check records the type of each written type, normalized and with its free regions erased
/// (which the rule treats as regions it cannot place, so it is stricter there; the inner types of
/// a projection are written types of their own). A written type without a recorded type is
/// rejected.
pub(crate) fn body_types_lose_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    body_id: rustc_hir::BodyId,
) -> Option<(rustc_span::Span, String)> {
    use rustc_hir::intravisit::Visitor;
    let mut v = WrittenTypes { tcx, typeck: Vec::new(), found: Vec::new() };
    v.visit_nested_body(body_id);
    let mut checked: std::collections::HashSet<Ty<'tcx>> = std::collections::HashSet::new();
    for (span, ty) in v.found {
        let Some(ty) = ty else {
            return Some((
                span,
                "Verus cannot find the type that rustc gives to this type, which it checks for \
                 higher-ranked types (rust-lang/rust#152489)"
                    .to_string(),
            ));
        };
        if !checked.insert(ty) {
            continue;
        }
        if let Some(msg) = higher_ranked_types_lose_bound(tcx, owner, &ty, "this type in a body") {
            return Some((span, msg));
        }
    }
    None
}

/// Rule 2 for an associated type of a trait (declared, or synthesized for `-> impl Trait` in a
/// trait method): its bounds (`type A: for<'a> Tr<'a, &'a X>`, also on a generic associated
/// type) and its own where-clauses (`type A<T> where for<'a> T: Tr<'a, &'a X>`), and the `dyn`
/// and function pointer types in them
pub(crate) fn associated_type_loses_bound<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<String> {
    let what = "this associated type has a bound";
    for clause in tcx.item_bounds(id).skip_binder().iter() {
        if let Some(msg) = higher_ranked_elaboration_loses_bound(tcx, id, clause, what) {
            return Some(msg);
        }
        if let Some(msg) = higher_ranked_types_lose_bound(tcx, id, &clause, what) {
            return Some(msg);
        }
    }
    let what = "this associated type has a where-clause";
    for (clause, _) in tcx.clauses_of(id).clauses.iter() {
        if let Some(msg) = higher_ranked_elaboration_loses_bound(tcx, id, *clause, what) {
            return Some(msg);
        }
        if let Some(msg) = higher_ranked_types_lose_bound(tcx, id, clause, what) {
            return Some(msg);
        }
    }
    None
}

/// The projections that mention a type parameter and that a type reaches
/// through its components, the arguments of its ADTs and (to a bounded depth) the types of the
/// fields of its ADTs (a struct with a field `Option<I::Item>` hides `I::Item` although
/// `Two<I>` names only `I`) and the captures of its closures and coroutines (a closure that
/// captures a value of the projection's type has the projection's components as its own).
struct HiddenAliases<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    out: Vec<Ty<'tcx>>,
    seen: std::collections::HashSet<Ty<'tcx>>,
    depth: u32,
    /// do not enter `Ghost` and `PhantomData`: they hold no value that code can use as one
    skip_ghost: bool,
    /// the first ADT whose fields were not entered because the nesting ran out of `FIELD_DEPTH`
    /// (the walk fails closed: such a type counts as hiding a projection)
    too_deep: Option<Ty<'tcx>>,
}

/// Whether `def` is `Ghost` or `PhantomData`, whose type arguments are not held by a value that
/// code can use as one. Not `Tracked`: a tracked value (a permission, or a reference to one) is
/// held for proofs, and a tracked reference that outlives what it refers to justifies a read of
/// freed memory.
fn holds_no_value(tcx: TyCtxt<'_>, def: ty::AdtDef<'_>) -> bool {
    let id = def.did();
    tcx.lang_items().phantom_data() == Some(id)
        || tcx.get_diagnostic_item(rustc_span::Symbol::intern("verus::verus_builtin::Ghost"))
            == Some(id)
}

/// How deep the fields of ADTs are entered by `HiddenAliases` (a field of a field of a field
/// ...). The types that are repeated are entered once (`seen`), so the bound only stops types
/// that nest this deeply (or grow with every level). A type that reaches the bound counts as
/// hiding a projection (`too_deep`): the walk fails closed.
const FIELD_DEPTH: u32 = 32;

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for HiddenAliases<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        let t = self
            .tcx
            .try_normalize_erasing_regions(self.typing_env, Unnormalized::new_wip(t))
            .unwrap_or(t);
        if !self.seen.insert(t) {
            return;
        }
        match t.kind() {
            // (an opaque type is not collected: rustc checks that its hidden type names only the
            // parameters that the opaque type captures, which are its arguments)
            TyKind::Alias(_, alias)
                if matches!(alias.kind, ty::AliasTyKind::Projection { .. }) && t.has_param() =>
            {
                self.out.push(t);
            }
            TyKind::Adt(def, _) if self.skip_ghost && holds_no_value(self.tcx, *def) => {}
            TyKind::Adt(def, args) => {
                for a in args.iter() {
                    a.visit_with(self);
                }
                if self.depth >= FIELD_DEPTH {
                    if self.too_deep.is_none()
                        && def.variants().iter().any(|v| !v.fields.is_empty())
                    {
                        self.too_deep = Some(t);
                    }
                } else {
                    self.depth += 1;
                    for variant in def.variants() {
                        for field in &variant.fields {
                            field.ty(self.tcx, args).visit_with(self);
                        }
                    }
                    self.depth -= 1;
                }
            }
            // the values that a closure or coroutine holds (its outlives components)
            TyKind::Closure(_, args) => args.as_closure().upvar_tys().visit_with(self),
            TyKind::Coroutine(_, args) => args.as_coroutine().upvar_tys().visit_with(self),
            TyKind::FnDef(..) => {}
            _ => t.super_visit_with(self),
        }
    }
}

/// Whether `alias` is known to outlive every region without the help of rustc's rule for the
/// components of its arguments: `item_bounds` of the associated type say `'static`.
fn alias_is_static<'tcx>(tcx: TyCtxt<'tcx>, alias: Ty<'tcx>) -> bool {
    let TyKind::Alias(_, a) = alias.kind() else { return false };
    let ty::AliasTyKind::Projection { def_id } = a.kind else { return false };
    tcx.item_bounds(def_id).iter_instantiated(tcx, a.args).any(|c| {
        let c = c.skip_norm_wip();
        matches!(
            c.as_type_outlives_clause().and_then(|c| c.no_bound_vars()),
            Some(ty::OutlivesClause(t, r)) if t == alias && r.is_static()
        )
    })
}

/// The outlives bounds that the item `def` assumes: those of its where-clauses and those that the
/// types of its signature imply (`&'a F` implies `F: 'a`), as `(type, region)` for `type: 'region`
/// and `(region, region)` for `'a: 'b`. `None` when rustc cannot compute them.
struct ItemBounds<'tcx> {
    types: Vec<(Ty<'tcx>, Region<'tcx>)>,
    regions: Vec<(Region<'tcx>, Region<'tcx>)>,
}

fn item_bounds_of<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> Option<ItemBounds<'tcx>> {
    let local = def.as_local()?;
    let env = tcx.param_env(def);
    let mut out = ItemBounds { types: Vec::new(), regions: Vec::new() };
    for c in env.caller_bounds() {
        if let Some(ty::OutlivesClause(t, r)) =
            c.as_type_outlives_clause().and_then(|c| c.no_bound_vars())
        {
            out.types.push((t, r));
        }
        if let Some(ty::OutlivesClause(a, b)) =
            c.as_region_outlives_clause().and_then(|c| c.no_bound_vars())
        {
            out.regions.push((a, b));
        }
    }
    let infcx = tcx.infer_ctxt().build(TypingMode::non_body_analysis());
    for (ty, _) in tcx.assumed_wf_types(local).iter() {
        for b in query_bounds(&infcx, env, *ty).ok()? {
            match b {
                OutlivesBound::RegionSubRegion(sub, sup) => out.regions.push((sup, sub)),
                OutlivesBound::RegionSubParam(sub, p) => out.types.push((p.to_ty(tcx), sub)),
                OutlivesBound::RegionSubAlias(sub, a) => {
                    // the rigidity of the alias is not part of what the bound says
                    out.types.push((Ty::new_alias(tcx, IsRigid::Yes, a), sub));
                    out.types.push((Ty::new_alias(tcx, IsRigid::No, a), sub));
                }
            }
        }
    }
    Some(out)
}

/// Whether a bound for one of the regions `stated` covers the region `r`: it is `r`, `'static`,
/// or a region that the bounds of the item say outlives `r` (`'a: 'b`, transitively)
fn covers<'tcx>(bounds: &ItemBounds<'tcx>, stated: &[Region<'tcx>], r: Region<'tcx>) -> bool {
    let mut reached: Vec<Region<'tcx>> = stated.to_vec();
    let mut i = 0;
    while i < reached.len() {
        let from = reached[i];
        i += 1;
        if from.is_static() || from == r {
            return true;
        }
        for (a, b) in &bounds.regions {
            if *a == from && !reached.contains(b) {
                reached.push(*b);
            }
        }
    }
    false
}

/// The type parameters that `alias` mentions
fn params_of<'tcx>(alias: Ty<'tcx>) -> Vec<Ty<'tcx>> {
    struct Params<'tcx>(Vec<Ty<'tcx>>);
    impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Params<'tcx> {
        fn visit_ty(&mut self, t: Ty<'tcx>) {
            if let TyKind::Param(_) = t.kind() {
                self.0.push(t);
            }
            t.super_visit_with(self);
        }
    }
    let mut params = Params(Vec::new());
    alias.visit_with(&mut params);
    params.0
}

/// A projection that `ty` hides and that the where-clauses of the item `def` do
/// not say outlives anything (a clause `A: 'r` for exactly that type `A`, up to regions)
fn unstated_hidden_alias<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    ty: Ty<'tcx>,
    needs_static: bool,
) -> Option<(Ty<'tcx>, bool)> {
    let mut v = HiddenAliases {
        tcx,
        typing_env: ty::TypingEnv::non_body_analysis(tcx, def),
        out: Vec::new(),
        seen: Default::default(),
        depth: 0,
        skip_ghost: false,
        too_deep: None,
    };
    ty.visit_with(&mut v);
    if let Some(deep) = v.too_deep {
        return Some((deep, true));
    }
    let bounds = item_bounds_of(tcx, def);
    'next: for a in v.out {
        let erased = tcx.erase_and_anonymize_regions(a);
        if alias_is_static(tcx, a) {
            continue;
        }
        // Unknown bounds (rustc cannot compute the implied bounds): nothing is accepted.
        if let Some(bounds) = &bounds {
            // the regions of the bounds that state `a: 'r`
            let stated: Vec<Region<'tcx>> = bounds
                .types
                .iter()
                .filter(|(t, _)| tcx.erase_and_anonymize_regions(*t) == erased)
                .map(|(_, r)| *r)
                .collect();
            if needs_static {
                if stated.iter().any(|r| r.is_static()) {
                    continue 'next;
                }
            } else if !stated.is_empty() {
                // rustc proves `a: 'x` from `P: 'r` of a parameter `P` of `a` (the components
                // of the projection) for every `'x` that `'r` outlives, so a stated bound has
                // to cover the regions of the bounds on the parameters
                let params = params_of(a);
                if bounds
                    .types
                    .iter()
                    .filter(|(t, _)| params.contains(t))
                    .all(|(_, r)| covers(bounds, &stated, *r))
                {
                    continue 'next;
                }
            }
        }
        return Some((a, false));
    }
    None
}

/// Whether `ty` contains a `dyn` type
struct HasDyn(bool);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for HasDyn {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if matches!(t.kind(), TyKind::Dynamic(..)) {
            self.0 = true;
        }
        t.super_visit_with(self);
    }
}

/// The places in a body where rustc needs that a type outlives a region, for which rustc can
/// accept a type that hides a projection (`needs_outlives`): the source of an unsizing coercion
/// to a `dyn` type, which must outlive the `dyn` type's region bound, and the type of a callee
/// clause `T: 'r` (instantiated), which the call must prove.
struct OutlivesNeeds<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a rustc_middle::mir::Body<'tcx>,
    /// (span, type, why, whether the region is `'static`: the where-clause or impl that needs
    /// the bound says `'static`; the region of every other need is unknown)
    needs: Vec<(rustc_span::Span, Ty<'tcx>, &'static str, bool)>,
    /// the sources of the unsizing coercions to `dyn` types (span, type)
    unsizings: Vec<(rustc_span::Span, Ty<'tcx>)>,
    /// the trait predicates that the code needs to hold (a callee's where-clause, the principal
    /// trait of a `dyn` type for the type that is coerced to it), for the impls that rustc
    /// selects for them and whose where-clauses can need a bound `T: 'r`
    trait_preds: Vec<(rustc_span::Span, ty::PolyTraitClause<'tcx>, &'static str)>,
    /// The types `T` of the bounds `T: 'r` that the signature of a callee implies (`&'a T` implies
    /// `T: 'a`), instantiated at the call. The call proves them from the types of its arguments
    /// and result, so they are needs of the same kind as a callee's where-clause. They are
    /// checked by `hidden_region_in_projecting_adt` only: a generic body that passes `&'a F::Out`
    /// has the bound from the signature it was given (see the guide).
    implied: Vec<(rustc_span::Span, Ty<'tcx>, &'static str)>,
    /// the implied bounds of a callee (types over its own parameters), computed once
    implied_cache: std::collections::HashMap<DefId, Vec<(Ty<'tcx>, bool)>>,
    /// the same for `implied_output_bound_types`
    implied_output_cache: std::collections::HashMap<DefId, Vec<Ty<'tcx>>>,
    /// a coercion to a `dyn` type whose impl the walk could not find (see `unsize_principal`):
    /// the check of the body is incomplete
    incomplete: bool,
}

/// The types `T` of the bounds `T: 'r` that the types of the signature of `callee` imply, over
/// the parameters of `callee` (`assumed_wf_types`, as `item_bounds_of`, for any item whose
/// signature rustc can read, also one of another crate)
pub(crate) fn implied_bound_types<'tcx>(tcx: TyCtxt<'tcx>, callee: DefId) -> Vec<(Ty<'tcx>, bool)> {
    let env = tcx.param_env(callee);
    let infcx = tcx.infer_ctxt().build(TypingMode::non_body_analysis());
    let mut out = Vec::new();
    let tys: Vec<Ty<'tcx>> = if let Some(local) = callee.as_local() {
        tcx.assumed_wf_types(local).iter().map(|(t, _)| *t).collect()
    } else {
        // (an item of another crate: the types of its signature and of the impl that it is in)
        let mut tys = Vec::new();
        if tcx.def_kind(callee).is_fn_like() {
            let sig = tcx.liberate_late_bound_regions(
                callee,
                tcx.fn_sig(callee).instantiate_identity().skip_norm_wip(),
            );
            tys.extend(sig.inputs_and_output.iter());
        }
        if let Some(parent) = tcx.opt_parent(callee)
            && matches!(tcx.def_kind(parent), rustc_hir::def::DefKind::Impl { .. })
        {
            tys.push(tcx.type_of(parent).instantiate_identity().skip_norm_wip());
        }
        tys
    };
    for ty in tys.iter() {
        let Ok(bounds) = query_bounds(&infcx, env, *ty) else { continue };
        for b in bounds {
            match b {
                OutlivesBound::RegionSubParam(r, p) => out.push((p.to_ty(tcx), r.is_static())),
                OutlivesBound::RegionSubAlias(r, a) => {
                    out.push((Ty::new_alias(tcx, IsRigid::No, a), r.is_static()))
                }
                OutlivesBound::RegionSubRegion(..) => {}
            }
        }
    }
    out
}

/// The regions of the types that it visits
struct RegionsOf<'tcx>(Vec<Region<'tcx>>);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for RegionsOf<'tcx> {
    fn visit_region(&mut self, r: Region<'tcx>) {
        self.0.push(r);
    }
}

/// The types `T` of the bounds `T: 'r` that the result type of `callee` implies for a region `'r`
/// that no argument type has (`leak<'a>(b: Box<T>) -> &'a mut T`: the caller chooses `'a`), over
/// the parameters of `callee`. A value with a named region of the caller that is not given by its
/// signature comes from such a result, so the caller needs `T: 'r` for it; the bounds that an
/// argument type implies (`&'a T` implies `T: 'a`) are those of the signature of the item that
/// produced the argument.
fn implied_output_bound_types<'tcx>(tcx: TyCtxt<'tcx>, callee: DefId) -> Vec<Ty<'tcx>> {
    let mut out = Vec::new();
    if !tcx.def_kind(callee).is_fn_like() {
        return out;
    }
    let env = tcx.param_env(callee);
    let infcx = tcx.infer_ctxt().build(TypingMode::non_body_analysis());
    let sig = tcx.liberate_late_bound_regions(
        callee,
        tcx.fn_sig(callee).instantiate_identity().skip_norm_wip(),
    );
    let mut inputs = RegionsOf(Vec::new());
    for t in sig.inputs() {
        t.visit_with(&mut inputs);
    }
    if let Some(parent) = tcx.opt_parent(callee)
        && matches!(tcx.def_kind(parent), rustc_hir::def::DefKind::Impl { .. })
    {
        tcx.type_of(parent).instantiate_identity().skip_norm_wip().visit_with(&mut inputs);
    }
    let Ok(bounds) = query_bounds(&infcx, env, sig.output()) else { return out };
    for b in bounds {
        match b {
            OutlivesBound::RegionSubParam(r, p) if !inputs.0.contains(&r) => out.push(p.to_ty(tcx)),
            OutlivesBound::RegionSubAlias(r, a) if !inputs.0.contains(&r) => {
                out.push(Ty::new_alias(tcx, IsRigid::No, a))
            }
            _ => {}
        }
    }
    out
}

/// The predicate `source: Trait` for the principal trait of the `dyn` type that a (smart or
/// plain) pointer to `source` is coerced to. `Ok(None)`: there is no principal trait (only auto
/// traits), so no impl is selected. `Err`: the walk from the pointer to the `dyn` type did not
/// find the source type (a shape of coercion that it does not know), so the impl is not known.
fn unsize_principal<'tcx>(
    tcx: TyCtxt<'tcx>,
    source: Ty<'tcx>,
    target: Ty<'tcx>,
) -> Result<Option<ty::PolyTraitClause<'tcx>>, ()> {
    let (mut source, mut target) = (source, target);
    loop {
        match (source.kind(), target.kind()) {
            (TyKind::Ref(_, s, _), TyKind::Ref(_, t, _))
            | (TyKind::RawPtr(s, _), TyKind::RawPtr(t, _)) => (source, target) = (*s, *t),
            (TyKind::Adt(d1, a1), TyKind::Adt(d2, a2)) if d1 == d2 => {
                match (a1.types().next(), a2.types().next()) {
                    (Some(s), Some(t)) => (source, target) = (s, t),
                    _ => return Err(()),
                }
            }
            (_, TyKind::Dynamic(preds, _)) => {
                let Some(principal) = preds.principal() else { return Ok(None) };
                let trait_ref = principal.with_self_ty(tcx, source);
                let clause: ty::Clause<'tcx> = ty::Upcast::upcast(trait_ref, tcx);
                return Ok(clause.as_trait_clause());
            }
            _ => return Err(()),
        }
    }
}

impl<'a, 'tcx> rustc_middle::mir::visit::Visitor<'tcx> for OutlivesNeeds<'a, 'tcx> {
    fn visit_rvalue(
        &mut self,
        rvalue: &rustc_middle::mir::Rvalue<'tcx>,
        location: rustc_middle::mir::Location,
    ) {
        use rustc_middle::mir::{CastKind, Rvalue};
        use rustc_middle::ty::adjustment::PointerCoercion;
        if let Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), op, target) =
            rvalue
        {
            let mut has_dyn = HasDyn(false);
            target.visit_with(&mut has_dyn);
            if has_dyn.0 {
                let source = op.ty(&self.body.local_decls, self.tcx);
                let span = self.body.source_info(location).span;
                self.needs.push((
                    span,
                    source,
                    "the source of an unsizing coercion to a `dyn` type",
                    false,
                ));
                self.unsizings.push((span, source));
                match unsize_principal(self.tcx, source, *target) {
                    Ok(Some(pred)) => self.trait_preds.push((
                        span,
                        pred,
                        "an impl for the trait of a `dyn` type, selected for the type that is \
                         coerced to it",
                    )),
                    Ok(None) => {}
                    Err(()) => self.incomplete = true,
                }
            }
        }
        self.super_rvalue(rvalue, location);
    }

    fn visit_terminator(
        &mut self,
        terminator: &rustc_middle::mir::Terminator<'tcx>,
        location: rustc_middle::mir::Location,
    ) {
        use rustc_middle::mir::{Operand, TerminatorKind};
        if let TerminatorKind::Call { func: Operand::Constant(c), .. }
        | TerminatorKind::TailCall { func: Operand::Constant(c), .. } = &terminator.kind
            && let TyKind::FnDef(callee, args) = c.const_.ty().kind()
        {
            let tcx = self.tcx;
            let implied = self
                .implied_cache
                .entry(*callee)
                .or_insert_with(|| implied_bound_types(tcx, *callee))
                .clone();
            for (t, is_static) in implied {
                let t = ty::EarlyBinder::bind(tcx, t).instantiate(tcx, args.skip_binder());
                let t = t.skip_norm_wip();
                self.implied.push((
                    c.span,
                    t,
                    "a bound that the signature of a callee implies for this type",
                ));
                if is_static {
                    // (`&'static T` in the signature: the call needs `T: 'static`, whatever the
                    // caller does)
                    self.needs.push((
                        c.span,
                        t,
                        "a bound `T: 'static` that the signature of a callee implies for this type",
                        true,
                    ));
                }
            }
            let produced = self
                .implied_output_cache
                .entry(*callee)
                .or_insert_with(|| implied_output_bound_types(tcx, *callee))
                .clone();
            for t in produced {
                let t = ty::EarlyBinder::bind(tcx, t).instantiate(tcx, args.skip_binder());
                self.needs.push((
                    c.span,
                    t.skip_norm_wip(),
                    "a bound that the result type of a callee implies for a region that no argument has",
                    false,
                ));
            }
            let mut ids = vec![*callee];
            if self.tcx.generics_of(*callee).parent.is_some() {
                ids.extend(self.tcx.opt_parent(*callee));
            }
            for id in ids {
                for (clause, _) in
                    self.tcx.clauses_of(id).instantiate_own(self.tcx, args.skip_binder())
                {
                    let clause = clause.skip_norm_wip();
                    if let Some(ty::OutlivesClause(t, r)) =
                        clause.as_type_outlives_clause().and_then(|c| c.no_bound_vars())
                    {
                        self.needs.push((
                            c.span,
                            t,
                            "a callee with a bound `T: 'r` on this type",
                            r.is_static(),
                        ));
                    }
                    if let Some(pred) = clause.as_trait_clause() {
                        self.trait_preds.push((
                            c.span,
                            pred,
                            "an impl that is selected for a where-clause of a callee",
                        ));
                    }
                }
            }
        }
        self.super_terminator(terminator, location);
    }
}

/// The types `T` of the bounds `T: 'r` that the where-clauses of the impls need that rustc
/// selects for the trait predicate `pred` (and, in turn, for the trait predicates among their
/// where-clauses), in the item `def`. A call of a trait method, or a coercion to a `dyn` type,
/// needs the impl's bounds as well as the callee's: `impl<T: 'static> Leak for T` needs
/// `T: 'static` for every `T` that calls `leak`.
fn outlives_needs_of_impls<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    pred: ty::PolyTraitClause<'tcx>,
) -> (Vec<(Ty<'tcx>, bool)>, bool) {
    use rustc_trait_selection::traits::{Obligation, SelectionContext, SelectionError};
    // The impls of at most this many trait predicates are looked at; beyond that the caller fails
    // closed. A call needs its where-clauses and those of the impls that they select; an auto
    // trait (`F: Send` for a closure) needs one predicate for each type that the value holds,
    // which for the closures of the examples is more than a hundred.
    const MAX_SELECTIONS: usize = 1024;
    let typing_env = ty::TypingEnv::non_body_analysis(tcx, def);
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
    let mut selcx = SelectionContext::new(&infcx);
    // (the regions of a body are erased: use `'static`, which selection does not look at)
    let to_static =
        |p: ty::PolyTraitClause<'tcx>| ty::fold_regions(tcx, p, |_, _| tcx.lifetimes.re_static);
    let mut work = vec![to_static(pred)];
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    // (whether the selection stopped before it had looked at every impl: the caller must then
    // fail closed)
    let mut exhausted = false;
    while let Some(p) = work.pop() {
        if seen.contains(&p) {
            continue;
        }
        if seen.len() >= MAX_SELECTIONS {
            exhausted = true;
            continue;
        }
        seen.insert(p);
        let obligation: Obligation<'tcx, ty::PolyTraitClause<'tcx>> =
            Obligation::new(tcx, ObligationCause::dummy(), param_env, p);
        let source = match selcx.poly_select(&obligation) {
            Ok(Some(source)) => source,
            // (the predicate depends on a type parameter, so no impl is selected for it here)
            Ok(None) => continue,
            Err(SelectionError::Overflow(_)) => {
                exhausted = true;
                continue;
            }
            // (`Unimplemented` and the rest: type checking proved the predicate, so no impl is
            // left to look at)
            Err(_) => continue,
        };
        for nested in source.nested_obligations() {
            let nested = nested.predicate.fold_with(
                &mut rustc_infer::infer::resolve::DeepResolverIgnoringRegions::new(&infcx),
            );
            let Some(clause) = nested.as_clause() else { continue };
            let kind = clause.kind();
            match kind.skip_binder() {
                ClauseKind::TypeOutlives(ty::OutlivesClause(t, r)) if !kind.has_bound_vars() => {
                    out.push((t, r.is_static()))
                }
                ClauseKind::Trait(tp) => work.push(to_static(kind.rebind(tp))),
                _ => {}
            }
        }
    }
    (out, exhausted)
}

/// The impls that rustc selects for the trait predicate `pred` and for the predicates of its
/// supertraits (the impls that a value of the `dyn` type of that trait dispatches to, when the
/// value is the source of an unsizing coercion), with the generic arguments of the impl for the
/// type that is coerced. Not the impls of the where-clauses of those impls: a method of the
/// trait runs the body of the selected impl only. The second component is `true` when a
/// selection could not be made exactly (an error, an ambiguity, or an impl whose arguments still
/// hold an inference variable): the caller then counts the coerced type itself as used by an
/// unknown impl (fail closed).
fn selected_impls<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    pred: ty::PolyTraitClause<'tcx>,
) -> (Vec<(DefId, ty::GenericArgsRef<'tcx>)>, bool) {
    use rustc_middle::traits::ImplSource;
    use rustc_trait_selection::traits::{Obligation, SelectionContext};
    let typing_env = ty::TypingEnv::non_body_analysis(tcx, def);
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
    let mut selcx = SelectionContext::new(&infcx);
    // (the regions of a body are erased: give each a region variable, which selection does not
    // look at, and which keeps a region of the coerced type that is not `'static` apart from
    // `'static` in the arguments of the impl)
    let fresh = |p: ty::PolyTraitClause<'tcx>| {
        ty::fold_regions(tcx, p, |r, _| match r.kind() {
            RegionKind::ReStatic => r,
            _ => infcx.next_region_var(rustc_infer::infer::RegionVariableOrigin::Misc(
                rustc_span::DUMMY_SP,
            )),
        })
    };
    let mut preds = vec![fresh(pred)];
    for tr in rustc_infer::traits::util::supertraits(tcx, pred.map_bound(|p| p.trait_ref)) {
        let clause: ty::Clause<'tcx> = ty::Upcast::upcast(tr, tcx);
        if let Some(c) = clause.as_trait_clause() {
            preds.push(fresh(c));
        }
    }
    let mut out = Vec::new();
    let mut unknown = false;
    for p in preds {
        let obligation: Obligation<'tcx, ty::PolyTraitClause<'tcx>> =
            Obligation::new(tcx, ObligationCause::dummy(), param_env, p);
        match selcx.poly_select(&obligation) {
            Ok(Some(ImplSource::UserDefined(d))) => {
                let args = d.args.fold_with(
                    &mut rustc_infer::infer::resolve::DeepResolverIgnoringRegions::new(&infcx),
                );
                if args.has_non_region_infer() {
                    unknown = true;
                } else if !out.contains(&(d.impl_def_id, args)) {
                    out.push((d.impl_def_id, args));
                }
            }
            // a where-clause of the item (the impl is chosen by its callers, which pass the
            // type to this item: a use that the caller-side rule checks at their call), or a
            // built-in impl (an object type coerced to a supertrait's object type: its methods
            // run the impls checked where the object was made)
            Ok(Some(ImplSource::Param(..))) | Ok(Some(ImplSource::Builtin(..))) => {}
            Ok(None) | Err(_) => unknown = true,
        }
    }
    (out, unknown)
}

/// The rule against rust-lang/rust#84366 in the body `body` of the item `root`: the
/// body must not need that a projection of a type parameter outlives a region
/// unless a where-clause of the item says so. rustc proves `<F as Tr>::A: 'r` from `F: 'r`
/// (the components of a projection are its arguments), which is false for a closure, function
/// item or coroutine type `F` whose signature mentions a shorter region (its components leave
/// the regions of its signature out), so a generic body that relies on it is unsound for such
/// an `F`: the body is checked once for all `F`. A caller (of this crate or of another crate
/// that Verus verifies) then needs no rule of its own for these bodies. The regions of the MIR
/// that this rule sees are erased, so every region counts as a region that the type might not
/// outlive (also `'static`): where `F::A: 'static` is needed, the item must say so.
fn unstated_outlives_of_alias<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: rustc_span::def_id::LocalDefId,
    body: &rustc_middle::mir::Body<'tcx>,
) -> Option<(rustc_span::Span, String)> {
    use rustc_middle::mir::visit::Visitor;
    let mut v = OutlivesNeeds {
        tcx,
        body,
        needs: Vec::new(),
        unsizings: Vec::new(),
        trait_preds: Vec::new(),
        implied: Vec::new(),
        implied_cache: Default::default(),
        implied_output_cache: Default::default(),
        incomplete: false,
    };
    v.visit_body(body);
    if v.incomplete {
        INCOMPLETE_ROOTS.lock().unwrap().push(root);
    }
    for annotation in body.user_type_annotations.iter() {
        let mut w = WrittenReferences { found: Vec::new() };
        match &annotation.user_ty.value.kind {
            ty::UserTypeKind::Ty(t) => t.visit_with(&mut w),
            ty::UserTypeKind::TypeOf(_, args) => args.args.visit_with(&mut w),
        }
        for (t, is_static) in w.found {
            v.needs.push((
                annotation.span,
                t,
                "a reference type with a named lifetime that the code writes",
                is_static,
            ));
        }
    }
    for (span, pred, why) in std::mem::take(&mut v.trait_preds) {
        let (needs, exhausted) = outlives_needs_of_impls(tcx, root.to_def_id(), pred);
        if exhausted {
            return Some((
                span,
                format!(
                    "Verus cannot look at all the impls that rustc selects for `{pred}` ({why}) \
                     to check them against rust-lang/rust#84366: the selection is too deep. \
                     Use fewer nested trait bounds here"
                ),
            ));
        }
        for (ty, is_static) in needs {
            v.needs.push((span, ty, why, is_static));
        }
    }
    for (span, ty, why, is_static) in v.needs.iter().copied() {
        if let Some(msg) = unstated_alias_message(tcx, root, ty, why, is_static) {
            return Some((span, msg));
        }
    }
    // The rule for types that hide the projection in a field (`hidden_region_in_projecting_adt`)
    // at every place where rustc proves that a type outlives a region: the same sites as above
    // and the bounds that the signature of a callee implies.
    // (the coercion to a `dyn` type counts a field that only `Ghost` holds as well)
    for (span, ty) in v.unsizings.iter().copied() {
        if let Some(msg) = hidden_region_in_projecting_adt_message(
            tcx,
            root,
            ty,
            "the source of an unsizing coercion to a `dyn` type",
            false,
        ) {
            return Some((span, msg));
        }
    }
    for (span, ty, why, _) in v.needs.iter().copied() {
        if let Some(msg) = hidden_region_in_projecting_adt_message(tcx, root, ty, why, true) {
            return Some((span, msg));
        }
    }
    for (span, ty, why) in v.implied {
        if let Some(msg) = hidden_region_in_projecting_adt_message(tcx, root, ty, why, true) {
            return Some((span, msg));
        }
    }
    None
}

/// The message for `unstated_hidden_alias`, if `ty` (needed to outlive a region because of `why`)
/// hides an alias that the where-clauses of the item `root` leave out
fn unstated_alias_message<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: rustc_span::def_id::LocalDefId,
    ty: Ty<'tcx>,
    why: &str,
    needs_static: bool,
) -> Option<String> {
    let (alias, too_deep) = unstated_hidden_alias(tcx, root.to_def_id(), ty, needs_static)?;
    if too_deep {
        return Some(format!(
            "this code (as rustc checks it, after the erasure of spec code) needs that a type \
             outlives a region (through {why}: `{ty}`), and `{alias}` inside it is too deeply \
             nested for the check of the projections that its fields hide (rust-lang/rust#84366) \
             to finish. Use a type with fewer levels of fields"
        ));
    }
    Some(format!(
        "this code (as rustc checks it, after the erasure of spec code) needs that `{alias}` \
         outlives a region (through {why}: `{ty}`), and the where-clauses of the item do not say \
         so. rustc proves such a bound from the components of the arguments of the projection \
         (`F: 'a` for `<F as Trait>::Assoc: 'a`), which is wrong for a closure, function item or \
         coroutine `F` whose signature mentions a shorter region (rust-lang/rust#84366). \
         Add a where-clause `{alias}: 'r` for the region `'r` (the callers must then \
         prove it; it must be `'static` if a bound on the callee or the impl says `'static`)"
    ))
}

/// The message for `hidden_region_in_projecting_adt`, if the type `ty` of a value that the code
/// uses where rustc needs it to outlive a region (`what`) holds a closure with a hidden region
fn hidden_region_in_projecting_adt_message<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: rustc_span::def_id::LocalDefId,
    ty: Ty<'tcx>,
    what: &str,
    skip_ghost: bool,
) -> Option<String> {
    let (closure, why) = hidden_region_in_projecting_adt(tcx, root, ty, skip_ghost)?;
    Some(format!(
        "this code (as rustc checks it, after the erasure of spec code) needs that a type outlives \
         a region (through {what}), and the type, `{ty}`, has a field with a projection of an argument (or is too deeply nested to check for one) that holds a closure, \
         function item or coroutine: {why}: `{closure}`. rustc does not include the regions of the signature of such a type in its outlives components, so it accepts that \
         the value outlives a region that the projection's type does not (rust-lang/rust#84366)"
    ))
}

/// The types `T` behind the references `&'r T` with a region `'r` that the user wrote (`'static`
/// or a lifetime parameter, not `'_` or an elided one) in the type annotations that the MIR of a
/// body keeps (`let n: Option<&'static T> = None;`, the type arguments of a path): rustc proves
/// `T: 'r` for each from the well-formedness of the written type, and the types of the MIR have
/// no regions to show it. (The annotations of erased spec code are not in the MIR.)
struct WrittenReferences<'tcx> {
    /// (`T`, whether `'r` is `'static`)
    found: Vec<(Ty<'tcx>, bool)>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for WrittenReferences<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if let TyKind::Ref(r, inner, _) = t.kind()
            && matches!(
                r.kind(),
                RegionKind::ReStatic | RegionKind::ReEarlyParam(_) | RegionKind::ReLateParam(_)
            )
        {
            self.found.push((*inner, r.is_static()));
        }
        t.super_visit_with(self);
    }
}

/// The rule for generic bodies (`unstated_outlives_of_alias`) for the hidden type of an
/// `impl Trait` that the body `root` defines (the type of the value that it returns): rustc checks
/// that the hidden type outlives the region bounds of the opaque type (`impl Show + 'a`), and
/// proves it from the components of the hidden type like any other bound. (The rule for bodies
/// without type parameters is not needed: rustc's own check of the regions of the hidden type
/// of a value that holds a reference to a local rejects the return.)
fn hidden_types_of_impl_trait<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: rustc_span::def_id::LocalDefId,
) -> Option<(rustc_span::Span, String)> {
    for hidden in tcx.typeck(root).hidden_types.values() {
        let ty = hidden.ty.instantiate_identity().skip_norm_wip();
        let why = "the hidden type of an `impl Trait` that the code returns";
        if let Some(msg) = unstated_alias_message(tcx, root, ty, why, false) {
            return Some((hidden.span, msg));
        }
        if let Some(msg) = hidden_region_in_projecting_adt_message(tcx, root, ty, why, true) {
            return Some((hidden.span, msg));
        }
    }
    None
}

/// Finds a region in a value that is not bound inside the value (a free region, an erased region
/// in a body) and is not `'static`
struct FreeRegion {
    depth: u32,
    found: bool,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for FreeRegion {
    fn visit_binder<T: TypeVisitable<TyCtxt<'tcx>>>(&mut self, t: &ty::Binder<'tcx, T>) {
        self.depth += 1;
        t.super_visit_with(self);
        self.depth -= 1;
    }

    fn visit_region(&mut self, r: Region<'tcx>) {
        match r.kind() {
            RegionKind::ReStatic => {}
            RegionKind::ReBound(ty::BoundVarIndexKind::Bound(db), _)
                if db.as_u32() < self.depth => {}
            _ => self.found = true,
        }
    }
}

fn has_free_region<'tcx, T: TypeVisitable<TyCtxt<'tcx>>>(value: &T) -> bool {
    let mut v = FreeRegion { depth: 0, found: false };
    value.visit_with(&mut v);
    v.found
}

/// Describes why the outlives components of the closure, function item or coroutine type `ty`
/// leave out a region of its signature, if they do (rust-lang/rust#84366): the
/// components of a closure type are the types of its captures, those of a function item type its
/// type and constant arguments (not its lifetime arguments, rust-lang/rust#70917), and those of a
/// coroutine type its captures. So `F: 'a` holds for a closure, function item or coroutine `F`
/// whose signature mentions a shorter region, and rustc then proves `<F as Tr>::Assoc: 'a` from
/// `F: 'a` by the components of the projection. A region of the signature that is neither
/// `'static` nor bound by the signature is such a region: the regions in the types that a body
/// uses are erased, so no region of the signature is known to be a region of the captures (and
/// the regions of a closure's signature are distinct from those of its captures anyway).
pub(crate) fn hidden_region_reason<'tcx>(ty: Ty<'tcx>) -> Option<&'static str> {
    match ty.kind() {
        TyKind::Closure(_, args) => has_free_region(&args.as_closure().sig()).then_some(
            "the closure type has a region in its signature that is not `'static` and not \
             bound by the signature",
        ),
        TyKind::FnDef(_, args) => args
            .skip_binder()
            .iter()
            .filter_map(|a| a.as_region())
            .any(|r| !matches!(r.kind(), RegionKind::ReStatic))
            .then_some(
                "the function item type has a lifetime argument that is not `'static` (a \
                 lifetime parameter that is early-bound: it occurs in a where-clause or in the \
                 generics of the impl)",
            ),
        TyKind::Coroutine(_, args) => {
            let c = args.as_coroutine();
            (has_free_region(&c.return_ty())
                || has_free_region(&c.yield_ty())
                || has_free_region(&c.resume_ty()))
            .then_some(
                "the coroutine (async block or the future of an `async fn`) type has a region in \
                 its result type that is not `'static`",
            )
        }
        TyKind::CoroutineClosure(_, args) => {
            has_free_region(&args.as_coroutine_closure().coroutine_closure_sig()).then_some(
                "the async closure type has a region in its signature that is not `'static` and \
                 not bound by the signature",
            )
        }
        _ => None,
    }
}
/// Finds a closure, function item or coroutine type whose signature has a region that its
/// outlives components leave out (`hidden_region_reason`), inside a type that has a field with a
/// projection of its arguments (`hiding`: on the path from the root type to the type, there is
/// such an ADT, like `Two<I>` with a field `Option<I::Item>`, or `Peekable<I>`). The projection
/// in the field is `<I as Iterator>::Item` for the closure's `I`, a type that holds the
/// signature's region and that the type's outlives components do not mention, so rustc accepts
/// `Two<Map<Iter<'static, u32>, C>>: 'static` from the components of `C` alone. A closure that is
/// not inside such an ADT is not entered by this walk (a closure itself, `Option<C>`,
/// `Map<Iter, C>`). rustc does not require the trait arguments of the `dyn` type to outlive the
/// bound of the object, so the region of the signature is not checked by rustc there either: the
/// impls that a method call through the object runs are checked at the coercion as callees
/// (`selected_impls` in `check_borrowck_mir_types`).
struct HiddenInProjectingAdt<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    /// a field that only `Ghost` or `PhantomData` hold does not count as a field
    /// with a projection (the rule for the coercion to a `dyn` type counts it)
    skip_ghost: bool,
    hiding: bool,
    seen: std::collections::HashSet<(Ty<'tcx>, bool)>,
    found: Option<(Ty<'tcx>, &'static str)>,
}

/// The projections of the parameters of the ADT `def` that its fields hold (`HiddenAliases` on the
/// identity instance of the ADT), and whether the walk ran out of depth (then a field may hold
/// any projection)
fn adt_projection_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: ty::AdtDef<'tcx>,
    skip_ghost: bool,
) -> (Vec<Ty<'tcx>>, bool) {
    let mut v = HiddenAliases {
        tcx,
        typing_env: ty::TypingEnv::non_body_analysis(tcx, def.did()),
        out: Vec::new(),
        seen: Default::default(),
        depth: 0,
        skip_ghost,
        too_deep: None,
    };
    ty::Ty::new_adt(tcx, def, ty::GenericArgs::identity_for_item(tcx, def.did()))
        .visit_with(&mut v);
    (v.out, v.too_deep.is_some())
}

/// Whether a value of the type `ty` (normalized in `typing_env`) may hold a region that the
/// outlives components of a type that names the projection do not mention: it has a region (every
/// region counts, `'static` too: the normalization erases them), or a closure, function item or
/// coroutine type (which can hold a region in its signature), or it is not fully normalized (a type
/// parameter, a projection, an inference or placeholder variable, an error), or it cannot be
/// normalized
fn may_hold_region<'tcx>(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
    struct V {
        found: bool,
    }
    impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for V {
        fn visit_ty(&mut self, t: Ty<'tcx>) {
            if matches!(
                t.kind(),
                TyKind::Closure(..)
                    | TyKind::FnDef(..)
                    | TyKind::Coroutine(..)
                    | TyKind::CoroutineClosure(..)
                    | TyKind::CoroutineWitness(..)
                    | TyKind::Param(..)
                    | TyKind::Alias(..)
                    | TyKind::Placeholder(..)
                    | TyKind::Infer(..)
                    | TyKind::Bound(..)
                    | TyKind::Dynamic(..)
                    | TyKind::Error(..)
            ) {
                self.found = true;
            } else {
                t.super_visit_with(self);
            }
        }
        fn visit_region(&mut self, r: Region<'tcx>) {
            if !matches!(r.kind(), RegionKind::ReStatic) {
                self.found = true;
            }
        }
    }
    let Ok(ty) = tcx.try_normalize_erasing_regions(typing_env, Unnormalized::new_wip(ty)) else {
        return true;
    };
    let mut v = V { found: false };
    ty.visit_with(&mut v);
    v.found
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for HiddenInProjectingAdt<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if self.found.is_some() {
            return;
        }
        // inside the arguments of a projection, a closure that only an inner projection
        // names is in the arguments of that projection (normalizing it drops them)
        if self.hiding
            && let TyKind::Alias(_, a) = t.kind()
        {
            a.args.visit_with(self);
            if self.found.is_some() {
                return;
            }
        }
        let t = self
            .tcx
            .try_normalize_erasing_regions(self.typing_env, Unnormalized::new_wip(t))
            .unwrap_or(t);
        if !self.seen.insert((t, self.hiding)) {
            return;
        }
        match t.kind() {
            TyKind::Closure(_, args) => {
                if self.hiding
                    && let Some(why) = hidden_region_reason(t)
                {
                    self.found = Some((t, why));
                    return;
                }
                args.as_closure().upvar_tys().visit_with(self);
            }
            TyKind::Coroutine(_, args) => {
                if self.hiding
                    && let Some(why) = hidden_region_reason(t)
                {
                    self.found = Some((t, why));
                    return;
                }
                args.as_coroutine().upvar_tys().visit_with(self);
            }
            TyKind::FnDef(_, args) => {
                if self.hiding
                    && let Some(why) = hidden_region_reason(t)
                {
                    self.found = Some((t, why));
                    return;
                }
                args.visit_with(self);
            }
            TyKind::Adt(def, args) => {
                if !self.hiding {
                    // a closure counts when it is in the arguments of a projection that a field
                    // holds and the projection's type may hold a region (`may_hold_region`);
                    // when the walk of the fields ran out of depth, any closure in the
                    // arguments counts
                    let (projections, too_deep) =
                        adt_projection_fields(self.tcx, *def, self.skip_ghost);
                    if too_deep {
                        self.hiding = true;
                        args.visit_with(self);
                        self.hiding = false;
                    }
                    for alias in projections {
                        if self.found.is_some() {
                            return;
                        }
                        let alias = ty::EarlyBinder::bind(self.tcx, alias)
                            .instantiate(self.tcx, *args)
                            .skip_norm_wip();
                        if may_hold_region(self.tcx, self.typing_env, alias) {
                            self.hiding = true;
                            alias.visit_with(self);
                            self.hiding = false;
                        }
                    }
                }
                args.visit_with(self);
            }
            _ => t.super_visit_with(self),
        }
    }
}

/// The rule against rust-lang/rust#84366 for a body whose types are concrete: a type
/// `ty` that rustc must prove to outlive a region (the source of an unsizing coercion to a `dyn`
/// type, the type of a callee clause `T: 'r`, of a bound that the signature of a callee implies
/// or of an impl clause that rustc selects, the hidden type of a returned `impl Trait`) must not hold a closure, function
/// item or coroutine with a hidden region (`hidden_region_reason`) inside an ADT with a field
/// that has a projection of the ADT's parameters (`HiddenInProjectingAdt`). The generic bodies
/// are checked by `unstated_outlives_of_alias` (nothing in a body without type parameters
/// names a projection that this rule could see: `Two<Map<Iter<'static, u32>, C>>: 'static`
/// follows from the components of `C` and rustc forgets the field's reference when it coerces
/// the value to `dyn Show + 'static`).
fn hidden_region_in_projecting_adt<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: rustc_span::def_id::LocalDefId,
    ty: Ty<'tcx>,
    skip_ghost: bool,
) -> Option<(Ty<'tcx>, &'static str)> {
    let mut v = HiddenInProjectingAdt {
        tcx,
        typing_env: ty::TypingEnv::post_analysis(tcx, root.to_def_id()),
        skip_ghost,
        hiding: false,
        seen: Default::default(),
        found: None,
    };
    ty.visit_with(&mut v);
    v.found
}

/// Finds the type of a function item that has a lifetime argument that is not `'static`
/// (`hidden_region_reason` for function item types)
struct EarlyBoundFnItem<'tcx> {
    tcx: TyCtxt<'tcx>,
    found: Option<(Ty<'tcx>, &'static str)>,
    /// the message for an `async fn` whose output hides a parameter
    async_found: Option<String>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for EarlyBoundFnItem<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if self.found.is_some() || self.async_found.is_some() {
            return;
        }
        if let TyKind::FnDef(def, _) = t.kind() {
            if let Some(why) = hidden_region_reason(t) {
                self.found = Some((t, why));
                return;
            }
            if let Some(msg) = async_fn_output_hides_parameter(self.tcx, *def) {
                self.async_found = Some(msg);
                return;
            }
        }
        t.super_visit_with(self);
    }
}

/// The rule against rust-lang/rust#84366 for function items: a function item type
/// that a body uses as a generic argument of a callee, and that has a lifetime argument that is
/// not `'static`. The outlives components of a function item type leave its lifetime arguments out
/// (rust-lang/rust#70917), so `F: 'static` holds for `fn mk<'s>(..) -> &'s u32 where 's: 's`
/// instantiated with a shorter region, and the rules for generic bodies and for coercions rely
/// on the components of the type. The lifetimes of such an item are the ones that the
/// where-clause or the generics of its impl mention: other lifetimes are late-bound and not
/// arguments. A call of the function item itself is not a use of its type, and neither is a
/// local that holds it (a value that nothing passes to a callee or coerces: erased spec code
/// holds the function items of the spec functions that it calls in tuples, and the call that
/// produces them, `erased_ghost_value`, is not a use). A value is used when
/// a callee receives it (the type is then an argument of the callee, also inside a type such as
/// `Option<F>` or `Holder<F>`), and when it is coerced to a `dyn` type (the rule for
/// coercions looks at the types that it holds). (The same walk looks for the type of an
/// `async fn` that is passed to a callee, `async_fn_output_hides_parameter`.)
fn early_bound_fn_item_in<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<String> {
    let mut v = EarlyBoundFnItem { tcx, found: None, async_found: None };
    ty.visit_with(&mut v);
    if v.async_found.is_some() {
        return v.async_found;
    }
    let (t, why) = v.found?;
    Some(format!(
        "this code (as rustc checks it, after the erasure of spec code) uses {why}: `{t}`. rustc \
         does not include the lifetime arguments of a function item type in its outlives \
         components, so `F: 'a` holds for such a type `F` whatever its lifetime arguments are \
         (rust-lang/rust#84366, #70917). Verus rejects such a type as the type of a \
         value or as a generic argument of a callee (call the function directly, wrap it in a \
         closure, or make the lifetime late-bound by removing it from the where-clauses)"
    ))
}

/// The rule against rust-lang/rust#84366 for the future of an `async fn`: the
/// outlives components of the future (a coroutine type) are the types of its captures, the
/// arguments of the function, and the type of its output is not among them. rustc captures every
/// generic parameter of the function in the future's opaque type, so a parameter that only the
/// output mentions is still an argument of the opaque type, but Verus does not rely on that:
/// the output of an `async fn` that mentions a lifetime or type parameter that no argument type
/// mentions is rejected, as is any use of the function. (An `async fn` of a trait is not
/// checked: its future is the projection of the trait's opaque type.)
fn async_fn_output_hides_parameter(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    use rustc_hir::def::DefKind;
    if !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
        || !tcx.asyncness(def).is_async()
    {
        return None;
    }
    let output = tcx.fn_sig(def).skip_binder().skip_binder().output();
    let TyKind::Alias(_, alias) = output.kind() else { return None };
    let ty::AliasTyKind::Opaque { def_id: opaque } = alias.kind else { return None };
    let hidden = tcx.type_of(opaque).instantiate_identity().skip_norm_wip();
    let TyKind::Coroutine(_, args) = hidden.kind() else { return None };
    // The parameters by kind and index for types and by name for lifetimes (the opaque type
    // duplicates the lifetime parameters of the function, with indices of its own).
    struct Params<'tcx>(std::collections::HashSet<(bool, String)>, TyCtxt<'tcx>);
    impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Params<'tcx> {
        fn visit_ty(&mut self, t: Ty<'tcx>) {
            if let TyKind::Param(p) = t.kind() {
                self.0.insert((false, p.index.to_string()));
            }
            t.super_visit_with(self);
        }
        fn visit_region(&mut self, r: Region<'tcx>) {
            // (a lifetime that the output elides is tied to an argument by the elision rules)
            match r.kind() {
                RegionKind::ReEarlyParam(p) if p.name.as_str() != "'_" => {
                    self.0.insert((true, p.name.to_string()));
                }
                RegionKind::ReBound(_, b) => {
                    if let ty::BoundRegionKind::Named(def) = b.kind {
                        self.0.insert((true, self.1.item_name(def).to_string()));
                    }
                }
                _ => {}
            }
        }
    }
    let (mut in_output, mut in_arguments) =
        (Params(Default::default(), tcx), Params(Default::default(), tcx));
    args.as_coroutine().return_ty().visit_with(&mut in_output);
    for t in tcx.fn_sig(def).skip_binder().skip_binder().inputs() {
        t.visit_with(&mut in_arguments);
    }
    in_output.0.iter().any(|p| !in_arguments.0.contains(p)).then(|| {
        format!(
            "this code (as rustc checks it, after the erasure of spec code) uses the `async fn` \
             `{}`, whose output mentions a lifetime or type parameter that no argument mentions. \
             rustc does not include the output type of the future of an `async fn` in its \
             outlives components (rust-lang/rust#84366), so Verus rejects the function \
             (make the parameter occur in the type of an argument)",
            tcx.def_path_str(def)
        )
    })
}

/// The type parameters of the function or type `def` (by index, counting the parameters of its
/// parent) for which an argument can be used through a projection whose outlives bound rustc
/// proves from the components of its arguments (`<F as Tr>::A: 'a` from `F: 'a`). For an item
/// of the crate (whose body Verus does not look into here), these are the parameters that a
/// where-clause mentions other than by a bound `Sized` (or `MetaSized`, `PointeeSized`) or an
/// outlives bound: `T` in `T: Tr`, `U: Tr<T>`, `<T as Tr>::A == X` and `T: Fn(X) -> R`. Only through a clause can the code of an item use an
/// operation or a projection of a parameter, and any clause lets it pass a type that contains the
/// parameter on to an item that does (`Box<F>` for `F: Fn(X) -> R`, to an item that uses
/// `<Box<F> as Call<X>>::Out`, which is `R`). For an item of another crate (an external function
/// or type is trusted, and rustc checks its body as usual; its body is trusted not to derive the
/// outlives bound of a projection from the components of its arguments), the parameters that
/// occur in a projection type that is not normalized by a where-clause (`<F as Call<X>>::Out`, as
/// opposed to `U` with `<F as Fn(X)>::Output == U`) in its signature, its fields or its
/// where-clauses.
fn hazardous_params<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> std::collections::HashSet<u32> {
    struct Params {
        out: std::collections::HashSet<u32>,
        /// (for an item of another crate) only the parameters inside a projection type that is
        /// not in `normalized`
        in_projection: Option<()>,
        normalized: Vec<String>,
        inside: bool,
    }
    impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Params {
        fn visit_ty(&mut self, t: Ty<'tcx>) {
            match t.kind() {
                TyKind::Param(p) if self.in_projection.is_none() || self.inside => {
                    self.out.insert(p.index);
                }
                TyKind::Alias(_, alias)
                    if self.in_projection.is_some()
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
    let verified = !def.is_local() && is_verified_crate(tcx, def);
    let mut params = Params {
        out: std::collections::HashSet::new(),
        in_projection: (!def.is_local() && !verified).then_some(()),
        normalized: Vec::new(),
        inside: false,
    };
    let env = tcx.param_env(def);
    if params.in_projection.is_some() {
        for clause in env.caller_bounds() {
            if let ClauseKind::Projection(p) = clause.kind().skip_binder()
                && matches!(p.projection_term.kind, ty::AliasTermKind::ProjectionTy { .. })
            {
                params.normalized.push(format!("{:?}", p.projection_term.expect_ty()));
            }
        }
        match tcx.def_kind(def) {
            rustc_hir::def::DefKind::Fn
            | rustc_hir::def::DefKind::AssocFn
            | rustc_hir::def::DefKind::Ctor(..) => {
                tcx.fn_sig(def).instantiate_identity().skip_norm_wip().visit_with(&mut params);
            }
            rustc_hir::def::DefKind::Struct
            | rustc_hir::def::DefKind::Enum
            | rustc_hir::def::DefKind::Union => {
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
    if verified {
        // (a parameter with an implied outlives bound, for a callee that Verus verified)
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

/// How a type is used in the code (for `hidden_region_type_in`)
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum UseKind {
    /// a generic argument of a callee of the crate
    LocalCallee,
    /// a generic argument of a callee of another crate (trusted: rustc checks its body as usual)
    ExternalCallee,
}

struct HiddenRegionTypes<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// the type is in an argument of an item (a callee or a type) of another crate, outside any
    /// type of the crate: a type of another crate is entered at the parameters that it can use
    /// through a projection only (see `hidden_region_type_in`)
    trusted: bool,
    found: Option<(Ty<'tcx>, &'static str)>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for HiddenRegionTypes<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if self.found.is_some() {
            return;
        }
        if let Some(why) = hidden_region_reason(t) {
            self.found = Some((t, why));
            return;
        }
        if let TyKind::Adt(def, args) = t.kind() {
            if self.trusted && !def.did().is_local() {
                // A type of another crate in an argument of an item of another crate: only the
                // arguments for parameters that the type can use through a projection are entered
                // (and walked in full)
                let bounded = hazardous_params(self.tcx, def.did());
                let saved = self.trusted;
                for (i, a) in args.iter().enumerate() {
                    if bounded.contains(&(i as u32)) {
                        self.trusted = false;
                        a.visit_with(self);
                    }
                }
                self.trusted = saved;
                return;
            }
            // a type of the crate: its impls can use any of its arguments through a projection
            let saved = self.trusted;
            self.trusted = false;
            t.super_visit_with(self);
            self.trusted = saved;
            return;
        }
        t.super_visit_with(self);
    }
}

/// The rule against rust-lang/rust#84366 for the type `ty` that is a generic argument
/// of a callee (`kind`: of a callee of the crate or of another crate). Rejects a closure,
/// function item or coroutine type that occurs in it, when its signature has a region that its
/// outlives components leave out (`hidden_region_reason`), for a parameter that the callee can use
/// through a projection (`hazardous_params`, applied by the caller). The argument is walked in
/// full (every type nested in it: ADT arguments of any ADT, `dyn` and opaque types, captures and
/// signatures of closures): a type that wraps the closure, such as `Box<C>`, is the argument of
/// the callee and the callee can use a projection of it. Only a type of another crate in the
/// argument of a callee of another crate is entered at the parameters that it can use through a
/// projection. A value that nothing passes to a callee (or coerces to a `dyn` type, which
/// `unstated_outlives_of_alias` checks) cannot use the bound, so the type of a local is not
/// looked at.
fn hidden_region_type_in<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, kind: UseKind) -> Option<String> {
    let mut v = HiddenRegionTypes { tcx, trusted: kind == UseKind::ExternalCallee, found: None };
    ty.visit_with(&mut v);
    let (t, why) = v.found?;
    Some(format!(
        "this code (as rustc checks it, after the erasure of spec code): {why}: `{t}`. rustc \
         does not include the regions of the signature of a closure, function item or coroutine \
         in its outlives components, so a bound `F: 'a` on such a type `F` holds even when the \
         signature mentions a shorter region, and rustc then proves that a projection \
         `<F as Trait>::Assoc` outlives `'a` from it (rust-lang/rust#84366). Verus \
         rejects such a type as an argument of a callee or of another type (use a closure or \
         a function whose signature has only lifetimes that it binds)"
    ))
}

/// The stable crate ids of the crates that Verus imported (it verified them)
static VERIFIED_CRATES: std::sync::RwLock<Option<std::collections::HashSet<u64>>> =
    std::sync::RwLock::new(None);

pub(crate) fn set_verified_crates(ids: std::collections::HashSet<u64>) {
    *VERIFIED_CRATES.write().unwrap() = Some(ids);
}

/// Whether `def` is in a crate that Verus imported (it verified the crate), other than vstd. The
/// callees of such a crate get the treatment of the callees of the crate that is checked: Verus
/// checked their bodies, and the rules see through them. vstd is part of what the rules trust,
/// like std: its `external_body` items are reviewed with Verus, and the helpers that its loops
/// and iterators use take the closures that the user writes (identified as the crate that
/// defines vstd's identifying diagnostic item, not by the name).
fn is_verified_crate(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let id = tcx.stable_crate_id(def.krate).as_u64();
    VERIFIED_CRATES.read().unwrap().as_ref().is_some_and(|s| s.contains(&id))
        && !matches!(crate::rust_to_vir_path::mk_crate_id(tcx, def.krate), vir::ast::CrateId::Vstd)
}

/// The verified functions whose check against rust-lang/rust#84366 could not examine the whole
/// body (a coercion to a `dyn` type whose impl was not found): their facts say `incomplete_check`
/// (`fun_facts`, also in the export), and a caller treats them as functions that Verus does not
/// check.
static INCOMPLETE_ROOTS: std::sync::Mutex<Vec<rustc_span::def_id::LocalDefId>> =
    std::sync::Mutex::new(Vec::new());

/// The functions recorded by the checks so far (see `INCOMPLETE_ROOTS`)
pub(crate) fn take_incomplete_roots() -> Vec<rustc_span::def_id::LocalDefId> {
    std::mem::take(&mut *INCOMPLETE_ROOTS.lock().unwrap())
}

/// The typeck roots whose MIR is checked by `check_borrowck_mir_types` (the verified functions,
/// as in `run_lifetime_checks_on_verus_aware_items`)
static MIR_CHECKED_ROOTS: std::sync::RwLock<
    Option<std::sync::Arc<std::collections::HashSet<rustc_span::def_id::LocalDefId>>>,
> = std::sync::RwLock::new(None);

pub(crate) fn set_mir_checked_roots(
    ids: std::sync::Arc<std::collections::HashSet<rustc_span::def_id::LocalDefId>>,
) {
    *MIR_CHECKED_ROOTS.write().unwrap() = Some(ids);
}

/// Collects the types that the MIR of a body uses: the types of its locals (every variable and
/// temporary, so every value that the code computes, whatever its expression), and of its
/// constant operands (a function item passed as a value). For the callee of a call, only its
/// generic arguments are taken (`extend_via::<{mk}>`): rustc checks the instantiated signature of
/// a function that is called directly for well-formedness, and the callee's own higher-ranked
/// signature is not used through a projection.
struct MirTypes<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a rustc_middle::mir::Body<'tcx>,
    found: Vec<(rustc_span::Span, Ty<'tcx>)>,
    /// the functions that the body calls directly
    callees: Vec<(rustc_span::Span, DefId)>,
    /// the type arguments of the functions that the body calls directly
    callee_args: Vec<(rustc_span::Span, Ty<'tcx>)>,
    /// The types for `hidden_region_type_in`: (span, type, how the body uses it)
    uses: Vec<(rustc_span::Span, Ty<'tcx>, UseKind)>,
    /// the unsizing coercions to `dyn` types: (span, the predicate `source: Trait` for the
    /// principal trait of the `dyn` type)
    dyn_sources: Vec<(rustc_span::Span, ty::PolyTraitClause<'tcx>)>,
}

/// The function item types in a type
struct FnItems<'tcx>(Vec<(DefId, ty::GenericArgsRef<'tcx>)>);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for FnItems<'tcx> {
    fn visit_ty(&mut self, t: Ty<'tcx>) {
        if let TyKind::FnDef(def, args) = t.kind() {
            self.0.push((*def, args.skip_binder()));
        }
        t.super_visit_with(self);
    }
}

/// How a body that uses an item of `def` is treated: as a callee of the crate or as one of another
/// crate
fn use_kind_of(tcx: TyCtxt<'_>, def: DefId) -> UseKind {
    if def.is_local() || is_verified_crate(tcx, def) {
        UseKind::LocalCallee
    } else {
        UseKind::ExternalCallee
    }
}

impl<'a, 'tcx> MirTypes<'a, 'tcx> {
    /// A function item type that the body forms (a constant operand that is not the callee of a
    /// direct call, the `Self` of a call of an `Fn*` method, a type inside the generic arguments
    /// of a callee or the source of a coercion) is a use of the item that it names: its generic
    /// arguments get the check of a call of the item, for the parameters that the item can use
    /// through a projection. The type of a function item holds the arguments of the item, and
    /// the item's body, run through the value, is the same body as the one that a call runs.
    fn fn_item_uses(&mut self, span: rustc_span::Span, ty: Ty<'tcx>) {
        let mut items = FnItems(Vec::new());
        ty.visit_with(&mut items);
        for (def, args) in items.0 {
            let bounded = hazardous_params(self.tcx, def);
            for (i, a) in args.iter().enumerate() {
                if let Some(t) = a.as_type()
                    && bounded.contains(&(i as u32))
                {
                    self.uses.push((span, t, use_kind_of(self.tcx, def)));
                }
            }
        }
    }
}

impl<'a, 'tcx> rustc_middle::mir::visit::Visitor<'tcx> for MirTypes<'a, 'tcx> {
    fn visit_rvalue(
        &mut self,
        rvalue: &rustc_middle::mir::Rvalue<'tcx>,
        location: rustc_middle::mir::Location,
    ) {
        use rustc_middle::mir::{CastKind, Rvalue};
        use rustc_middle::ty::adjustment::PointerCoercion;
        if let Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), op, target) =
            rvalue
        {
            let mut has_dyn = HasDyn(false);
            target.visit_with(&mut has_dyn);
            if has_dyn.0 {
                let source = op.ty(&self.body.local_decls, self.tcx);
                let span = self.body.source_info(location).span;
                self.fn_item_uses(span, source);
                if let Ok(Some(pred)) = unsize_principal(self.tcx, source, *target) {
                    self.dyn_sources.push((span, pred));
                }
            }
        }
        self.super_rvalue(rvalue, location);
    }

    fn visit_local_decl(
        &mut self,
        _local: rustc_middle::mir::Local,
        decl: &rustc_middle::mir::LocalDecl<'tcx>,
    ) {
        self.found.push((decl.source_info.span, decl.ty));
    }

    fn visit_const_operand(
        &mut self,
        c: &rustc_middle::mir::ConstOperand<'tcx>,
        _location: rustc_middle::mir::Location,
    ) {
        self.found.push((c.span, c.const_.ty()));
        self.fn_item_uses(c.span, c.const_.ty());
    }

    fn visit_terminator(
        &mut self,
        terminator: &rustc_middle::mir::Terminator<'tcx>,
        location: rustc_middle::mir::Location,
    ) {
        use rustc_middle::mir::{Operand, TerminatorKind};
        match &terminator.kind {
            TerminatorKind::Call { func: Operand::Constant(c), args, .. }
            | TerminatorKind::TailCall { func: Operand::Constant(c), args, .. }
                if matches!(c.const_.ty().kind(), TyKind::FnDef(..)) =>
            {
                if let TyKind::FnDef(callee, fn_args) = c.const_.ty().kind() {
                    self.callees.push((c.span, *callee));
                    // (the type of the erased spec expression is an argument of the call that
                    // erased code makes to produce its value: erased code holds the function
                    // items of the spec functions that it calls)
                    let erased = self.tcx.get_diagnostic_item(rustc_span::Symbol::intern(
                        "verus::verus_builtin::erased_ghost_value",
                    )) == Some(*callee);
                    // the `Fn*` methods of a closure or function item (a call of it) have
                    // its signature as their own, not a projection of its type
                    let fn_trait_method =
                        self.tcx.trait_of_assoc(*callee).is_some_and(|t| self.tcx.is_fn_trait(t));
                    let bounded = hazardous_params(self.tcx, *callee);
                    for (i, a) in fn_args.skip_binder().iter().enumerate() {
                        let Some(t) = a.as_type() else { continue };
                        self.found.push((c.span, t));
                        if !erased {
                            self.callee_args.push((c.span, t));
                            // (a function item type anywhere in an argument, also for a
                            // parameter that the callee cannot use through a projection, and as
                            // the `Self` of a call of it)
                            self.fn_item_uses(c.span, t);
                        }
                        if bounded.contains(&(i as u32)) && !(fn_trait_method && i == 0) {
                            self.uses.push((c.span, t, use_kind_of(self.tcx, *callee)));
                        }
                    }
                }
                for a in args.iter() {
                    self.visit_operand(&a.node, location);
                }
            }
            _ => self.super_terminator(terminator, location),
        }
    }
}

/// rust-lang/rust#152489, by the types that the code that rustc borrow-checks uses: the rules
/// for higher-ranked types are applied to every `dyn`, function pointer, function item and
/// closure type in the types of the locals and constant operands of the MIR of the verified body
/// `root` and its nested bodies (closures, coroutines, inline constants), after Verus's erasure of
/// spec code. This covers a type however it comes into the code, also through type inference from
/// erased code (`let ghost t = arbitrary(); assert(same(t, mk));` gives `t` the function item type
/// of `mk`, and `t` is then passed to a generic function), and not only from the expressions and
/// written types that the checks during the conversion to VIR see. Called before rustc's borrow
/// check of `root`, which steals the MIR. Errors are reported directly.
pub(crate) fn check_borrowck_mir_types<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: rustc_span::def_id::LocalDefId,
) {
    let checked = match &*MIR_CHECKED_ROOTS.read().unwrap() {
        Some(s) => s.contains(&root),
        None => false,
    };
    if !checked || tcx.is_typeck_child(root.to_def_id()) {
        return;
    }
    let nested = tcx.nested_bodies_within(root);
    let mut seen: std::collections::HashSet<Ty<'tcx>> = std::collections::HashSet::new();
    for d in std::iter::once(root).chain(nested.iter()) {
        let steal = tcx.mir_promoted(d).0;
        if steal.is_stolen() {
            tcx.dcx().span_err(
                tcx.def_span(d),
                "Verus cannot check the types that this body uses (its MIR is not available), \
                 which it does to work around rust-lang/rust#152489",
            );
            return;
        }
        let body = steal.borrow();
        let mut v = MirTypes {
            tcx,
            body: &body,
            dyn_sources: Vec::new(),
            callee_args: Vec::new(),
            callees: Vec::new(),
            found: Vec::new(),
            uses: Vec::new(),
        };
        {
            use rustc_middle::mir::visit::Visitor;
            v.visit_body(&body);
        }
        let mut seen_args: std::collections::HashSet<Ty<'tcx>> = std::collections::HashSet::new();
        for (span, ty) in v.found {
            if !seen.insert(ty) {
                continue;
            }
            if let Some(msg) = higher_ranked_types_lose_bound(
                tcx,
                root.to_def_id(),
                &ty,
                "this code (as rustc checks it, after the erasure of spec code)",
            ) {
                tcx.dcx().span_err(span, msg);
                return;
            }
        }
        for (span, ty) in v.callee_args {
            if !seen_args.insert(ty) {
                continue;
            }
            if let Some(msg) = early_bound_fn_item_in(tcx, ty) {
                tcx.dcx().span_err(span, msg);
                return;
            }
        }
        let mut seen_uses: std::collections::HashSet<(Ty<'tcx>, UseKind)> =
            std::collections::HashSet::new();
        for (span, ty, kind) in v.uses {
            if !seen_uses.insert((ty, kind)) {
                continue;
            }
            if let Some(msg) = hidden_region_type_in(tcx, ty, kind) {
                tcx.dcx().span_err(span, msg);
                return;
            }
        }
        for (span, callee) in v.callees {
            if let Some(msg) = async_fn_output_hides_parameter(tcx, callee) {
                tcx.dcx().span_err(span, msg);
                return;
            }
        }
        // An unsizing coercion of `X` to a `dyn` type is a use of `X` as the `Self` of the impls
        // that rustc selects for the trait: a method call through the object runs one of them.
        // An impl of this crate or of a crate that Verus verified is a callee of that crate: its
        // arguments (for `X`, the parameters that the impl's where-clauses use) get the check
        // of a call. The bodies of std, of vstd and of crates that Verus does not verify are
        // trusted.
        for (span, pred) in v.dyn_sources {
            let (impls, unknown) = selected_impls(tcx, root.to_def_id(), pred);
            if unknown {
                let t = pred.skip_binder().self_ty();
                if seen_uses.insert((t, UseKind::LocalCallee))
                    && let Some(msg) = hidden_region_type_in(tcx, t, UseKind::LocalCallee)
                {
                    tcx.dcx().span_err(span, msg);
                    return;
                }
            }
            for (imp, args) in impls {
                if use_kind_of(tcx, imp) != UseKind::LocalCallee {
                    continue;
                }
                let bounded = hazardous_params(tcx, imp);
                for (i, a) in args.iter().enumerate() {
                    let Some(t) = a.as_type() else { continue };
                    if bounded.contains(&(i as u32))
                        && seen_uses.insert((t, UseKind::LocalCallee))
                        && let Some(msg) = hidden_region_type_in(tcx, t, UseKind::LocalCallee)
                    {
                        tcx.dcx().span_err(span, msg);
                        return;
                    }
                }
            }
        }
        if let Some((span, msg)) = unstated_outlives_of_alias(tcx, root, &body) {
            tcx.dcx().span_err(span, msg);
            return;
        }
        if d == root
            && let Some((span, msg)) = hidden_types_of_impl_trait(tcx, root)
        {
            tcx.dcx().span_err(span, msg);
            return;
        }
    }
}

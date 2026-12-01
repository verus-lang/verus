use crate::attributes::{
    VERIFIED_IMPL_PREFIX, VERIFIED_PREFIX, is_verified_counterpart, is_verified_impl_helper,
    is_verified_trait,
};
use crate::context::Context;
use crate::proof_with_check::def_attrs;
use crate::resolve_traits::{ResolutionResult, ResolvedItem, resolve_trait_item};
use crate::util::err_span;
use rustc_data_structures::fx::FxIndexSet;
use rustc_infer::infer::{BoundRegionConversionTime, TyCtxtInferExt};
use rustc_infer::traits::TraitErrors;
use rustc_middle::ty::{
    AssocTag, GenericArgs, GenericArgsRef, ParamEnv, TraitRef, Ty, TyCtxt, TypingEnv, TypingMode,
    Unnormalized,
};
use rustc_span::Span;
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::symbol::Symbol;
use rustc_trait_selection::regions::InferCtxtRegionExt;
use rustc_trait_selection::traits::{self, ObligationCause, ObligationCtxt};
use vir::ast::VirErr;

/// Finds the concrete override of a `with` trait method, if one exists.
///
/// The call already resolved to the spec companion, whose blanket impl doesn't expose
/// overrides. Resolve the original trait's stub instead, and take the counterpart from the
/// helper generated beside the implementation that overrides it (see
/// `builtin_macros::attr_rewrite::split_trait_impl`).
///
/// Returns `Ok(None)` only when the stub is not overridden for these arguments (or they
/// are too generic to tell), so the inherited default applies. An override without a
/// helper is not verified against the trait's contract, so it is rejected rather than
/// treated as the inherited default.
pub(crate) fn impl_counterpart<'tcx>(
    span: Span,
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    spec_method: DefId,
    args: GenericArgsRef<'tcx>,
) -> Result<Option<(DefId, GenericArgsRef<'tcx>)>, VirErr> {
    let Some(spec_trait) = tcx.trait_of_assoc(spec_method) else {
        return Ok(None);
    };
    if !is_verified_counterpart(def_attrs(tcx, spec_method))
        || !is_verified_trait(def_attrs(tcx, spec_trait))
    {
        return Ok(None);
    }
    let name = tcx.item_name(spec_method);
    let Some(base) = name.as_str().strip_prefix(VERIFIED_PREFIX) else {
        return Ok(None);
    };
    let [trait_ref] = supertraits(tcx, spec_trait, None)[..] else {
        return Ok(None);
    };
    // An external trait's method is not a stub; its specification is on the proxy.
    let Some(stub) = tcx
        .associated_items(trait_ref.def_id)
        .filter_by_name_unhygienic_and_kind(Symbol::intern(base), AssocTag::Fn)
        .next()
    else {
        return Ok(None);
    };

    // The spec companion has the trait's generics, so the arguments carry over.
    let ResolutionResult::Resolved {
        resolved_item: ResolvedItem::FromImpl(overriding, res_args),
        ..
    } = resolve_trait_item(span, tcx, typing_env, stub.def_id, args)?
    else {
        return Ok(None);
    };

    // The helper has the implementation's generics, so the arguments carry over.
    let name = Symbol::intern(&format!("{VERIFIED_IMPL_PREFIX}{base}"));
    let counterpart = helper_impl_of(tcx, tcx.parent(overriding)).and_then(|helper_impl| {
        tcx.associated_items(helper_impl)
            .filter_by_name_unhygienic_and_kind(name, AssocTag::Fn)
            .find(|item| is_verified_counterpart(def_attrs(tcx, item.def_id)))
    });
    match counterpart {
        Some(counterpart) => Ok(Some((counterpart.def_id, res_args))),
        None => err_span(
            span,
            format!(
                "cannot call `{}`: it overrides a trait method declared with `with ..` but is \
                 not verified; mark the implementation with `#[verus_verify]` and repeat \
                 the method's `#[verus_spec(with ..)]`",
                tcx.def_path_str(overriding)
            ),
        ),
    }
}

/// The implementation of the helper generated for `impl_def_id`: an implementation in
/// the same scope, of a helper trait whose supertrait, instantiated, is the trait
/// reference that `impl_def_id` implements.
fn helper_impl_of(tcx: TyCtxt<'_>, impl_def_id: DefId) -> Option<DefId> {
    let implemented = tcx.impl_trait_ref(impl_def_id).instantiate_identity().skip_norm_wip();
    let scope = tcx.opt_parent(impl_def_id);
    let mut helpers = tcx.trait_impls_in_crate(impl_def_id.krate).iter().filter(|helper_impl| {
        // The helper is declared in an anonymous constant next to the implementation.
        let helper_scope = tcx.opt_parent(**helper_impl).and_then(|c| tcx.opt_parent(c));
        if helper_scope != scope {
            return false;
        }
        let helper_ref = tcx.impl_trait_ref(**helper_impl).instantiate_identity().skip_norm_wip();
        matches!(
            supertraits(tcx, helper_ref.def_id, Some(helper_ref.args))[..],
            [supertrait] if is_verified_impl_helper(def_attrs(tcx, helper_ref.def_id))
                && supertrait == implemented
        )
    });
    let helper = helpers.next()?;
    helpers.next().is_none().then_some(*helper)
}

/// The trait references among the explicit supertraits of `trait_def_id`, other than
/// the implicit sizedness bounds, instantiated with `args` if given.
fn supertraits<'tcx>(
    tcx: TyCtxt<'tcx>,
    trait_def_id: DefId,
    args: Option<GenericArgsRef<'tcx>>,
) -> Vec<TraitRef<'tcx>> {
    let clauses = tcx.explicit_super_clauses_of(trait_def_id);
    let clauses: Vec<_> = match args {
        Some(args) => {
            clauses.iter_instantiated_copied(tcx, args).map(|c| c.skip_norm_wip().0).collect()
        }
        None => clauses.skip_binder().iter().map(|(c, _)| *c).collect(),
    };
    clauses
        .into_iter()
        .filter_map(|clause| Some(clause.as_trait_clause()?.skip_binder().trait_ref))
        .filter(|trait_ref| !tcx.is_sizedness_trait(trait_ref.def_id))
        .collect()
}

/// For an implementation of the helper trait generated for an implementation of `Tr`,
/// the trait that VIR treats it as implementing: `Tr`'s companion that declares the
/// specifications of overriding bodies, with the generic arguments of `Tr`.
/// Returns `None` if `helper` is not such a helper trait.
pub(crate) fn helper_impl_target<'tcx>(
    ctxt: &Context<'tcx>,
    span: rustc_span::Span,
    impl_def_id: DefId,
    helper: DefId,
    args: GenericArgsRef<'tcx>,
) -> Option<Result<(DefId, GenericArgsRef<'tcx>), VirErr>> {
    let tcx = ctxt.tcx;
    if !is_verified_impl_helper(def_attrs(tcx, helper)) {
        return None;
    }
    let [implemented] = supertraits(tcx, helper, Some(args))[..] else {
        return Some(err_span(span, "ill-formed `with` implementation helper"));
    };
    let no_with = |name: String| {
        err_span(
            span,
            format!(
                "`{name}` is declared with `#[verus_spec(with ..)]`, but `{}` does not declare \
                 it with `with`",
                tcx.def_path_str(implemented.def_id)
            ),
        )
    };
    let Some(companion) = ctxt.proof_with.impl_companion_of(implemented.def_id) else {
        let name = tcx.associated_items(impl_def_id).in_definition_order().next();
        let name = name.map(|item| item.name().to_string()).unwrap_or_default();
        return Some(no_with(name.strip_prefix(VERIFIED_IMPL_PREFIX).unwrap_or(&name).to_owned()));
    };
    for item in tcx.associated_items(impl_def_id).in_definition_order() {
        if !matches!(item.kind, rustc_middle::ty::AssocKind::Fn { .. }) {
            continue;
        }
        let name = item.name();
        let Some(decl) = tcx
            .associated_items(companion)
            .filter_by_name_unhygienic_and_kind(name, AssocTag::Fn)
            .next()
        else {
            let name = name.to_string();
            return Some(no_with(
                name.strip_prefix(VERIFIED_IMPL_PREFIX).unwrap_or(&name).to_owned(),
            ));
        };
        if let Err(err) =
            check_override_sig(tcx, impl_def_id, item.def_id, decl.def_id, implemented)
        {
            return Some(Err(err));
        }
    }
    Some(Ok((companion, implemented.args)))
}

/// Rust checks the helper's methods only against the helper trait, which copies their
/// signatures, so the signature declared by the companion is compared here: first the
/// types with lifetimes erased, then the lifetimes as Rust compares an impl method with
/// its trait method (see `override_regions_compatible`).
fn check_override_sig<'tcx>(
    tcx: TyCtxt<'tcx>,
    impl_def_id: DefId,
    counterpart: DefId,
    decl: DefId,
    implemented: TraitRef<'tcx>,
) -> Result<(), VirErr> {
    let typing_env = TypingEnv::non_body_analysis(tcx, counterpart);
    let normalize = |sig: rustc_middle::ty::PolyFnSig<'tcx>| {
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        tcx.normalize_erasing_regions(typing_env, Unnormalized::new_wip(sig))
    };
    let args = GenericArgs::identity_for_item(tcx, counterpart).rebase_onto(
        tcx,
        impl_def_id,
        implemented.args,
    );
    let expected = normalize(tcx.fn_sig(decl).instantiate(tcx, args).skip_norm_wip());
    let found = normalize(tcx.fn_sig(counterpart).instantiate_identity().skip_norm_wip());
    if expected != found {
        return err_span(
            tcx.def_span(counterpart),
            format!(
                "incompatible type for trait: the `with` clause of this method does not match \
                 the declaration in `{}`: expected `{expected}`, found `{found}`",
                tcx.def_path_str(implemented.def_id)
            ),
        );
    }
    if let Some(counterpart) = counterpart.as_local()
        && !override_regions_compatible(tcx, counterpart, decl, args)
    {
        return err_span(
            tcx.def_span(counterpart),
            format!(
                "lifetime mismatch: the `with` clause of this method has stricter lifetime \
                 requirements than the declaration in `{}`",
                tcx.def_path_str(implemented.def_id)
            ),
        );
    }
    Ok(())
}

/// Whether `counterpart` may override `decl`, instantiated with `decl_args`, as far as
/// lifetimes go: the declared signature must be a supertype of the overriding one, and
/// the overriding method's own bounds must follow from the declaration's. This mirrors
/// rustc's `compare_method_predicate_entailment`; a stricter override would let a body
/// keep a tracked borrow longer than its callers lend it.
fn override_regions_compatible<'tcx>(
    tcx: TyCtxt<'tcx>,
    counterpart: LocalDefId,
    decl: DefId,
    decl_args: GenericArgsRef<'tcx>,
) -> bool {
    let span = tcx.def_span(counterpart);
    let cause = ObligationCause::misc(span, counterpart);

    let impl_clauses = tcx.clauses_of(tcx.parent(counterpart.to_def_id()));
    let mut clauses = impl_clauses.instantiate_identity(tcx).clauses;
    clauses.extend(tcx.clauses_of(decl).instantiate_own(tcx, decl_args).map(|(c, _)| c));
    let clauses = clauses.into_iter().map(Unnormalized::skip_norm_wip);
    let param_env = ParamEnv::new(tcx, tcx.mk_clauses_from_iter(clauses));
    let param_env = traits::normalize_param_env_or_error(tcx, param_env, cause.clone());

    let infcx = tcx.infer_ctxt().build(TypingMode::non_body_analysis());
    let ocx = ObligationCtxt::new(&infcx);
    for (clause, _) in tcx.clauses_of(counterpart).instantiate_own_identity() {
        let clause = ocx.normalize(&cause, param_env, clause);
        ocx.register_obligation(traits::Obligation::new(tcx, cause.clone(), param_env, clause));
    }

    let found = infcx.instantiate_binder_with_fresh_vars(
        span,
        BoundRegionConversionTime::HigherRankedType,
        tcx.fn_sig(counterpart).instantiate_identity().skip_norm_wip(),
    );
    let found = ocx.normalize(&cause, param_env, Unnormalized::new_wip(found));
    let expected = tcx.fn_sig(decl).instantiate(tcx, decl_args).skip_norm_wip();
    let expected = tcx.liberate_late_bound_regions(counterpart.to_def_id(), expected);
    let mut wf_tys: FxIndexSet<Ty<'tcx>> = expected.inputs_and_output.iter().collect();
    let expected = ocx.normalize(&cause, param_env, Unnormalized::new_wip(expected));
    wf_tys.extend(expected.inputs_and_output.iter());

    if ocx.sup(&cause, param_env, expected, found).is_err() {
        return false;
    }
    if matches!(ocx.evaluate_obligations_error_on_ambiguity(), TraitErrors::HasErrors(_)) {
        return false;
    }
    infcx.resolve_regions(counterpart, param_env, wf_tys).is_empty()
}

/// The companion that an implementation of the helper trait `helper` stands for.
pub(crate) fn helper_companion(ctxt: &Context<'_>, helper: DefId) -> Option<DefId> {
    let tcx = ctxt.tcx;
    if !is_verified_impl_helper(def_attrs(tcx, helper)) {
        return None;
    }
    let [implemented] = supertraits(tcx, helper, None)[..] else {
        return None;
    };
    ctxt.proof_with.impl_companion_of(implemented.def_id)
}

//! This module contains the functionality to convert from the wacky tcx data
//! structures into the THIR. The `builder` is generally ignorant of the tcx,
//! etc., and instead goes through the `Cx` for most of its work.

use rustc_data_structures::steal::Steal;
use rustc_errors::ErrorGuaranteed;
use rustc_hir::attrs::lang_items::LangItem;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{self as hir, HirId, find_attr};
use rustc_middle::thir::*;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::bug;

/// Query implementation for [`TyCtxt::thir_body`].
pub(crate) fn thir_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def: LocalDefId,
) -> Result<(&'tcx Steal<Thir<'tcx>>, ExprId), ErrorGuaranteed> {
    if let Some(result) = compiled_thir_body(tcx, owner_def) {
        return result; // Verus
    }
    let (thir, expr) = thir_body_inner(tcx, owner_def, None)?;
    Ok((tcx.alloc_steal_thir(thir), expr))
}

/// (Verus) The fully erased THIR of a body for which `is_compiled_body`
pub fn compiled_thir_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def: LocalDefId,
) -> Option<rustc_middle::queries::thir_body::ProvidedValue<'tcx>> {
    let full_erasure = crate::verus::get_full_erasure_ctxt()
        .filter(|_| identify_ghost_code::is_compiled_body(tcx, owner_def))?;
    let result = thir_body_full_erasure(tcx, owner_def, full_erasure);
    Some(result.map(|(thir, expr)| (tcx.alloc_steal_thir(thir), expr)))
}

/// Build the THIR in Verus's "full erasure" mode (see verus.rs).
/// This does NOT go through the query system.
pub(crate) fn thir_body_full_erasure<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def: LocalDefId,
    full_erasure: std::sync::Arc<crate::verus::FullErasureCtxt>,
) -> Result<(Thir<'tcx>, ExprId), ErrorGuaranteed> {
    thir_body_inner(tcx, owner_def, Some(full_erasure))
}

fn thir_body_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def: LocalDefId,
    full_erasure: Option<std::sync::Arc<crate::verus::FullErasureCtxt>>,
) -> Result<(Thir<'tcx>, ExprId), ErrorGuaranteed> {
    if cfg!(debug_assertions)
        && matches!(tcx.def_kind(owner_def), DefKind::Const | DefKind::AssocConst)
    {
        debug_assert!(
            tcx.const_of_item(owner_def.to_def_id()).is_none(),
            "thir_body queried for directly represented const item: {owner_def:?}"
        );
    }

    let is_full_erasure = full_erasure.is_some();
    if !is_full_erasure {
        crate::verus::ensure_verus_ctxt_available(tcx, owner_def)?;
    }

    let body = tcx.hir_body_owned_by(owner_def);
    let mut cx: ThirBuildCx<'tcx> = ThirBuildCx::new(tcx, owner_def, full_erasure);
    if let Some(reported) = cx.typeck_results.tainted_by_errors {
        return Err(reported);
    }

    let expr = if let Some(t) = crate::verus::erase_body(&mut cx, owner_def) {
        crate::verus::erase_tree(&mut cx, body.value, t)
    } else if let Some(e) = crate::verus::full_erasure_erase_body(&mut cx, owner_def, body.value) {
        e
    } else {
        cx.mirror_expr(body.value)
    };

    // Lower the params before the body's expression so errors from params are shown first.
    let owner_id = tcx.local_def_id_to_hir_id(owner_def);
    if let Some(fn_decl) = tcx.hir_fn_decl_by_hir_id(owner_id) {
        let closure_env_param = cx.closure_env_param(owner_def, owner_id);
        let explicit_params = cx.explicit_params(owner_id, fn_decl, &body);
        cx.thir.params = closure_env_param.into_iter().chain(explicit_params).collect();

        // The resume argument may be missing, in that case we need to provide it here.
        // It will always be `()` in this case.
        if tcx.is_coroutine(owner_def.to_def_id()) && body.params.is_empty() {
            cx.thir.params.push(Param {
                ty: tcx.types.unit,
                pat: None,
                ty_span: None,
                self_kind: None,
                hir_id: None,
            });
        }
    }

    // Note: this call requires cx.thir.params to be initialized
    let expr = crate::verus_time_travel_prevention::body_post(&mut cx, body.value, expr);

    //dbg!(cx.thir.exprs.iter().enumerate().collect::<Vec<_>>());
    //dbg!(cx.thir.blocks.iter().enumerate().collect::<Vec<_>>());
    //dbg!(cx.thir.stmts.iter().enumerate().collect::<Vec<_>>());
    //dbg!(expr);

    if !is_full_erasure {
        cx.verus_ctxt.finish();
    }

    Ok((cx.thir, expr))
}

/// Context for lowering HIR to THIR for a single function body (or other kind of body).
pub(crate) struct ThirBuildCx<'tcx> {
    pub(crate) tcx: TyCtxt<'tcx>,
    /// The THIR data that this context is building.
    pub(crate) thir: Thir<'tcx>,

    pub(crate) typing_env: ty::TypingEnv<'tcx>,

    pub(crate) typeck_results: &'tcx ty::TypeckResults<'tcx>,

    /// False to indicate that adjustments should not be applied. Only used for `custom_mir`
    apply_adjustments: bool,

    /// The `DefId` of the owner of this body.
    pub(crate) body_owner: DefId,

    pub(crate) verus_ctxt: crate::verus::VerusThirBuildCtxt,
}

impl<'tcx> ThirBuildCx<'tcx> {
    fn new(
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        full_erasure: Option<std::sync::Arc<crate::verus::FullErasureCtxt>>,
    ) -> Self {
        let typeck_results = tcx.typeck(def);
        let hir_id = tcx.local_def_id_to_hir_id(def);

        let body_type = match tcx.hir_body_owner_kind(def) {
            rustc_hir::BodyOwnerKind::Fn | rustc_hir::BodyOwnerKind::Closure => {
                // fetch the fully liberated fn signature (that is, all bound
                // types/lifetimes replaced)
                BodyTy::Fn(typeck_results.liberated_fn_sigs()[hir_id])
            }
            rustc_hir::BodyOwnerKind::Const { .. } | rustc_hir::BodyOwnerKind::Static(_) => {
                // Get the revealed type of this const. This is *not* the adjusted
                // type of its body, which may be a subtype of this type. For
                // example:
                //
                // fn foo(_: &()) {}
                // static X: fn(&'static ()) = foo;
                //
                // The adjusted type of the body of X is `for<'a> fn(&'a ())` which
                // is not the same as the type of X. We need the type of the return
                // place to be the type of the constant because NLL typeck will
                // equate them.
                BodyTy::Const(typeck_results.node_type(hir_id))
            }
            rustc_hir::BodyOwnerKind::GlobalAsm => {
                BodyTy::GlobalAsm(typeck_results.node_type(hir_id))
            }
        };

        Self {
            tcx,
            thir: Thir::new(body_type),
            typing_env: ty::TypingEnv::post_typeck_until_borrowck_for_mir_build(tcx, def),
            typeck_results,
            body_owner: def.to_def_id(),
            apply_adjustments: !find_attr!(tcx, hir_id, CustomMir(..)),
            verus_ctxt: crate::verus::VerusThirBuildCtxt::new(tcx, def, full_erasure),
        }
    }

    pub(crate) fn pattern_from_hir(&mut self, pat: &'tcx hir::Pat<'tcx>) -> Box<Pat<'tcx>> {
        self.pattern_from_hir_with_annotation(pat, None)
    }

    fn pattern_from_hir_with_annotation(
        &mut self,
        pat: &'tcx hir::Pat<'tcx>,
        let_stmt_type: Option<&hir::Ty<'tcx>>,
    ) -> Box<Pat<'tcx>> {
        let pat = crate::thir::pattern::pat_from_hir(
            self,
            self.tcx,
            self.typing_env,
            self.typeck_results,
            pat,
            let_stmt_type,
        );
        crate::verus::erase_pat(self, pat)
    }

    fn closure_env_param(&self, owner_def: LocalDefId, expr_id: HirId) -> Option<Param<'tcx>> {
        if self.tcx.def_kind(owner_def) != DefKind::Closure {
            return None;
        }

        let closure_ty = self.typeck_results.node_type(expr_id);
        Some(match *closure_ty.kind() {
            ty::Coroutine(..) => {
                Param { ty: closure_ty, pat: None, ty_span: None, self_kind: None, hir_id: None }
            }
            ty::Closure(_, args) => {
                let closure_env_ty = self.tcx.closure_env_ty(
                    closure_ty,
                    args.as_closure().kind(),
                    self.tcx.lifetimes.re_erased,
                );
                Param {
                    ty: closure_env_ty,
                    pat: None,
                    ty_span: None,
                    self_kind: None,
                    hir_id: None,
                }
            }
            ty::CoroutineClosure(_, args) => {
                let closure_env_ty = self.tcx.closure_env_ty(
                    closure_ty,
                    args.as_coroutine_closure().kind(),
                    self.tcx.lifetimes.re_erased,
                );
                Param {
                    ty: closure_env_ty,
                    pat: None,
                    ty_span: None,
                    self_kind: None,
                    hir_id: None,
                }
            }
            _ => bug!("unexpected closure type: {closure_ty}"),
        })
    }

    fn explicit_params(
        &mut self,
        owner_id: HirId,
        fn_decl: &'tcx hir::FnDecl<'tcx>,
        body: &'tcx hir::Body<'tcx>,
    ) -> impl Iterator<Item = Param<'tcx>> {
        let fn_sig = self.typeck_results.liberated_fn_sigs()[owner_id];

        body.params.iter().enumerate().map(move |(index, param)| {
            let ty_span = fn_decl
                .inputs
                .get(index)
                // Make sure that inferred closure args have no type span
                .and_then(|ty| if param.pat.span != ty.span { Some(ty.span) } else { None });

            let self_kind = if index == 0 && fn_decl.implicit_self().has_implicit_self() {
                Some(fn_decl.implicit_self())
            } else {
                None
            };

            // C-variadic fns also have a `VaList` input that's not listed in `fn_sig`
            // (as it's created inside the body itself, not passed in from outside).
            let ty = if fn_decl.c_variadic() && index == fn_decl.inputs.len() {
                let va_list_did = self.tcx.require_lang_item(LangItem::VaList, param.span);

                self.tcx
                    .type_of(va_list_did)
                    .instantiate(self.tcx, &[self.tcx.lifetimes.re_erased.into()])
                    .skip_norm_wip()
            } else {
                fn_sig.inputs()[index]
            };

            let pat: Box<Pat<'tcx>> = self.pattern_from_hir(param.pat);
            Param { pat: Some(pat), ty, ty_span, self_kind, hir_id: Some(param.hir_id) }
        })
    }

    fn user_args_applied_to_ty_of_hir_id(
        &self,
        hir_id: HirId,
    ) -> Option<ty::CanonicalUserType<'tcx>> {
        crate::thir::util::user_args_applied_to_ty_of_hir_id(self.tcx, self.typeck_results, hir_id)
    }
}

mod block;
mod expr;

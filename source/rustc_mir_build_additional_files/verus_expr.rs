use crate::thir::cx::ThirBuildCx;
use crate::verus::CallErasure;
use crate::verus::{
    LocalInvariantBody, erase_node, erase_node_unadjusted, erase_tree_kind, handle_call,
    is_node_with_single_arg_erased_or_shadow,
};
use crate::verus_time_travel_prevention::try_move_head_into_shadow;
use rustc_hir::HirId;
use rustc_hir::{Expr, ExprKind, UnOp};
use rustc_middle::thir;
use rustc_middle::thir::{ExprId, LocalVarId, Pat, PatKind};
use rustc_middle::ty::adjustment::{Adjust, Adjustment, AutoBorrow, DerefAdjustKind};
use rustc_middle::ty::{Ty, TyKind};

// To avoid edits and conflicts in thir/cx/expr.rs, postprocess some of the work for expr.rs here
pub(crate) fn apply_adjustment_post<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx Expr<'tcx>,
    adjustment: &Adjustment<'tcx>,
    kind: rustc_middle::thir::ExprKind<'tcx>,
) -> rustc_middle::thir::ExprKind<'tcx> {
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        return kind;
    };

    // This has to go first because:
    //  try_move_head_into_shadow handles fields/dereferences for shadow values
    //  erase_node handles a variety of ops for ghost values AND shadow values
    // If try_move_head_into_shadow applies, it needs to take priority.
    if let Some(kind) = try_move_head_into_shadow(cx, expr, adjustment.target, &kind) {
        return kind;
    }

    let kind = match adjustment.kind {
        Adjust::Deref(DerefAdjustKind::Builtin | DerefAdjustKind::Overloaded(_))
        | Adjust::Borrow(AutoBorrow::Ref(_))
        | Adjust::NeverToAny => {
            // Adjust::Deref(None) -> implicit *
            // Adjust::Borrow(AutoBorrow::Ref(_)) -> implicit &
            // Adjust::Deref(Some(_)) -> This case means inserting a Deref::deref function.
            //   In spec code that would usually be an error, except for some cases
            //   like Arc or Rc where we ignore the deref in spec code.
            //   In all those cases we also want to erase.
            if is_node_with_single_arg_erased_or_shadow(cx, &erasure_ctxt, &kind) {
                erase_node(cx, expr, adjustment.target, kind)
            } else {
                kind
            }
        }
        _ => kind,
    };
    crate::verus_time_travel_prevention::expr_post(cx, expr, adjustment.target, kind)
}

/// When an implicit deref is expanded, the entire adjustment is expanded to something like
/// `*deref_mut(&mut e)`
/// This function runs on the intermediate `&mut e` expression.
pub(crate) fn apply_implicit_deref_borrow_post<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx Expr<'tcx>,
    ty: Ty<'tcx>,
    kind: rustc_middle::thir::ExprKind<'tcx>,
) -> rustc_middle::thir::ExprKind<'tcx> {
    crate::verus_time_travel_prevention::expr_post(cx, expr, ty, kind)
}

// To avoid edits and conflicts in thir/cx/expr.rs, preprocess some of the work for expr.rs here
pub(crate) fn mirror_expr_pre<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<rustc_middle::thir::ExprKind<'tcx>> {
    if cx.verus_ctxt.full_erasure.is_some() {
        return crate::verus::full_erasure_mirror_expr_pre(cx, expr);
    }
    match expr.kind {
        ExprKind::MethodCall(..) | ExprKind::Call(..) | ExprKind::Struct(..) => {
            let (call_erasure, _) = handle_call(&cx.verus_ctxt, expr);
            match call_erasure {
                CallErasure::EraseTree(t) => Some(erase_tree_kind(cx, expr, expr.hir_id, t)),
                _ => None,
            }
        }
        _ => None,
    }
}

// To avoid edits and conflicts in thir/cx/expr.rs, postprocess some of the work for expr.rs here
pub(crate) fn mirror_expr_post<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx Expr<'tcx>,
    kind: rustc_middle::thir::ExprKind<'tcx>,
) -> rustc_middle::thir::ExprKind<'tcx> {
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        return kind;
    };

    let ty = cx.typeck_results.expr_ty(expr);
    if let Some(kind) = try_move_head_into_shadow(cx, expr, ty, &kind) {
        return kind;
    }

    let kind = match expr.kind {
        ExprKind::MethodCall(..) | ExprKind::Call(..) | ExprKind::Struct(..) => {
            let (call_erasure, force_treat_inhabited) = handle_call(&cx.verus_ctxt, expr);
            if force_treat_inhabited {
                // We use the id of the fun because we don't know the id of the call yet
                if let thir::ExprKind::Call { fun, .. } = kind {
                    cx.verus_ctxt.extra_thir.force_treat_inhabited.insert(fun);
                }
            }
            if let CallErasure::ShrRefStructWrap = call_erasure {
                return crate::verus::shr_ref_struct_wrap(cx, &erasure_ctxt, expr, kind);
            }
            if call_erasure.should_erase() { erase_node_unadjusted(cx, expr, kind) } else { kind }
        }
        ExprKind::Field(..) | ExprKind::AddrOf(..) => {
            if is_node_with_single_arg_erased_or_shadow(cx, &erasure_ctxt, &kind) {
                erase_node_unadjusted(cx, expr, kind)
            } else {
                kind
            }
        }
        ExprKind::Unary(UnOp::Deref, _) if !cx.typeck_results.is_method_call(expr) => {
            if is_node_with_single_arg_erased_or_shadow(cx, &erasure_ctxt, &kind) {
                erase_node_unadjusted(cx, expr, kind)
            } else {
                kind
            }
        }
        _ => kind,
    };

    crate::verus_time_travel_prevention::expr_post(cx, expr, ty, kind)
}

pub(crate) fn enter_guard<'tcx>(cx: &mut ThirBuildCx<'tcx>, pat: &Pat<'tcx>) {
    let mut v = vec![];
    pat_get_ids(pat, &mut v);
    cx.verus_ctxt.guard_pattern_vars.push(v);
}

pub(crate) fn exit_guard<'tcx>(cx: &mut ThirBuildCx<'tcx>) {
    cx.verus_ctxt.guard_pattern_vars.pop().unwrap();
}

/// Called before mirroring a statement of a block.
/// Returns the index of the first ExprId for the statement (to be passed to `after_stmt`).
pub(crate) fn before_stmt<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    stmt: &'tcx rustc_hir::Stmt<'tcx>,
) -> usize {
    exit_local_invariants_ending_at(cx, stmt.hir_id);
    cx.thir.exprs.len()
}

/// Called before mirroring the tail expression of a block
pub(crate) fn before_tail_expr<'tcx>(cx: &mut ThirBuildCx<'tcx>, expr: &'tcx Expr<'tcx>) {
    exit_local_invariants_ending_at(cx, expr.hir_id);
}

fn exit_local_invariants_ending_at<'tcx>(cx: &mut ThirBuildCx<'tcx>, hir_id: HirId) {
    if let Some(ctxt) = cx.verus_ctxt.ctxt.clone()
        && let Some(bodies) = ctxt.local_invariant_ends.get(&hir_id)
    {
        for body in bodies.iter() {
            exit_local_invariant(cx, body);
        }
    }
}

/// Called after mirroring a statement of a block
pub(crate) fn after_stmt<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    stmt: &'tcx rustc_hir::Stmt<'tcx>,
    start_idx: usize,
) {
    let Some(ctxt) = cx.verus_ctxt.ctxt.clone() else {
        return;
    };
    let Some(bodies) = ctxt.local_invariant_begins.get(&stmt.hir_id) else {
        return;
    };
    // Find the calls to open_local_invariant_begin in the statement, in order
    let mut begin_calls = vec![];
    for i in start_idx..cx.thir.exprs.len() {
        let expr_id = ExprId::from_usize(i);
        if let thir::ExprKind::Call { ty, .. } = &cx.thir.exprs[expr_id].kind
            && let TyKind::FnDef(def_id, _) = ty.kind()
            && Some(*def_id) == ctxt.open_local_invariant_begin_fn_def_id
        {
            begin_calls.push(expr_id);
        }
    }
    for body in bodies.iter() {
        if let Some(expr_id) = begin_calls.get(body.begin_call_index) {
            cx.verus_ctxt.extra_thir.local_inv_begin_calls.insert(*expr_id, body.begin_key());
        }
        cx.verus_ctxt.local_invariants.push((cx.thir.exprs.len(), body.clone()));
    }
}

/// Called after mirroring a block
pub(crate) fn exit_block<'tcx>(cx: &mut ThirBuildCx<'tcx>, block: &'tcx rustc_hir::Block<'tcx>) {
    // Bodies that last until the end of the block
    while let Some((_, body)) = cx.verus_ctxt.local_invariants.last()
        && body.block_hir_id == block.hir_id
    {
        let body = body.clone();
        exit_local_invariant(cx, &body);
    }
}

fn exit_local_invariant<'tcx>(cx: &mut ThirBuildCx<'tcx>, body: &LocalInvariantBody) {
    let Some(pos) =
        cx.verus_ctxt.local_invariants.iter().rposition(|(_, b)| b.begin_key() == body.begin_key())
    else {
        return;
    };
    let (old_idx, _) = cx.verus_ctxt.local_invariants.remove(pos);
    let new_idx = cx.thir.exprs.len();
    for i in old_idx..new_idx {
        let expr_id = ExprId::from_usize(i);
        if matches!(
            cx.thir.exprs[expr_id].kind,
            rustc_middle::thir::ExprKind::Call { .. }
                | rustc_middle::thir::ExprKind::Loop { .. }
                | rustc_middle::thir::ExprKind::LoopMatch { .. }
        ) {
            cx.verus_ctxt
                .extra_thir
                .local_invs_for_node
                .entry(expr_id)
                .or_insert_with(|| vec![])
                .push(body.clone());
        }
    }
}

pub(crate) fn is_bound_via_pattern_guard<'tcx>(cx: &ThirBuildCx<'tcx>, var_hir_id: HirId) -> bool {
    let var = LocalVarId(var_hir_id);
    cx.verus_ctxt.guard_pattern_vars.iter().any(|v| v.iter().any(|v| v == &var))
}

fn pat_get_ids<'tcx>(pat: &Pat<'tcx>, out: &mut Vec<LocalVarId>) {
    match &pat.kind {
        PatKind::Missing => {}
        PatKind::Wild => {}
        PatKind::Binding {
            name: _,
            mode: _,
            var,
            ty: _,
            subpattern,
            is_primary: _,
            is_shorthand: _,
        } => {
            out.push(*var);
            if let Some(subpattern) = subpattern {
                pat_get_ids(subpattern, out);
            }
        }
        PatKind::Variant { adt_def: _, args: _, variant_index: _, subpatterns }
        | PatKind::Leaf { subpatterns } => {
            for field_pat in subpatterns.iter() {
                pat_get_ids(&field_pat.pattern, out);
            }
        }
        PatKind::Deref { subpattern, pin: _ } => pat_get_ids(subpattern, out),
        PatKind::DerefPattern { subpattern, borrow: _ } => {
            pat_get_ids(subpattern, out);
        }
        PatKind::Constant { value: _ } => {}
        PatKind::Range(_pat_range) => {}
        PatKind::Slice { prefix, slice, suffix } | PatKind::Array { prefix, slice, suffix } => {
            for p in prefix.iter() {
                pat_get_ids(p, out);
            }
            if let Some(sl) = slice {
                pat_get_ids(sl, out);
            }
            for p in suffix.iter() {
                pat_get_ids(p, out);
            }
        }
        PatKind::Or { pats } => {
            if pats.len() > 0 {
                pat_get_ids(&pats[0], out);
            }
        }
        PatKind::Guard { subpattern, condition: _ } => {
            pat_get_ids(subpattern, out);
        }
        PatKind::Never => {}
        PatKind::Error(_error_guaranteed) => {}
    }
}

pub(crate) fn scope_post<'tcx>(cx: &mut ThirBuildCx<'tcx>, expr_id: ExprId) -> ExprId {
    let thir::ExprKind::Scope { region_scope, value, hir_id } = cx.thir[expr_id].kind else {
        panic!("scope_post expected ExprKind::Scope");
    };

    // Replace `Scope(two_phase_mutable_reference_tie(&mut a, &mut b))` with:
    // two_phase_mutable_reference_tie(Scope(&mut a), &mut b)
    //
    // The reason to do this is that the mir_build code specifically looks for the following
    // pattern: `func_call(..., two_phase_mutable_reference_tie(...), ...)`
    // and having a Scope in between interferes with that.
    //
    // REVIEW: given the complexity of this transformation, it may be better to just handle
    // Scopes in the mir building code so we can delete this step.

    match cx.thir.exprs[value].kind {
        thir::ExprKind::Call { ty, fun, ref args, from_hir_call, fn_span } => {
            let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
                return expr_id;
            };
            match ty.kind() {
                TyKind::FnDef(fn_def_id, _)
                    if *fn_def_id == erasure_ctxt.two_phase_mutable_reference_tie_fn_def_id
                        || *fn_def_id == erasure_ctxt.mutable_reference_tie_fn_def_id =>
                {
                    assert!(args.len() == 2);
                    let arg0 = args[0];
                    let arg1 = args[1];
                    let arg = cx.thir.exprs.push(thir::Expr {
                        temp_scope_id: cx.thir[expr_id].temp_scope_id,
                        ty: cx.thir[arg0].ty,
                        span: cx.thir[arg0].span,
                        kind: thir::ExprKind::Scope { region_scope, value: arg0, hir_id },
                    });
                    let args = Box::new([arg, arg1]);
                    return cx.thir.exprs.push(thir::Expr {
                        temp_scope_id: cx.thir[value].temp_scope_id,
                        ty: cx.thir.exprs[value].ty,
                        span: cx.thir.exprs[value].span,
                        kind: thir::ExprKind::Call { ty, fun, args, from_hir_call, fn_span },
                    });
                }
                _ => {}
            }
        }
        _ => {}
    }
    return expr_id;
}

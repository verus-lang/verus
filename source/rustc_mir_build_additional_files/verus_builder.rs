/*! This is used to inject logic in the MIR-builder code.

There are a few reasons we need to modify the MIR:

### Fixing CFG deletions

Typically, the MIR builder deletes CFG edges coming out of function calls that never return,
as judged by the inhabitedness of the return type.
However, Rust may determine some types are uninhabited when they are NOT uninhabited in
Verus's model because of the mode system (e.g. all spec values are inhabited).
Thus, we inject our own check before the builder deletes the edge.

### Emitting constraints for LocalInvariant

A LocalInvariant is opened and closed by statements of a block like this
(e.g., in the expansion of the open_local_invariant! macro):

```rust
let (guard, mut i) = vstd::invariant::open_local_invariant_begin(credit, inv);
stmt1;
...
stmtn;
proof { vstd::invariant::open_invariant_end(guard, i); }
```

where `guard: InvariantBlockGuard<'a, V>`.
(The `open_invariant_end` may also be a statement directly in the block, without the
`proof` block.)

We need to keep 'a alive through all the statements stmt1 ... stmtn. Initially, it seems
the easiest way to do this is just add a constraint that 'a is alive at the
`open_invariant_end` call (and indeed we do have such a constraint); the problem
is this call might not be reached in the event of nontermination.
Therefore, we need to inject this `'a alive` constraint at enough points in the invariant
body (stmt1 ... stmtn) so that some constraint is always reachable.
(See `LocalInvariantBody`.)
*/

use crate::builder::{BasicBlock, BorrowKind, Builder, PlaceBuilder, Rvalue, TerminatorKind, Ty};
use rustc_hir::HirId;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::mir::{Local, Operand, WithRetag};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{TyCtxt, TyKind};
use std::collections::{HashMap, HashSet};

pub(crate) struct VerusMirBuilderCtxt {
    force_treat_inhabited: HashSet<rustc_middle::mir::BasicBlock>,
    // BasicBlock to the expr id of the call
    bb_to_expr_id: HashMap<rustc_middle::mir::BasicBlock, ExprId>,
    // For each LocalInvariantBody (by `begin_key`), a local holding a copy of the
    // `&LocalInvariant` argument passed to `open_local_invariant_begin`
    local_inv_anchors: HashMap<(HirId, usize), Local>,
}

impl VerusMirBuilderCtxt {
    pub(crate) fn new() -> Self {
        Self {
            force_treat_inhabited: HashSet::new(),
            bb_to_expr_id: HashMap::new(),
            local_inv_anchors: HashMap::new(),
        }
    }
}

/// The builder calls this before emitting a call into the CFG.
/// If the call is to `open_local_invariant_begin` and begins a LocalInvariant body,
/// copy the `&LocalInvariant` argument into a fresh local (the "anchor"),
/// which `emit_extra_constraints` borrows to keep the invariant borrowed during the body.
pub(super) fn record_local_invariant_anchor<'a, 'tcx>(
    this: &mut Builder<'a, 'tcx>,
    block: rustc_middle::mir::BasicBlock,
    expr_id: ExprId,
    args: &[rustc_span::Spanned<Operand<'tcx>>],
) {
    let Some(extra_thir) = this.verus_extra_thir.clone() else {
        return;
    };
    let Some(key) = extra_thir.local_inv_begin_calls.get(&expr_id) else {
        return;
    };
    let [_credit, inv] = args else {
        panic!("open_local_invariant_begin expected 2 args");
    };
    let place = match &inv.node {
        Operand::Copy(place) | Operand::Move(place) => *place,
        Operand::Constant(_) | Operand::RuntimeChecks(_) => return,
    };
    let ty = place.ty(&this.local_decls, this.tcx).ty;
    let anchor = this.temp(ty, inv.span);
    let source_info = this.source_info(inv.span);
    this.cfg.push_assign(
        block,
        source_info,
        anchor,
        Rvalue::Use(Operand::Copy(place), WithRetag::Yes),
    );
    this.verus_mir_builder_ctxt.local_inv_anchors.insert(*key, anchor.local);
}

/// The builder calls this when emitting the call into the CFG for the first time.
pub(super) fn record_call_inhabitedness<'a, 'tcx>(
    this: &mut Builder<'a, 'tcx>,
    block: rustc_middle::mir::BasicBlock,
    expr_id: ExprId,
    fun_expr_id: ExprId,
) {
    let Some(extra_thir) = this.verus_extra_thir.clone() else {
        return;
    };
    this.verus_mir_builder_ctxt.bb_to_expr_id.insert(block, expr_id);
    if extra_thir.force_treat_inhabited.contains(&fun_expr_id) {
        this.verus_mir_builder_ctxt.force_treat_inhabited.insert(block);
    }
}

/// The builder calls this when deciding if it should delete the edge.
pub(crate) fn skip_edge_deletion_for_uninhabited_ty<'a, 'tcx>(
    verus_mir_builder_ctxt: &VerusMirBuilderCtxt,
    tcx: TyCtxt<'tcx>,
    def_id: LocalDefId,
    block: rustc_middle::mir::BasicBlock,
    ty: Ty<'tcx>,
) -> bool {
    func_ty_skip_edge_deletion_for_uninhabited_ty(tcx, def_id, ty)
        || verus_mir_builder_ctxt.force_treat_inhabited.contains(&block)
}

/// Typically, Rust removes part of the CFG if a function returns an uninhabited type.
/// However, we might have erased code with uninhabited types, e.g.,
/// `erased_ghost_value::<!>()`.
/// To prevent such calls from influencing the CFG, we check if any call is to
/// `erased_ghost_value`, and if so, skip the CFG trimming logic.
pub fn func_ty_skip_edge_deletion_for_uninhabited_ty<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: LocalDefId,
    ty: Ty<'tcx>,
) -> bool {
    match ty.kind() {
        TyKind::FnDef(fn_def_id, _) => {
            let def_id = crate::verus::enclosing_fn_local_def_id(tcx, def_id);
            let Some(erasure_ctxt) = crate::verus::get_verus_erasure_ctxt_option(def_id) else {
                return false;
            };
            *fn_def_id == erasure_ctxt.erased_ghost_value_fn_def_id
                || *fn_def_id == erasure_ctxt.shadow_ghost_value_fn_def_id
        }
        _ => false,
    }
}

/// Emit constraints for every open_local_invariant block are currently in.
pub(super) fn emit_extra_constraints<'a, 'tcx>(
    this: &mut Builder<'a, 'tcx>,
    block: rustc_middle::mir::BasicBlock,
    expr_id: ExprId,
) {
    let Some(extra_thir) = this.verus_extra_thir.clone() else {
        return;
    };
    let Some(vars) = extra_thir.local_invs_for_node.get(&expr_id) else {
        return;
    };
    for l in vars.iter() {
        let source_info = this.source_info(l.span);

        let Some(anchor) = this.verus_mir_builder_ctxt.local_inv_anchors.get(&l.begin_key()) else {
            continue;
        };
        let place = PlaceBuilder::from(*anchor).to_place(this);
        let rvalue = Rvalue::Ref(this.tcx.lifetimes.re_erased, BorrowKind::Shared, place);

        let place_ty = place.ty(&this.local_decls, this.tcx).ty;
        let ref_ty = Ty::new_imm_ref(this.tcx, this.tcx.lifetimes.re_erased, place_ty);
        let lhs = this.temp(ref_ty, l.span);

        this.cfg.push_assign(block, source_info, lhs, rvalue);
    }
}

/// If we have a call that never returns, and we want to delete the CFG edge,
/// we need to make sure it doesn't ruin the constraints relating to local_invariant.
///
/// Specifically, if we're in some open_local_invariant block with lifetime `'a`,
/// then `'a` needs to outlive the function lifetime. The only way to make such a constraint
/// is to add an `'a alive` constraint immediately after the call:
///
/// Call(...)
///    |
///    |
///    v
/// [ constraints...; ... ]
///
/// which is what we normally do.
/// However, we can't do this if the Call never returns.
/// Thus, for any Call where we would otherwise want to delete the CFG edge,
/// we instead draw an edge to an infinite-looping basic block that has the
/// necessary constraints:
///
/// Call(...)
///    |
///    |
///    v
/// [ constraints...; goto ]
///    ^                |
///    \                /
///     ----------------
pub(super) fn cfg_removal_fix_constraints<'a, 'tcx>(
    this: &mut Builder<'a, 'tcx>,
    basic_blocks_edited: Vec<usize>,
) {
    for block in basic_blocks_edited.iter() {
        let block = BasicBlock::from_usize(*block);
        cfg_removal_fix_constraints_one_block(this, block);
    }
}

pub(super) fn cfg_removal_fix_constraints_one_block<'a, 'tcx>(
    this: &mut Builder<'a, 'tcx>,
    block: rustc_middle::mir::BasicBlock,
) {
    let Some(extra_thir) = this.verus_extra_thir.clone() else {
        return;
    };
    let Some(expr_id) = this.verus_mir_builder_ctxt.bb_to_expr_id.get(&block) else {
        return;
    };
    let Some(ls) = extra_thir.local_invs_for_node.get(expr_id) else {
        return;
    };
    if ls.len() == 0 {
        return;
    }
    let source_info = this.source_info(ls[0].span);

    let new_block = this.cfg.start_new_block();

    let term = this.cfg.basic_blocks[block].terminator_mut();
    let TerminatorKind::Call { ref mut target, .. } = term.kind else {
        panic!("cfg_removal_fix_constraints_one_block expected Call")
    };
    *target = Some(new_block);

    emit_extra_constraints(this, new_block, *expr_id);

    this.cfg.terminate(new_block, source_info, TerminatorKind::Goto { target: new_block });
}

/// Build the MIR for the given body in "full erasure" mode (see `FullErasureCtxt`).
/// This does NOT use the query system (i.e., the results of `thir_body` and `mir_built`
/// are unaffected), and it should only be called when the full erasure context is set.
pub fn build_mir_full_erasure<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def: rustc_hir::def_id::LocalDefId,
) -> rustc_middle::mir::Body<'tcx> {
    let full_erasure =
        crate::verus::get_full_erasure_ctxt().expect("full erasure ctxt should be set");
    match crate::thir::cx::thir_body_full_erasure(tcx, def, full_erasure) {
        Err(error_reported) => super::construct_error(tcx, def, error_reported),
        Ok((thir, expr)) => match thir.body_type {
            rustc_middle::thir::BodyTy::Fn(fn_sig) => {
                super::construct_fn(tcx, def, &thir, expr, fn_sig, true)
            }
            rustc_middle::thir::BodyTy::Const(ty) | rustc_middle::thir::BodyTy::GlobalAsm(ty) => {
                super::construct_const(tcx, def, &thir, expr, ty, true)
            }
        },
    }
}

/// Ghost code never runs drop, so we skip emitting drops for ghost temporaries
/// (and for drop-and-replace assignments in ghost code). See `GhostDrops`.
pub(super) fn skip_temp_drop<'a, 'tcx>(this: &Builder<'a, 'tcx>, expr_id: ExprId) -> bool {
    match &this.verus_extra_thir {
        Some(extra_thir) => extra_thir.ghost_drops.skip_temp_drop(expr_id),
        None => false,
    }
}

/// Skip emitting drops for ghost variables.
pub(super) fn skip_var_drop<'a, 'tcx>(
    this: &Builder<'a, 'tcx>,
    var: rustc_middle::thir::LocalVarId,
) -> bool {
    match &this.verus_extra_thir {
        Some(extra_thir) => extra_thir.ghost_drops.skip_var_drop(var),
        None => false,
    }
}

/// Skip emitting the drop for a ghost parameter.
pub(super) fn skip_param_drop<'a, 'tcx>(
    this: &Builder<'a, 'tcx>,
    param: &rustc_middle::thir::Param<'tcx>,
) -> bool {
    let Some(extra_thir) = &this.verus_extra_thir else {
        return false;
    };
    if extra_thir.ghost_drops.ghost_body {
        return true;
    }
    match param.pat.as_deref().map(|p| &p.kind) {
        Some(rustc_middle::thir::PatKind::Binding { var, .. }) => {
            extra_thir.ghost_drops.skip_var_drop(*var)
        }
        _ => false,
    }
}

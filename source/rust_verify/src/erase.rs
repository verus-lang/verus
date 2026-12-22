use vir::messages::AstId;

use rustc_hir::HirId;

use crate::context::ErasureInfo;
use vir::ast::{Datatype, Fun, FunctionStub, Mode, ModeWrapperMode, Path, Place, PlaceX};
use vir::modes::ErasureModes;

use crate::verus_items::{BuiltinTypeItem, VerusItem, VerusItems, VstdItem};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::ty::TyCtxt;
use rustc_mir_build_verus::verus::{
    BodyErasure, CallErasure, LoopErasure, LoopSpecEvaluationLocation, NodeErase,
    PermissionProjection, RawDerefPermission, RawDerefPermissions, TreeErase, VarErasure,
    VerusErasureCtxt, set_callback_fn, set_verus_aware_def_ids, set_verus_erasure_ctxt,
};
use rustc_span::Span;
use std::collections::HashMap;
use std::collections::HashSet;
use std::sync::Arc;
use vir::ast::VirErr;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MiscCall {
    IntIntrinsic,
    Implies,
    RcNew,
    ArcNew,
    BoxNew,
    IdentityClone { is_method: bool },
    GhostExec,
    TrackedNew,
    TrackedExec,
    TrackedExecBorrow,
    TrackedGet,
    TrackedBorrow,
    TrackedBorrowMut,
    UseTypeInvariant,
    ClosureToFnProof(Mode),
    GhostBorrowMut,
    MutRefTracked,
    ShrRefStructWrap,
    IntrinsicDiscriminantValue,
}

/// Information about each call in the AST (each ExprKind::Call).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedCall {
    /// The call is to a spec or proof function, and should be erased
    SpecPure,
    /// The call is to a spec or proof function, but may have proof-mode arguments
    SpecAllowProofArgs,
    /// Miscellaneous
    MiscCall(MiscCall),
    /// The call is to a function, and we record the name of the function here
    /// (both unresolved and resolved), as well as the 'assume_external' flag.
    /// This is replaced by CallModes as soon as the modes are available.
    Call(Fun, Fun, bool),
    /// Path and variant of datatype constructor
    Ctor(Path, vir::ast::Ident),
    /// Path and variant of datatype constructor. Used for ExprKind::Struct nodes.
    BracesCtor(Path, vir::ast::Ident, Arc<Vec<vir::ast::Ident>>, bool),
    /// The call is to a dynamically computed function, and is exec
    NonStaticExec,
    /// The call is to a dynamically computed function, and is proof
    NonStaticProof(Arc<Vec<Mode>>),
    /// Erase the node and all subtrees completely. Suitable for ad hoc directives
    /// like `constraint_type`.
    MiscEraseAbsolutely,
    /// Loop spec (invariant, decreases, etc.). HirId is the HirId of the loop body.
    LoopSpec(HirId, LoopSpecKind),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoopSpecKind {
    Invariant,
    Decreases,
    Ensures,
    InvariantExceptBreak,
}

impl LoopSpecKind {
    /// For the given loop spec kind, at which program points is that expression "evaluated"?
    ///
    /// This is needed for the analysis to correctly determine whether the given expressions
    /// are prophetic, since propheticness depends on the locations of the expressions relative
    /// to borrows.
    ///
    /// For Invariant, our answer is an overapproximation, as the specifics of where
    /// an 'invariant' is evaluated depend on fiddly variables like loop_isolation level
    /// and whether the loop has a 'break' statement. However, the distinction only ever matters
    /// for rare cases when the condition has side-effects, so it doesn't matter very much.
    ///
    /// For soundness purposes, the only one that really matters is the 'Decreases' case
    /// (since it's the only clause which is restricted to be non-prophetic).
    /// For the other cases, they only matter for the sake of matching the documented behavior
    /// of requiring prophetic uses to be marked with 'after_borrow'.
    fn loop_spec_evaluation_location(&self) -> LoopSpecEvaluationLocation {
        match self {
            LoopSpecKind::Invariant => LoopSpecEvaluationLocation::BodyStartAndPostLoop,
            LoopSpecKind::Decreases => LoopSpecEvaluationLocation::BodyStart,
            LoopSpecKind::Ensures => LoopSpecEvaluationLocation::PostLoop,
            LoopSpecKind::InvariantExceptBreak => LoopSpecEvaluationLocation::BodyStart,
        }
    }
}

/// How to erase the given var usage
///  - var_mode: mode of the variable (as declared at its binding)
///  - mode: mode of this particular usage
///  - shadow_check: could this possibly need a shadow check?
///
/// Generally speaking, if the mode is spec, it should be erased.
/// However, spec uses of a non-spec variable may still need a shadow var.
/// (If the variable itself is spec, we don't generate any shadow var for it at all.)
///
/// The shadow_check is used to exclude cases like vars used in `old` (always non-prophetic)
/// or `after_borrow` (always prophetic, and thus its propheticness is accounted for by modes.rs).
fn mode_to_var_erase(var_mode: Mode, mode: Mode, shadow_check: bool) -> VarErasure {
    match mode {
        Mode::Spec => {
            if shadow_check && var_mode != Mode::Spec {
                VarErasure::Shadow
            } else {
                VarErasure::Erase
            }
        }
        Mode::Exec | Mode::Proof => VarErasure::Keep,
    }
}

/// Translate ResolvedCall (generated by the rust_verify HIR traversal) to CallErasure,
/// which is what the rustc_mir_build_verus fork expects.
/// REVIEW: it might simpler to skip the ResolvedCall call entirely and have the original
/// traversal generate CallErasure values.
fn resolved_call_to_call_erase(
    _span: Span,
    functions: &HashMap<Fun, FunctionStub>,
    _datatypes: &HashMap<Path, Datatype>,
    resolved_call: &ResolvedCall,
    ctor_mode: Option<Mode>,
    in_ghost: bool,
) -> Result<(CallErasure, bool), VirErr> {
    let mut call_returning_never = false;
    let call_erasure = match resolved_call {
        ResolvedCall::SpecPure => CallErasure::EraseTree(TreeErase::IncludeBasicChecks),
        ResolvedCall::SpecAllowProofArgs => CallErasure::Call(NodeErase::Erase),
        ResolvedCall::Call(ufun, rfun, assume_external) => {
            // Note: in principle, the unresolved function ufun should always be present,
            // but we currently allow external declarations of resolved trait functions
            // without a corresponding external trait declaration.
            let Some(f) = functions.get(ufun).or_else(|| functions.get(rfun)) else {
                if *assume_external {
                    let erase = CallErasure::Call(NodeErase::Keep);
                    let force_treat_as_inhabited = false;
                    return Ok((erase, force_treat_as_inhabited));
                }
                dbg!(ufun, rfun);
                panic!("internal Verus error: could not find mode declarations for function")
            };
            if f.x.outer_ret.x.mode != Mode::Spec && vir::ast_util::is_never(&f.x.outer_ret.x.typ) {
                call_returning_never = true;
            }
            if in_ghost && f.x.mode == Mode::Exec {
                // This must be an autospec, so change exec -> spec
                CallErasure::Call(NodeErase::Erase)
            } else if f.x.mode == Mode::Spec {
                CallErasure::Call(NodeErase::Erase)
            } else {
                CallErasure::Call(NodeErase::Keep)
            }
        }
        ResolvedCall::Ctor(..) | ResolvedCall::BracesCtor(..) => match ctor_mode {
            Some(Mode::Spec) => CallErasure::Call(NodeErase::Erase),
            Some(_) | None => CallErasure::Call(NodeErase::Keep),
        },
        ResolvedCall::NonStaticExec => CallErasure::keep_all(),
        ResolvedCall::NonStaticProof(_modes) => CallErasure::Call(NodeErase::Keep),
        ResolvedCall::MiscCall(misc_call) => match misc_call {
            MiscCall::IntIntrinsic => CallErasure::Call(NodeErase::Erase),

            MiscCall::GhostExec => CallErasure::Call(NodeErase::Keep),

            MiscCall::ShrRefStructWrap => CallErasure::ShrRefStructWrap,

            MiscCall::Implies
            | MiscCall::RcNew
            | MiscCall::ArcNew
            | MiscCall::BoxNew
            | MiscCall::IdentityClone { .. }
            | MiscCall::TrackedNew
            | MiscCall::TrackedExec
            | MiscCall::IntrinsicDiscriminantValue => CallErasure::keep_all(),

            MiscCall::ClosureToFnProof(_)
            | MiscCall::TrackedExecBorrow
            | MiscCall::TrackedGet
            | MiscCall::TrackedBorrow
            | MiscCall::TrackedBorrowMut
            | MiscCall::GhostBorrowMut
            | MiscCall::MutRefTracked
            | MiscCall::UseTypeInvariant => CallErasure::keep_all(),
        },
        ResolvedCall::MiscEraseAbsolutely => CallErasure::EraseTree(TreeErase::EraseAbsolutely),
        // LoopSpecs get special handling, so they are marked EraseAbsolutely to avoid
        // double-handling.
        ResolvedCall::LoopSpec(..) => CallErasure::EraseTree(TreeErase::EraseAbsolutely),
    };

    // Rust prunes the CFG when a call returns an uninhabited type. However, there are
    // a few ways that ghost calls might inadvertently cheat this.
    // Specifically, by returning spec-mode never, or returning a tracked struct
    // with a ghost field never.
    // In most cases, we force rust to treat the type as inhabited anyway.
    // The only exception is if: the function returns non-spec-mode never type.
    // This is overly conservative, as there could be other valid, tracked, actually-uninhabited
    // types. Note though that the user is always free to match on an uninhabited
    // type to prove false, rather than relying on CFG pruning.
    let force_treat_as_inhabited = in_ghost && !call_returning_never;

    Ok((call_erasure, force_treat_as_inhabited))
}

fn get_binder_hir_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    hir_id: HirId,
) -> Option<(Span, rustc_span::Ident, HirId)> {
    let rustc_hir::Node::Expr(expr) = tcx.hir_node(hir_id) else {
        return None;
    };
    let rustc_hir::ExprKind::Path(qpath) = &expr.kind else {
        return None;
    };
    let rustc_hir::QPath::Resolved(_, path) = &qpath else {
        return None;
    };
    let rustc_hir::def::Res::Local(id) = path.res else {
        return None;
    };
    Some((path.span, path.segments[0].ident, id))
}

pub(crate) fn setup_verus_ctxt_for_thir_erasure<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    datatypes: &HashMap<Path, Datatype>,
    functions: &HashMap<Fun, FunctionStub>,
    erasure_hints: &ErasureInfo,
    erasure_modes: &ErasureModes,
    local_def_id: LocalDefId,
) -> Result<(), VirErr> {
    let mut local_id_to_hir: HashMap<AstId, Vec<HirId>> = HashMap::new();
    for (hir_id, vir_id) in &erasure_hints.local_hir_vir_ids {
        if !local_id_to_hir.contains_key(vir_id) {
            local_id_to_hir.insert(*vir_id, vec![]);
        }
        if let Some(hir_id) = hir_id {
            local_id_to_hir.get_mut(vir_id).unwrap().push(*hir_id);
        }
    }
    let mut binder_id_to_hir: HashMap<AstId, Vec<HirId>> = HashMap::new();
    for (hir_id, vir_id) in &erasure_hints.binder_hir_vir_ids {
        if !binder_id_to_hir.contains_key(vir_id) {
            binder_id_to_hir.insert(*vir_id, vec![]);
        }
        if let Some(hir_id) = hir_id {
            binder_id_to_hir.get_mut(vir_id).unwrap().push(*hir_id);
        }
    }
    let mut ctor_id_to_hir: HashMap<AstId, Vec<HirId>> = HashMap::new();
    for (hir_id, vir_id) in &erasure_hints.ctor_hir_vir_ids {
        if !ctor_id_to_hir.contains_key(vir_id) {
            ctor_id_to_hir.insert(*vir_id, vec![]);
        }
        if let Some(hir_id) = hir_id {
            ctor_id_to_hir.get_mut(vir_id).unwrap().push(*hir_id);
        }
    }

    let mut locals = HashMap::<HirId, VarErasure>::new();
    for (span, (var_mode, mode)) in erasure_modes.local_modes.iter() {
        if crate::spans::from_raw_span(&span.raw_span).is_none() {
            continue;
        }
        if !local_id_to_hir.contains_key(&span.id) {
            dbg!(span);
            dbg!(mode);
            return Err(vir::messages::internal_error(
                span,
                "`setup_verus_ctxt_for_thir_erasure` failed, var lookup failed",
            ));
        }
        for hir_id in &local_id_to_hir[&span.id] {
            locals.insert(
                *hir_id,
                mode_to_var_erase(*var_mode, *mode, erasure_hints.shadow_check.contains(hir_id)),
            );
        }
    }

    let mut binders = HashMap::<HirId, VarErasure>::new();
    for (span, mode) in erasure_modes.binder_modes.iter() {
        if crate::spans::from_raw_span(&span.raw_span).is_none() {
            continue;
        }
        if !binder_id_to_hir.contains_key(&span.id) {
            dbg!(span);
            dbg!(mode);
            return Err(vir::messages::internal_error(
                span,
                "`setup_verus_ctxt_for_thir_erasure` failed, binder lookup failed",
            ));
        }
        for hir_id in &binder_id_to_hir[&span.id] {
            binders.insert(
                *hir_id,
                match mode {
                    Mode::Spec => VarErasure::Erase,
                    Mode::Exec | Mode::Proof => VarErasure::Keep,
                },
            );
        }
    }

    for span in erasure_hints.extra_erase_ast_ids.iter() {
        if crate::spans::from_raw_span(&span.raw_span).is_none() {
            continue;
        }
        if let Some(hir_ids) = local_id_to_hir.get(&span.id) {
            for hir_id in hir_ids.iter() {
                locals.insert(*hir_id, VarErasure::Erase);
            }
        }
        if let Some(hir_ids) = binder_id_to_hir.get(&span.id) {
            for hir_id in hir_ids.iter() {
                binders.insert(*hir_id, VarErasure::Erase);
            }
        }
    }

    for (hir_id, mode) in locals.iter() {
        if let Some((span, name, binder_hir_id)) = get_binder_hir_id(tcx, *hir_id) {
            if let Some(binder_mode) = binders.get(&binder_hir_id) {
                if matches!(binder_mode, VarErasure::Erase) && !matches!(mode, VarErasure::Erase) {
                    return crate::util::internal_err_span(
                        span,
                        format!(
                            "inconsistent erasure modes: var `{:}` is {mode:?} but the binder is Erase",
                            name.as_str()
                        ),
                    );
                }
            }
        }
    }

    // Collect the binders of all non-exec (i.e., spec or proof) variables.
    // Ghost code never runs drop, so the MIR builder should not emit drops for these.
    let mut no_drop_vars = HashSet::<HirId>::new();
    for (span, mode) in erasure_modes.binder_modes.iter() {
        if *mode == Mode::Exec {
            continue;
        }
        if let Some(hir_ids) = binder_id_to_hir.get(&span.id) {
            no_drop_vars.extend(hir_ids.iter().copied());
        }
    }
    for (span, (var_mode, _mode)) in erasure_modes.local_modes.iter() {
        if *var_mode == Mode::Exec {
            continue;
        }
        if let Some(hir_ids) = local_id_to_hir.get(&span.id) {
            for hir_id in hir_ids.iter() {
                if let Some((_, _, binder_hir_id)) = get_binder_hir_id(tcx, *hir_id) {
                    no_drop_vars.insert(binder_hir_id);
                }
            }
        }
    }
    no_drop_vars.extend(erasure_hints.ghost_param_binders.iter().copied());

    let mut ctor_modes = HashMap::<HirId, Mode>::new();
    for (span, mode) in erasure_modes.ctor_modes.iter() {
        if crate::spans::from_raw_span(&span.raw_span).is_none() {
            continue;
        }
        if !ctor_id_to_hir.contains_key(&span.id) {
            dbg!(span);
            dbg!(mode);
            return Err(vir::messages::internal_error(
                span,
                "`setup_verus_ctxt_for_thir_erasure` failed, ctor lookup failed",
            ));
        }
        for hir_id in &ctor_id_to_hir[&span.id] {
            ctor_modes.insert(*hir_id, *mode);
        }
    }

    let mut calls = HashMap::<HirId, (CallErasure, bool)>::new();
    let mut loop_erasure = HashMap::<HirId, LoopErasure>::new();
    for (hir_id, span_data, resolved_call, in_ghost) in &erasure_hints.resolved_calls {
        let span = span_data.span();
        let ctor_mode = ctor_modes.get(hir_id).cloned();
        let (call_erasure, force_treat_as_inhabited) = resolved_call_to_call_erase(
            span,
            &functions,
            datatypes,
            resolved_call,
            ctor_mode,
            *in_ghost,
        )?;
        let _found = calls.insert(*hir_id, (call_erasure, force_treat_as_inhabited));
        // REVIEW: we should check that that there aren't conflicting entries, but right now,
        // there are some redundant traversals
        //assert!(found.is_none());

        if let ResolvedCall::LoopSpec(loop_hir_id, loop_spec_kind) = resolved_call {
            let l =
                loop_erasure.entry(*loop_hir_id).or_insert_with(|| LoopErasure { specs: vec![] });
            l.specs.push((*hir_id, loop_spec_kind.loop_spec_evaluation_location()));
        }
    }

    let mut bodies = HashMap::<LocalDefId, BodyErasure>::new();
    for (hir_id, c) in &erasure_hints.bodies {
        bodies.insert(*hir_id, *c);
    }

    let mut local_invariant_bodies = HashMap::new();
    for l in erasure_hints.local_invariant_bodies.iter() {
        let found = local_invariant_bodies.insert(l.inner_block_hir_id, l.clone());
        assert!(found.is_none());
    }

    let mut deref_raw_id_to_hir: HashMap<AstId, Option<HirId>> = HashMap::new();
    for (hir_id, vir_id) in &erasure_hints.deref_raw_hir_vir_ids {
        deref_raw_id_to_hir.insert(*vir_id, *hir_id);
    }
    let mut raw_deref_permissions = HashMap::<HirId, Option<RawDerefPermissions>>::new();
    for (span, permission_place) in erasure_modes.deref_raw_permissions.iter() {
        let Some(hir_id) = deref_raw_id_to_hir.get(&span.id) else {
            return Err(vir::messages::error(
                span,
                "Verus Internal Error: setup_verus_ctxt_for_thir_erasure failed, raw deref lookup failed",
            ));
        };
        let Some(hir_id) = hir_id else {
            // Generated node with no corresponding source HIR node
            continue;
        };
        let perm = match permission_place {
            None => None,
            Some(permission_place) => {
                let perm =
                    permission_place_to_raw_deref_permission(*hir_id, permission_place, false);
                let deep_perm =
                    permission_place_to_raw_deref_permission(*hir_id, permission_place, true);
                let (Some(perm), Some(deep_perm)) = (perm, deep_perm) else {
                    return Err(vir::messages::error(
                        span,
                        "Verus Internal Error: setup_verus_ctxt_for_thir_erasure failed, unsupported permission place",
                    ));
                };
                Some(RawDerefPermissions { perm, deep_perm })
            }
        };
        raw_deref_permissions.insert(*hir_id, perm);
    }

    let verus_erasure_ctxt = VerusErasureCtxt {
        locals,
        binders,
        calls,
        bodies,
        loop_erasure,
        local_invariant_bodies,
        no_drop_vars: Arc::new(no_drop_vars),
        raw_deref_permissions,

        erased_ghost_value_fn_def_id: *verus_items
            .name_to_id
            .get(&VerusItem::ErasedGhostValue)
            .unwrap(),
        shadow_ghost_value_fn_def_id: *verus_items
            .name_to_id
            .get(&VerusItem::ShadowGhostValue)
            .unwrap(),
        mutable_reference_tie_fn_def_id: *verus_items
            .name_to_id
            .get(&VerusItem::MutableReferenceTie)
            .unwrap(),
        shared_reference_tie_fn_def_id: *verus_items
            .name_to_id
            .get(&VerusItem::SharedReferenceTie)
            .unwrap(),
        tracked_struct_def_id: *verus_items
            .name_to_id
            .get(&VerusItem::BuiltinType(BuiltinTypeItem::Tracked))
            .unwrap(),
        points_to_struct_def_id: verus_items
            .name_to_id
            .get(&VerusItem::Vstd(
                VstdItem::PointsTo,
                Some(Arc::new("raw_ptr::PointsTo".to_owned())),
            ))
            .copied(),
        points_to_borrow_fn_def_id: verus_items
            .name_to_id
            .get(&VerusItem::Vstd(
                VstdItem::PointsToBorrow,
                Some(Arc::new("raw_ptr::PointsTo::borrow".to_owned())),
            ))
            .copied(),
        points_to_borrow_mut_fn_def_id: verus_items
            .name_to_id
            .get(&VerusItem::Vstd(
                VstdItem::PointsToBorrowMut,
                Some(Arc::new("raw_ptr::PointsTo::borrow_mut".to_owned())),
            ))
            .copied(),
        two_phase_mutable_reference_tie_fn_def_id: *verus_items
            .name_to_id
            .get(&VerusItem::TwoPhaseMutableReferenceTie)
            .unwrap(),
        get_first_fn_def_id: *verus_items.name_to_id.get(&VerusItem::GetFirst).unwrap(),
    };
    set_verus_erasure_ctxt(local_def_id, Arc::new(verus_erasure_ctxt));

    Ok(())
}

/// Set all IDs in this tree to VarErasure::Erase. Useful if a VIR node gets dropped
/// before it reaches mode-checking.
pub(crate) fn mark_tree_for_erasure<'tcx>(
    bctx: &crate::context::BodyCtxt<'tcx>,
    expr: &vir::ast::Expr,
) {
    vir::ast_visitor::ast_visitor_check::<(), _, _, _, _, _, _>(
        expr,
        &mut (),
        &mut |_, _scope_map, expr: &vir::ast::Expr| {
            bctx.erasure_info.borrow_mut().extra_erase_ast_ids.push(expr.span.clone());
            Ok(())
        },
        &mut |_, _scope_map, stmt| {
            bctx.erasure_info.borrow_mut().extra_erase_ast_ids.push(stmt.span.clone());
            Ok(())
        },
        &mut |_, _scope_map, pattern: &vir::ast::Pattern| {
            bctx.erasure_info.borrow_mut().extra_erase_ast_ids.push(pattern.span.clone());
            Ok(())
        },
        &mut |_, _scope_map, _typ, _span| Ok(()),
        &mut |_, _scope_map, place| {
            bctx.erasure_info.borrow_mut().extra_erase_ast_ids.push(place.span.clone());
            Ok(())
        },
    )
    .unwrap();
}

pub(crate) fn setup_verus_aware_ids(
    crate_items: &crate::external::CrateItems,
) -> Arc<HashSet<LocalDefId>> {
    // Requirements:
    //  - If a function requires Verus-erasure, then it MUST be in the set
    //  - If a function has special properties (e.g., being const), that may cause Rust
    //    to run mir_borrowck on it before Verus mode-checking, then it MUST NOT be in the set.
    // For anything else: it doesn't matter.
    //
    // Since most consts are marked external, we can just use the VerusAware set for this.
    // We carve out exceptions for some special directives.

    let mut s = HashSet::<LocalDefId>::new();
    for item in crate_items.items.iter() {
        match item.verif {
            crate::external::VerifOrExternal::VerusAware {
                module_path: _,
                const_directive,
                external_body: _,
                external_fn_specification: _,
            } => {
                if !const_directive {
                    s.insert(item.id.owner_id().def_id);
                }
            }
            crate::external::VerifOrExternal::External { .. } => {}
        }
    }
    let verus_aware_ids = Arc::new(s);
    set_verus_aware_def_ids(verus_aware_ids.clone());
    set_callback_fn(prepare_local_def_id);
    verus_aware_ids
}

/// Check that every "verus-aware" definition is recorded in the
/// `def_id_to_fun_name_for_erasure` map, either:
///  - By the `Fun` whose mode-checking results are used as input to erasure
///  - As `None`, indicating the item doesn't need erasure
///    (e.g., because it's some special synthetic item)
/// This makes sure we properly categorize every item and prevents panicking
/// in `prepare_local_def_id`.
pub(crate) fn check_verus_aware_ids<'tcx>(
    tcx: TyCtxt<'tcx>,
    span: &vir::messages::Span,
    verus_aware_ids: Arc<HashSet<LocalDefId>>,
    def_id_to_fun_name_for_erasure: &HashMap<DefId, Option<Fun>>,
) -> Result<(), VirErr> {
    for id in verus_aware_ids.iter() {
        let has_body = tcx.hir_node_by_def_id(*id).associated_body().is_some();
        if has_body && !def_id_to_fun_name_for_erasure.contains_key(&(*id).into()) {
            vir::internal_err!(
                span.clone(),
                format!("erasure setup not properly handled for {:?}", id)
            )
        }
    }
    Ok(())
}

/// This is called when thir_body is called on the given item or some closure within it.
/// (The given `LocalDefId` should be the top-level function.)
///
/// This function queries for the mode-checking results and sets up the VerusErasureCtxt
/// for the item. If the mode-checking results are unavailable, we return an error so that
/// `thir_body` will return an error, which in turn prevents all downstream checks.
pub(crate) fn prepare_local_def_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
) -> Result<(), rustc_errors::ErrorGuaranteed> {
    let Some(query) = crate::query::get_global_query(tcx) else {
        panic!(
            "Internal Verus Error: The thir_body query is running for item {:?}, but the Verus `Query` system has not been initialized. Please file a github issue for this error and consider using `--no-lifetime` as a temporary measure to work around the issue.",
            local_def_id
        );
    };

    #[allow(deprecated)]
    let map_query_err = |_err: crate::query::QueryError| {
        rustc_errors::ErrorGuaranteed::unchecked_error_guaranteed()
    };

    let pre_crate = query.get_pre_crate().map_err(map_query_err)?;
    let datatypes = query.get_datatypes_map().map_err(map_query_err)?;
    let functions = query.get_all_function_stubs().map_err(map_query_err)?;
    let Some((erasure_info, erasure_modes)) =
        query.get_erasure_modes_for_def_id(local_def_id.into()).map_err(map_query_err)?
    else {
        return Ok(());
    };

    let ctxt = &pre_crate.ctxt;

    let e = setup_verus_ctxt_for_thir_erasure(
        tcx,
        &ctxt.verus_items,
        &datatypes,
        &functions,
        &erasure_info,
        &erasure_modes,
        local_def_id,
    );
    match e {
        Ok(()) => Ok(()),
        Err(vir_err) => Err(map_query_err(query.emit_error(vir_err))),
    }
}

/// Does a call to the given verus item mark the boundary between non-ghost code and ghost code?
/// Such a call (along with its arguments) is ghost code, and it is erased in full-erasure mode.
/// (See `GhostDetectionCtxt` in identify_ghost_code and `FullErasureCtxt` in
/// rustc_mir_build/verus.rs.)
///
/// Other verus items (e.g., `Ghost::view` or `spec_add`) only appear inside ghost code anyway,
/// so they are not needed to identify ghost code.
/// None of these items may be callable with method-call syntax
/// (the rustc_hir_typeck fork checks this).
fn full_erasure_erases_call(verus_item: &VerusItem) -> bool {
    use crate::verus_items::CompilableOprItem;
    match verus_item {
        VerusItem::Spec(_) | VerusItem::Assert(_) | VerusItem::Directive(_) => true,

        // These get replaced by `Ghost::assume_new()` or `Tracked::assume_new()`
        // (they are used for `Ghost(...)` and `Tracked(...)` in non-ghost code)
        VerusItem::CompilableOpr(CompilableOprItem::GhostExec | CompilableOprItem::TrackedExec) => {
            true
        }

        // These only take and return tracked values; the exec code of an invariant block
        // or atomic update block appears between the begin and end calls, not inside them.
        // (In the compiled program, these calls are removed by `cfg(verus_keep_ghost_body)`.)
        VerusItem::OpenInvariantBlock(_) | VerusItem::OpenAtomicUpdate(_) => true,

        _ => false,
    }
}

/// Is the given verus item a "pure spec" function (see `pure_spec_fns` in `GhostDetectionCtxt`)?
/// These are the functions whose calls are recorded with `record_spec_fn_pure_args_only`
/// or `record_loop_spec` in fn_call_to_vir.rs.
fn is_pure_spec_fn(verus_item: &VerusItem) -> bool {
    use crate::verus_items::{ExprItem, SpecItem};
    match verus_item {
        // `atomically` contains the exec code of an atomic function call
        VerusItem::Spec(SpecItem::Atomically) => false,
        VerusItem::Spec(_)
        | VerusItem::Quant(_)
        | VerusItem::Directive(_)
        | VerusItem::Assert(_)
        | VerusItem::HasResolved
        | VerusItem::HasResolvedUnsized => true,
        VerusItem::Expr(
            ExprItem::Choose
            | ExprItem::ChooseTuple
            | ExprItem::Old
            | ExprItem::ForcePureAndNonProphetic
            | ExprItem::ClosureToFnSpec,
        ) => true,
        _ => false,
    }
}

/// Do the given attributes (on an expression, let statement, or item) mark ghost code?
/// (This is used for full erasure.)
fn full_erasure_is_ghost_attrs(attrs: &[rustc_hir::Attribute]) -> bool {
    use crate::attributes::{Attr, GhostBlockAttr};
    crate::attributes::parse_attrs_opt(attrs, None).iter().any(|attr| match attr {
        Attr::GhostBlock(GhostBlockAttr::Proof | GhostBlockAttr::Tracked) => true,
        Attr::Mode(Mode::Spec | Mode::Proof) => true,
        Attr::InferMode => true,
        Attr::UnwrapParameter => true,
        _ => false,
    })
}

/// For a ghost `let` statement (see `full_erasure_is_ghost_attrs`), the mode of the variables
/// it declares, if the attributes determine it.
fn ghost_let_var_mode(attrs: &[rustc_hir::Attribute]) -> Option<identify_ghost_code::GhostVarMode> {
    use crate::attributes::Attr;
    use identify_ghost_code::GhostVarMode;
    let attrs = crate::attributes::parse_attrs_opt(attrs, None);
    if attrs.iter().any(|attr| matches!(attr, Attr::Mode(Mode::Spec))) {
        Some(GhostVarMode::Spec)
    } else if attrs.iter().any(|attr| matches!(attr, Attr::Mode(Mode::Proof))) {
        Some(GhostVarMode::Proof)
    } else if attrs.iter().any(|attr| matches!(attr, Attr::InferMode)) {
        // `infer_mode` is used for the variables of `let tracked` in exec code
        Some(GhostVarMode::Proof)
    } else {
        // e.g., `header_unwrap_parameter`, which is used for both `Ghost(x)` and `Tracked(x)`
        None
    }
}

/// Set up the information needed for full erasure, which is used for const evaluation.
/// This needs to happen before rustc type-checking.
pub(crate) fn setup_full_erasure_ctxt<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    verus_items: &VerusItems,
) {
    use crate::verus_items::{BuiltinFunctionItem, BuiltinTypeItem};

    let ghost = verus_items.name_to_id.get(&VerusItem::BuiltinType(BuiltinTypeItem::Ghost));
    let tracked = verus_items.name_to_id.get(&VerusItem::BuiltinType(BuiltinTypeItem::Tracked));
    let (Some(ghost), Some(tracked)) = (ghost, tracked) else {
        // No verus_builtin crate, so there's no ghost code to erase
        return;
    };
    let find_assume_new = |adt_def_id: rustc_span::def_id::DefId| {
        tcx.inherent_impls(adt_def_id)
            .iter()
            .flat_map(|impl_def_id| tcx.associated_item_def_ids(*impl_def_id).iter())
            .find(|def_id| tcx.item_name(**def_id).as_str() == "assume_new")
            .copied()
            .expect("assume_new function for Ghost/Tracked")
    };

    let erase_call_fns = verus_items
        .id_to_name
        .iter()
        .filter(|(_, verus_item)| full_erasure_erases_call(verus_item))
        .map(|(def_id, _)| *def_id)
        .collect();
    let ghost_stmt_fns = verus_items
        .id_to_name
        .iter()
        .filter(|(_, verus_item)| {
            matches!(verus_item, VerusItem::OpenInvariantBlock(_) | VerusItem::OpenAtomicUpdate(_))
        })
        .map(|(def_id, _)| *def_id)
        .collect();
    let pure_spec_fns = verus_items
        .id_to_name
        .iter()
        .filter(|(_, verus_item)| is_pure_spec_fn(verus_item))
        .map(|(def_id, _)| *def_id)
        .collect();
    let no_shadow_check_fns = verus_items
        .id_to_name
        .iter()
        .filter(|(_, verus_item)| {
            use crate::verus_items::ExprItem;
            // (see `shadow_check` in rust_to_vir_expr.rs)
            matches!(
                verus_item,
                VerusItem::Expr(ExprItem::Old)
                    | VerusItem::AfterBorrow
                    | VerusItem::HasResolved
                    | VerusItem::HasResolvedUnsized
            )
        })
        .map(|(def_id, _)| *def_id)
        .collect();
    let proof_with_callee_fn_def_id = verus_items
        .name_to_id
        .get(&VerusItem::BuiltinFunction(BuiltinFunctionItem::ProofWithCallee))
        .copied()
        .expect("proof_with_callee function");

    let ghost_detection = identify_ghost_code::GhostDetectionCtxt {
        erase_call_fns,
        ghost_stmt_fns,
        pure_spec_fns,
        no_shadow_check_fns,
        ghost_struct_def_id: *ghost,
        tracked_struct_def_id: *tracked,
        ghost_assume_new_fn_def_id: find_assume_new(*ghost),
        tracked_assume_new_fn_def_id: find_assume_new(*tracked),
        is_ghost_attrs: full_erasure_is_ghost_attrs,
        ghost_var_mode: ghost_let_var_mode,
        is_ghost_determined_type_attrs: |attrs| {
            crate::attributes::parse_attrs_opt(attrs, None)
                .contains(&crate::attributes::Attr::GhostDeterminedType)
        },
    };
    let ghost_detection = Arc::new(ghost_detection);
    // Used by the rustc_hir_typeck fork (to delay type-checking ghost code)
    // and by the rustc_mir_build fork
    identify_ghost_code::set_ghost_detection_ctxt(ghost_detection.clone());
    rustc_mir_build_verus::verus::set_full_erasure_ctxt(Arc::new(
        rustc_mir_build_verus::verus::FullErasureCtxt {
            ghost_detection,
            proof_with_callee_fn_def_id,
        },
    ));
}

/// Convert the VIR permission place for a raw deref into the form needed by the THIR builder.
/// `deref_hir_id` is the HirId of the deref expression; the permission variable is
/// declared in the same HIR owner.
///
/// If `deep` is false, the result stops at the `PointsTo` or at the outermost
/// `Tracked` wrapper, if any (since we can't project through it in a Rust place;
/// we would need to call Verus's provided builtin methods, but this wouldn't add
/// any precision to the analysis, so there's no point).
/// If `deep` is true, the result always projects all the way down to the `T`
/// in `PointsTo<T>` (going through any `Tracked` wrappers).
fn permission_place_to_raw_deref_permission(
    deref_hir_id: HirId,
    place: &Place,
    deep: bool,
) -> Option<RawDerefPermission> {
    let place = if deep { place.clone() } else { cutoff_at_tracked_unwrap(place, place)? };
    let mut perm = permission_place_to_raw_deref_permission_rec(deref_hir_id, &place, deep)?;
    // The permission itself (a PointsTo) may be behind implicit dereferences
    push_implicit_derefs(&place.typ, &mut perm.projections)?;
    if deep {
        perm.projections.push(PermissionProjection::DerefPointsTo);
    }
    Some(perm)
}

fn cutoff_at_tracked_unwrap(place: &Place, res: &Place) -> Option<Place> {
    use vir::ast::PlaceX;
    match &place.x {
        PlaceX::Local(_) => Some(res.clone()),
        PlaceX::DerefMut(p) => cutoff_at_tracked_unwrap(p, res),
        PlaceX::Field(_opr, p) => cutoff_at_tracked_unwrap(p, res),
        PlaceX::ModeUnwrap(p, ModeWrapperMode::Proof) => cutoff_at_tracked_unwrap(p, p),
        PlaceX::Temporary(..)
        | PlaceX::ModeUnwrap(_, ModeWrapperMode::Spec)
        | PlaceX::WithExpr(..)
        | PlaceX::Index(..)
        | PlaceX::UserDefinedTypInvariantObligation(..)
        | PlaceX::DerefRaw(..) => None,
    }
}

/// Returns the projections for the given place, not including any implicit
/// dereferences applied on top of it.
fn permission_place_to_raw_deref_permission_rec(
    deref_hir_id: HirId,
    place: &Place,
    deep: bool,
) -> Option<RawDerefPermission> {
    use vir::ast::VarIdentDisambiguate;
    match &place.x {
        PlaceX::Local(x) => {
            let VarIdentDisambiguate::RustcId(local_id) = x.1 else {
                return None;
            };
            let local = HirId {
                owner: deref_hir_id.owner,
                local_id: rustc_hir::ItemLocalId::from_usize(local_id),
            };
            Some(RawDerefPermission { local, projections: vec![] })
        }
        PlaceX::DerefMut(p) => {
            let mut perm = permission_place_to_raw_deref_permission_rec(deref_hir_id, p, deep)?;
            push_implicit_derefs(&p.typ, &mut perm.projections)?;
            perm.projections.push(PermissionProjection::DerefMut);
            Some(perm)
        }
        PlaceX::ModeUnwrap(p, ModeWrapperMode::Proof) if deep => {
            let mut perm = permission_place_to_raw_deref_permission_rec(deref_hir_id, p, deep)?;
            push_implicit_derefs(&p.typ, &mut perm.projections)?;
            perm.projections.push(PermissionProjection::DerefTracked);
            Some(perm)
        }
        PlaceX::Field(opr, p) => {
            let mut perm = permission_place_to_raw_deref_permission_rec(deref_hir_id, p, deep)?;
            push_implicit_derefs(&p.typ, &mut perm.projections)?;
            perm.projections.push(PermissionProjection::Field {
                variant: (*opr.variant).clone(),
                field: (*opr.field).clone(),
            });
            Some(perm)
        }
        PlaceX::Temporary(..)
        | PlaceX::ModeUnwrap(..)
        | PlaceX::WithExpr(..)
        | PlaceX::Index(..)
        | PlaceX::UserDefinedTypInvariantObligation(..)
        | PlaceX::DerefRaw(..) => None,
    }
}

/// Box and shared-reference dereferences are implicit in VIR places
/// (see the documentation on `vir::ast::Place`), so we need to recover them from the type
/// of the place they are applied to.
fn push_implicit_derefs(
    typ: &vir::ast::Typ,
    projections: &mut Vec<PermissionProjection>,
) -> Option<()> {
    use vir::ast::{TypDecoration, TypX};
    let mut typ = typ;
    loop {
        match &**typ {
            TypX::Decorate(TypDecoration::Ref, _, t) => {
                projections.push(PermissionProjection::DerefShared);
                typ = t;
            }
            TypX::Decorate(TypDecoration::Box, _, t) => {
                projections.push(PermissionProjection::DerefBox);
                typ = t;
            }
            _ => {
                return Some(());
            }
        }
    }
}

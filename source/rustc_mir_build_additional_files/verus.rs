use crate::rustc_index::Idx;
use crate::thir::cx::ThirBuildCx;
// use crate::thir::pattern::pat_from_hir;
use hir::HirId;
use identify_ghost_code::{GhostDetectionCtxt, SpecCapture, SpecCaptureProjection, expr_callee};
use rustc_errors::ErrorGuaranteed;
use rustc_hir as hir;
use rustc_hir::QPath;
use rustc_hir::def::Res;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::hir::place::{Place, PlaceBase, Projection, ProjectionKind};
use rustc_middle::middle::region;
use rustc_middle::thir::{
    AdtExprBase, Arm, ArmId, Block, BlockSafety, Expr, ExprId, ExprKind, LocalVarId, Pat, PatKind,
    Stmt, StmtId, StmtKind,
};
use rustc_middle::ty;
use rustc_middle::ty::{
    Binder, BoundRegion, BoundRegionKind, BoundVar, BoundVarIndexKind, BoundVariableKind,
    FnSigKind, GenericArg, Mutability, Ty, TyCtxt, TyKind, TypeSuperFoldable,
    adjustment::DerefAdjustKind,
};
use rustc_middle::ty::{TypeFoldable, TypeFolder, Unnormalized};
use rustc_span::Span;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, RwLock};

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum VarErasure {
    /// Erase this var binding or var use.
    Erase,
    /// Keep this var binding or var use.
    Keep,
    /// Replace this var use with a use of the shadow var.
    /// (See verus_time_travel_prevention.rs)
    Shadow,
}

/// Do we erase a given node (no bearing on whether we erase its subexpressions)
/// When we erase a node `call(x1, x2)` but not the subexpressions x1, x2, it will look like:
/// { x1; x2; arbitrary_ghost_value() }
#[derive(Debug, PartialEq, Eq, Clone)]
pub enum NodeErase {
    Erase,
    Keep,
}

#[derive(Debug, PartialEq, Eq, Clone)]
pub enum TreeErase {
    /// Check match exhaustiveness and emit shadow vars if necessary.
    /// Suitable for pure spec expressions with no side effects (e.g., assert).
    IncludeBasicChecks,
    /// Erase the tree entirely.
    EraseAbsolutely,
}

#[derive(Debug, PartialEq, Eq, Clone)]
pub enum CallErasure {
    /// Erase the call and ALL subexpressions. This can only be used when the node is guaranteed
    /// to have no proof code in the subtree (e.g., consired 'pure' by modes.rs)
    EraseTree(TreeErase),
    Call(NodeErase),
    /// Lower to a call whose signature relates the input to the selected field,
    /// including its lifetimes.
    ShrRefStructWrap,
}

/// Information for a body (function or closure).
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct BodyErasure {
    pub erase_body: bool,
    pub ret_spec: bool,
    /// If erase_body, erase with TreeErase::EraseAbsolutely rather than IncludeBasicChecks
    /// (used for bodies that rust_verify does not translate, and so has no var erasure info for)
    pub erase_absolutely: bool,
}

/// Set of program locations relative to a Loop expressions.
/// For a loop, if we mark the two points A and B: `loop { A; body }; B`
/// then: A = BodyStart and B = PostLoop
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum LoopSpecEvaluationLocation {
    BodyStart,
    PostLoop,
    BodyStartAndPostLoop,
}

/// Information for a loop.
#[derive(Debug, Clone)]
pub struct LoopErasure {
    pub specs: Vec<(HirId, LoopSpecEvaluationLocation)>,
}

/// Information about a LocalInvariant open block
#[derive(Debug, Clone)]
pub struct LocalInvariantBody {
    pub inner_block_hir_id: HirId,
    pub span: rustc_span::Span,
    pub guard_var: LocalVarId,
}

/// A projection in a permission place (see `RawDerefPermission`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PermissionProjection {
    /// Dereference a mutable reference
    DerefMut,
    /// Dereference a shared reference
    DerefShared,
    /// Dereference a Box
    DerefBox,
    /// Field of a struct or enum variant (looked up by name)
    Field { variant: String, field: String },
    /// `Tracked<T> -> T` (not a place projection in Rust; the MIR builder emits a call
    /// to `Deref::deref` or `DerefMut::deref_mut`)
    DerefTracked,
    /// `PointsTo<T> -> T` (not a place projection in Rust; the MIR builder emits a call
    /// to `PointsTo::borrow` or `PointsTo::borrow_mut`)
    DerefPointsTo,
}

impl PermissionProjection {
    /// Can this projection be expressed as a Rust place projection?
    pub fn is_place_projection(&self) -> bool {
        match self {
            PermissionProjection::DerefMut
            | PermissionProjection::DerefShared
            | PermissionProjection::DerefBox
            | PermissionProjection::Field { .. } => true,
            PermissionProjection::DerefTracked | PermissionProjection::DerefPointsTo => false,
        }
    }
}

/// The permission place to use for a given raw pointer dereference, e.g., `perm`,
/// `(*perm_ref)`, or `perm_opt.Some.0`.
/// Unlike in VIR, all dereferences are explicit (including Box and shared references).
#[derive(Debug, Clone)]
pub struct RawDerefPermission {
    /// HirId of the binder of the permission variable
    pub local: HirId,
    pub projections: Vec<PermissionProjection>,
}

/// The permission to use for a given raw pointer dereference, in two forms.
#[derive(Debug, Clone)]
pub struct RawDerefPermissions {
    /// Projects to the `PointsTo<T>` (or the `Tracked` it's contained in, if any);
    /// this is a Rust place. Used when we only need to borrow the permission.
    pub perm: RawDerefPermission,
    /// Projects all the way to the `T`; for use when the raw pointer dereference is the
    /// outermost one in a place (see verus_raw_ptrs.rs).
    /// `perm.projections` is always a prefix of `deep_perm.projections`.
    pub deep_perm: RawDerefPermission,
}

/// Global context with all information across the krate.
/// This is created after mode-checking and passed here via the VERUS_ERASURE_CTXT global.
#[derive(Debug)]
pub struct VerusErasureCtxt {
    /// For a given var use, should we erase it?
    pub locals: HashMap<HirId, VarErasure>,

    /// For a given binder (from a pattern), should we erase it?
    pub binders: HashMap<HirId, VarErasure>,

    /// For a call, how do we handle it?
    /// This includes struct constructors as well. The "args" go in source order,
    /// i.e., same order as the fields on the Struct node.
    /// If there's a '..struct_tail' in the ctor, it's the last argument.
    /// The bool indicates if we should force the return type to be treated as inhabited.
    pub calls: HashMap<HirId, (CallErasure, bool)>,

    /// Loop headers require special handling. This maps every loop expression to
    /// a list of all its headers. (Note: the headers themselves should be marked
    /// EraseAbsolutely so they don't end up being double-handled.)
    pub loop_erasure: HashMap<HirId, LoopErasure>,

    pub bodies: HashMap<LocalDefId, BodyErasure>,

    pub local_invariant_bodies: HashMap<HirId, LocalInvariantBody>,

    /// Binders of variables that are not exec (i.e., spec or proof).
    /// The MIR builder does not emit drops for these.
    pub no_drop_vars: Arc<HashSet<HirId>>,
    /// For each raw pointer dereference (HirId of the Unary Deref expression)
    /// the permission to use, or None if there is no permission. (See verus_raw_ptrs.rs)
    /// Every raw pointer dereference in Verus-aware code should be in this map.
    pub raw_deref_permissions: HashMap<HirId, Option<RawDerefPermissions>>,

    /// Some DefIds from builtin that we'll need to handle directly
    pub erased_ghost_value_fn_def_id: DefId,
    pub shadow_ghost_value_fn_def_id: DefId,
    pub mutable_reference_tie_fn_def_id: DefId,
    pub shared_reference_tie_fn_def_id: DefId,
    pub tracked_struct_def_id: DefId,
    /// `vstd::raw_ptr::PointsTo` and its `borrow` and `borrow_mut` functions
    /// (None if vstd is not available)
    pub points_to_struct_def_id: Option<DefId>,
    pub points_to_borrow_fn_def_id: Option<DefId>,
    pub points_to_borrow_mut_fn_def_id: Option<DefId>,
    pub two_phase_mutable_reference_tie_fn_def_id: DefId,
    pub get_first_fn_def_id: DefId,
}

// TODO: we can simplify some of this; e.g., return the VerusErasureCtxt through
// the SetupCallbackFn rather than having it go through another global

pub type SetupCallbackFn = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> Result<(), ErrorGuaranteed>;
static SETUP_CALLBACK: RwLock<Option<SetupCallbackFn>> = RwLock::new(None);

/// Information needed for "full erasure" mode.
///
/// Normal erasure (driven by the VerusErasureCtxt) is used for lifetime checking: it erases
/// spec code but keeps proof code, and it relies on the results of Verus's mode checking.
///
/// Full erasure, by contrast, erases ALL ghost code (both spec and proof), leaving only exec code.
/// It's used to build the MIR that rustc's const evaluation runs, which may happen during
/// rustc's type-checking (i.e., before Verus's mode checking). Therefore, full erasure
/// identifies ghost code purely syntactically, via a fixed set of functions (e.g., `assert`,
/// `requires`) and attributes (e.g., the attribute on a `proof { ... }` block or on a ghost
/// variable declaration).
///
/// Specifically:
///  - A call to any function in `erase_call_fns` is erased, along with all its arguments.
///  - Any expression with ghost attributes (e.g., a proof block) is erased.
///  - Any `let` statement with ghost attributes has its initializer erased.
///  - Any function or const with ghost attributes (e.g., spec mode) has its entire body erased.
///  - A call `proof_with_callee(verified, compiled)`, generated by `proof_with!`, is replaced
///    by `compiled`, the call that the compiled program makes, with any ghost outputs of
///    `verified` erased (see `full_erasure_proof_with_callee`).
///
/// An erased expression is replaced by `()` if it has unit type,
/// by `Ghost::assume_new()` or `Tracked::assume_new()` if it has `Ghost` or `Tracked` type,
/// and by `core::mem::zeroed()` otherwise (which should only happen for erroneous code,
/// for bodies that are erased entirely, and for the tuple of `Ghost`/`Tracked` outputs
/// of a `proof_with_callee` call, which is zero-sized).
///
/// The ghost code criteria are described by the `GhostDetectionCtxt` (in identify_ghost_code),
/// which is also used by normal erasure to avoid emitting drops for ghost code (see `GhostDrops`).
pub struct FullErasureCtxt {
    pub ghost_detection: Arc<GhostDetectionCtxt>,
    pub proof_with_callee_fn_def_id: DefId,
}

/// Used to communicate the FullErasureCtxt. This needs to be set before rustc's type-checking.
static VERUS_FULL_ERASURE_CTXT: RwLock<Option<Arc<FullErasureCtxt>>> = RwLock::new(None);

pub fn set_full_erasure_ctxt(full_erasure_ctxt: Arc<FullErasureCtxt>) {
    let v: &mut Option<Arc<FullErasureCtxt>> = &mut VERUS_FULL_ERASURE_CTXT.write().unwrap();
    if v.is_some() {
        panic!("VERUS_FULL_ERASURE_CTXT has already been set");
    }
    *v = Some(full_erasure_ctxt);
}

pub fn get_full_erasure_ctxt() -> Option<Arc<FullErasureCtxt>> {
    VERUS_FULL_ERASURE_CTXT.read().unwrap().clone()
}

/// Used to communicate the set of LocalDefIds that may require erasure.
static VERUS_AWARE_DEF_IDS: RwLock<Option<Arc<HashSet<LocalDefId>>>> = RwLock::new(None);

/// Used to communicate the VerusErasureCtxt
static VERUS_ERASURE_CTXT: RwLock<Option<HashMap<LocalDefId, Arc<VerusErasureCtxt>>>> =
    RwLock::new(None);

/// Used to store the ExtraThir so MIR lowering can pick it up
static EXTRA_THIR: RwLock<Option<HashMap<LocalDefId, Arc<ExtraThir>>>> = RwLock::new(None);

pub fn set_callback_fn(f: SetupCallbackFn) {
    let v: &mut Option<SetupCallbackFn> = &mut SETUP_CALLBACK.write().unwrap();
    if v.is_some() {
        panic!("SETUP_CALLBACK has already been set");
    }
    *v = Some(f);
}

pub fn invoke_callback_fn<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
) -> Result<(), ErrorGuaranteed> {
    let v: &Option<SetupCallbackFn> = &SETUP_CALLBACK.write().unwrap();
    if let Some(f) = v {
        f(tcx, local_def_id)
    } else {
        panic!("invoke_callback_fn: SetupCallbackFn has not been set");
    }
}

pub fn set_verus_aware_def_ids(ids: Arc<HashSet<LocalDefId>>) {
    let v: &mut Option<Arc<HashSet<LocalDefId>>> = &mut VERUS_AWARE_DEF_IDS.write().unwrap();
    if v.is_some() {
        panic!("VERUS_AWARE_DEF_IDS has already been set");
    }
    *v = Some(ids);
}

pub fn set_verus_erasure_ctxt(local_def_id: LocalDefId, erasure_ctxt: Arc<VerusErasureCtxt>) {
    let v: &mut Option<_> = &mut VERUS_ERASURE_CTXT.write().unwrap();
    let map = v.get_or_insert_with(|| HashMap::new());
    match map.entry(local_def_id) {
        std::collections::hash_map::Entry::Occupied(_) => {
            panic!("VERUS_ERASURE_CTXT has already been set");
        }
        std::collections::hash_map::Entry::Vacant(entry) => {
            entry.insert(erasure_ctxt);
        }
    }
}

pub(crate) fn get_verus_erasure_ctxt_option(
    local_def_id: LocalDefId,
) -> Option<Arc<VerusErasureCtxt>> {
    match &*VERUS_ERASURE_CTXT.read().unwrap() {
        Some(m) => m.get(&local_def_id).cloned(),
        None => None,
    }
}

pub(crate) fn get_extra_thir(local_def_id: LocalDefId) -> Option<Arc<ExtraThir>> {
    let opt_map: &Option<HashMap<LocalDefId, Arc<ExtraThir>>> = &EXTRA_THIR.read().unwrap();
    match opt_map {
        Some(map) => map.get(&local_def_id).cloned(),
        None => None,
    }
}

/// Our erasure scheme will fail if this query runs too early, before we initialize the
/// VerusErasureCtxt. However, there are some items where this happens
/// intentionally (e.g., for consts, which may be evaluated during type-checking).
///
/// rust_verify needs to follow the scheme:
///
///  1. Compute the set of LocalDefIds that require erasure, and initialize the VERUS_AWARE_DEF_IDS
///  2. Run hir_typeck, compute mode info
///  3. initialize the VERUS_ERASURE_CTXT
///  4. Run lifetime checking
///
/// As a result, thir_body is able to sanity check we're in a consistent state.
/// If the VERUS_ERASURE_CTXT hasn't been initialized yet, we check that the given
/// item is one that doesn't need it.
pub(crate) fn ensure_verus_ctxt_available<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
) -> Result<(), ErrorGuaranteed> {
    let fn_local_def_id = enclosing_fn_local_def_id(tcx, local_def_id);
    if get_verus_erasure_ctxt_option(fn_local_def_id).is_none() {
        match VERUS_AWARE_DEF_IDS.read().unwrap().clone() {
            Some(m) => {
                if m.contains(&fn_local_def_id) {
                    invoke_callback_fn(tcx, fn_local_def_id)?;
                    /*panic!(
                        "Internal Verus Error: The thir_body query is running for item {:?} which may require erasure, but the VerusErasureCtxt has not been initialized. Please file a github issue for this error and consider using `--no-lifetime` as a temperary measure to work around the issue.",
                        fn_local_def_id
                    );*/
                }
            }
            None => {
                panic!(
                    "Internal Verus Error: The thir_body query is running for item {:?}, but the VerusAwareDefIds map has not been initialized. Please file a github issue for this error and consider using `--no-lifetime` as a temporary measure to work around the issue.",
                    fn_local_def_id
                );
            }
        }
    }
    Ok(())
}

/// Extra information we'd like to add to THIR so that the MIR builder also has access to it
pub(crate) struct ExtraThir {
    /// Maps ExprId (Call node or a Loop) -> LocalInvariant bodies it is contained in
    pub local_invs_for_node: HashMap<ExprId, Vec<LocalInvariantBody>>,
    /// Treat this call as having an inhabited return type (i.e., don't prune the CFG)
    pub force_treat_inhabited: HashSet<ExprId>,
    /// Drop elision for ghost code (see `GhostDrops`)
    pub ghost_drops: GhostDrops,
    /// Maps the pointer operand `p` of a raw pointer dereference `*p` to a
    /// place expression for its permission, or None if there is no permission.
    /// (See verus_raw_ptrs.rs)
    /// If `check_raw_deref_permissions` is set, every raw pointer dereference should
    /// be in this map.
    pub raw_deref_permissions: HashMap<ExprId, Option<crate::verus_raw_ptrs::PermExprs>>,
    /// Should the MIR builder emit borrows of raw pointer permissions?
    /// (True for Verus-aware bodies.)
    pub check_raw_deref_permissions: bool,
    /// Maps the pointer operand `p` of a raw pointer dereference `*p` to how its permission
    /// is used, in the case that `*p` is the outermost raw dereference of a place and the
    /// usage is something other than a read. (See verus_raw_ptrs.rs)
    pub raw_deref_outer_usage: HashMap<ExprId, crate::verus_raw_ptrs::PermUsage>,
}

/// Ghost code never runs drop, so the MIR builder should not emit drops for
/// ghost variables or for temporaries created by ghost code.
#[derive(Default)]
pub(crate) struct GhostDrops {
    /// Binders of non-exec variables (from the VerusErasureCtxt)
    pub no_drop_vars: Arc<HashSet<HirId>>,
    /// The enclosing fn (used to map shadow vars to their original vars)
    pub fn_local_def_id: Option<LocalDefId>,
    /// THIR nodes that are ghost code
    pub ghost_exprs: HashSet<ExprId>,
    /// The entire body is ghost code (e.g., a proof fn, or a closure inside a proof block)
    pub ghost_body: bool,
}

impl GhostDrops {
    pub(crate) fn skip_var_drop(&self, var: LocalVarId) -> bool {
        if self.ghost_body {
            return true;
        }
        let Some(fn_local_def_id) = self.fn_local_def_id else {
            return false;
        };
        // Shadow vars (see verus_time_travel_prevention.rs) are ghost, so they never need drops
        if crate::verus_time_travel_prevention::is_any_shadow_var_id(fn_local_def_id, var) {
            return true;
        }
        // For the other synthetic vars (`x_half1`), use the same treatment as the original var.
        let var = crate::verus_time_travel_prevention::original_local_var_id(fn_local_def_id, var);
        self.no_drop_vars.contains(&var.0)
    }

    pub(crate) fn skip_temp_drop(&self, expr_id: ExprId) -> bool {
        self.ghost_body || self.ghost_exprs.contains(&expr_id)
    }
}

/// Per-body context (i.e., one for each function or closure).
pub(crate) struct VerusThirBuildCtxt {
    pub(crate) ctxt: Option<Arc<VerusErasureCtxt>>,
    pub(crate) do_time_travel_prevention: bool,
    pub(crate) guard_pattern_vars: Vec<Vec<LocalVarId>>,
    pub(crate) local_invariants: Vec<usize>,
    pub(crate) extra_thir: ExtraThir,
    pub(crate) local_def_id: LocalDefId,
    /// If this is set, we are building the THIR in full-erasure mode,
    /// and `ctxt` is always None.
    pub(crate) full_erasure: Option<Arc<FullErasureCtxt>>,
    /// In normal (non-full-erasure) mode, this is used to identify ghost code
    /// (using the same criteria as full erasure) so we can record ghost THIR nodes.
    ghost_detection: Option<Arc<GhostDetectionCtxt>>,
    /// If we are currently mirroring ghost code, the index of the first ExprId created for it
    ghost_expr_start: Option<usize>,
}

impl VerusThirBuildCtxt {
    pub(crate) fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        local_def_id: LocalDefId,
        full_erasure: Option<Arc<FullErasureCtxt>>,
    ) -> Self {
        if full_erasure.is_some() {
            return VerusThirBuildCtxt {
                ctxt: None,
                do_time_travel_prevention: false,
                guard_pattern_vars: vec![],
                local_invariants: vec![],
                extra_thir: ExtraThir {
                    local_invs_for_node: HashMap::new(),
                    force_treat_inhabited: HashSet::new(),
                    ghost_drops: GhostDrops::default(),
                    raw_deref_permissions: HashMap::new(),
                    raw_deref_outer_usage: HashMap::new(),
                    check_raw_deref_permissions: false,
                },
                local_def_id: local_def_id,
                full_erasure,
                ghost_detection: None,
                ghost_expr_start: None,
            };
        }

        let fn_local_def_id = enclosing_fn_local_def_id(tcx, local_def_id);
        let verus_aware =
            VERUS_AWARE_DEF_IDS.read().unwrap().clone().unwrap().contains(&fn_local_def_id);
        let ctxt = get_verus_erasure_ctxt_option(fn_local_def_id);

        let do_time_travel_prevention = verus_aware && ctxt.is_some();

        let ghost_detection = if ctxt.is_some() {
            get_full_erasure_ctxt().map(|fe| fe.ghost_detection.clone())
        } else {
            None
        };
        let ghost_drops = match (&ctxt, &ghost_detection) {
            (Some(ctxt), Some(gd)) => GhostDrops {
                no_drop_vars: ctxt.no_drop_vars.clone(),
                fn_local_def_id: Some(fn_local_def_id),
                ghost_exprs: HashSet::new(),
                ghost_body: body_is_ghost(tcx, gd, local_def_id),
            },
            _ => GhostDrops::default(),
        };

        VerusThirBuildCtxt {
            ctxt: ctxt,
            do_time_travel_prevention,
            guard_pattern_vars: vec![],
            local_invariants: vec![],
            extra_thir: ExtraThir {
                local_invs_for_node: HashMap::new(),
                force_treat_inhabited: HashSet::new(),
                ghost_drops,
                raw_deref_permissions: HashMap::new(),
                raw_deref_outer_usage: HashMap::new(),
                check_raw_deref_permissions: do_time_travel_prevention,
            },
            local_def_id: local_def_id,
            full_erasure: None,
            ghost_detection,
            ghost_expr_start: None,
        }
    }

    pub(crate) fn skip_closure<'tcx>(&self, local_def_id: LocalDefId) -> bool {
        match &self.ctxt {
            None => false,
            Some(ctxt) => match ctxt.bodies.get(&local_def_id) {
                Some(b) => b.erase_body,
                None => false,
            },
        }
    }

    pub(crate) fn finish(self) {
        assert!(self.ghost_expr_start.is_none());
        let opt_map: &mut Option<HashMap<LocalDefId, Arc<ExtraThir>>> =
            &mut EXTRA_THIR.write().unwrap();
        let map = opt_map.get_or_insert_with(|| HashMap::new());
        let found = map.insert(self.local_def_id, Arc::new(self.extra_thir));
        assert!(found.is_none());
    }
}

pub(crate) fn enclosing_fn_local_def_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
) -> LocalDefId {
    if tcx.is_closure_like(local_def_id.into()) {
        let hir_id = tcx.local_def_id_to_hir_id(local_def_id);
        let parent_owner_id = tcx.hir_get_parent_item(hir_id);
        parent_owner_id.def_id
    } else {
        local_def_id
    }
}

impl NodeErase {
    pub(crate) fn should_erase(&self) -> bool {
        match self {
            NodeErase::Erase => true,
            NodeErase::Keep => false,
        }
    }
}

impl CallErasure {
    pub fn keep_all() -> Self {
        CallErasure::Call(NodeErase::Keep)
    }

    pub(crate) fn should_erase(&self) -> bool {
        match self {
            CallErasure::EraseTree(_) => panic!("EraseTree should be handled by mirror_expr_opt"),
            CallErasure::Call(node_erase) => node_erase.should_erase(),
            CallErasure::ShrRefStructWrap => {
                panic!("ShrRefStructWrap should be handled by mirror_expr_post")
            }
        }
    }
}

pub(crate) fn handle_call<'tcx>(
    verus_ctxt: &VerusThirBuildCtxt,
    expr: &'tcx hir::Expr<'tcx>,
) -> (CallErasure, bool) {
    let Some(erasure_ctxt) = verus_ctxt.ctxt.clone() else {
        return (CallErasure::keep_all(), false);
    };

    match erasure_ctxt.calls.get(&expr.hir_id) {
        None => (CallErasure::keep_all(), false),
        Some(call_erasure) => call_erasure.clone(),
    }
}

pub(crate) fn handle_local<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
    var_hir_id: HirId,
) -> Option<ExprKind<'tcx>> {
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        return None;
    };
    match erasure_ctxt.locals.get(&expr.hir_id) {
        None | Some(VarErasure::Keep) => None,
        Some(VarErasure::Shadow)
            if cx.verus_ctxt.do_time_travel_prevention
                && !cx.is_upvar(var_hir_id)
                && !crate::verus_expr::is_bound_via_pattern_guard(cx, var_hir_id) =>
        {
            Some(crate::verus_time_travel_prevention::shadow_var_use(
                cx,
                &erasure_ctxt,
                expr,
                var_hir_id,
            ))
        }
        Some(VarErasure::Erase | VarErasure::Shadow) => {
            let ty = cx.typeck_results.expr_ty(expr);
            Some(erased_ghost_value_kind(cx, &erasure_ctxt, expr.hir_id, expr.span, ty))
        }
    }
}

pub(crate) fn expr_id_from_kind<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    kind: ExprKind<'tcx>,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
) -> ExprId {
    let e = Expr { temp_scope_id: hir_id.local_id, ty, span: span, kind };
    cx.thir.exprs.push(e)
}

/// erase_tree
/// This erases the expression and all HIR subexpressions.
/// (Mostly. It also keeps expressions that need pattern-exhaustiveness checking.)
pub(crate) fn erase_tree<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    hir_expr: &'tcx hir::Expr<'tcx>,
    t: TreeErase,
) -> ExprId {
    let kind = erase_tree_kind(cx, hir_expr, hir_expr.hir_id, t);
    let ty = cx.typeck_results.expr_ty(hir_expr);

    let expr = Expr { temp_scope_id: hir_expr.hir_id.local_id, ty, span: hir_expr.span, kind };

    let expr_scope =
        region::Scope { local_id: hir_expr.hir_id.local_id, data: region::ScopeData::Node };
    let expr = Expr {
        temp_scope_id: expr.temp_scope_id,
        ty: expr.ty,
        span: hir_expr.span,
        kind: ExprKind::Scope {
            hir_id: hir_expr.hir_id,
            region_scope: expr_scope,
            value: cx.thir.exprs.push(expr),
        },
    };
    cx.thir.exprs.push(expr)
}

pub(crate) fn erase_tree_kind<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
    root_hir_id: HirId,
    t: TreeErase,
) -> ExprKind<'tcx> {
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        panic!("erased_expr_id_from_expr called without erasure ctxt");
    };

    let exprs = match t {
        TreeErase::IncludeBasicChecks => {
            // We have to preserve all match statements
            let (mut exprs, local_uses) =
                get_all_stmts_with_pattern_checking(cx, &erasure_ctxt, expr, root_hir_id);
            if cx.verus_ctxt.do_time_travel_prevention {
                exprs.append(&mut crate::verus_time_travel_prevention::shadow_var_uses(
                    cx,
                    &erasure_ctxt,
                    local_uses,
                ));
            }
            exprs
        }
        TreeErase::EraseAbsolutely => vec![],
    };

    let ty = cx.typeck_results.expr_ty(expr);
    erased_ghost_value_kind_with_args(cx, &erasure_ctxt, expr.hir_id, expr.span, ty, exprs)
}

/// erase_node
/// This erases a single node but not the children.
/// We create a value `erased_ghost_value::<T>::((args...))` where `args` contains anything
/// that needs checking from the subexpressions.
pub(crate) fn erase_node_unadjusted<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    hir_expr: &'tcx hir::Expr<'tcx>,
    kind: ExprKind<'tcx>,
) -> ExprKind<'tcx> {
    let ty = cx.typeck_results.expr_ty(hir_expr);
    erase_node(cx, hir_expr, ty, kind)
}

pub(crate) fn erase_node<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    hir_expr: &'tcx hir::Expr<'tcx>,
    ty: Ty<'tcx>,
    kind: ExprKind<'tcx>,
) -> ExprKind<'tcx> {
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        panic!("erase_node called for const value");
    };

    let expr_ids = match kind {
        ExprKind::Call { ty: _, fun, args, from_hir_call: _, fn_span: _ } => {
            let mut v = vec![];
            v.push(fun);
            for arg in args.iter() {
                v.push(*arg);
            }
            v
        }
        ExprKind::Adt(adt) => {
            let mut v = vec![];
            for f in adt.fields.iter() {
                v.push(f.expr);
            }
            match adt.base {
                AdtExprBase::None => {}
                AdtExprBase::Base(fru) => {
                    v.push(fru.base);
                }
                AdtExprBase::DefaultFields(_tys) => {}
            }
            v
        }
        ExprKind::Borrow { borrow_kind: _, arg } => {
            vec![arg]
        }
        ExprKind::Deref { arg } => {
            vec![arg]
        }
        ExprKind::Field { lhs, variant_index: _, name: _ } => {
            vec![lhs]
        }
        ExprKind::NeverToAny { source } => {
            vec![source]
        }
        _ => {
            panic!("erase_node got unexpected kind");
        }
    };

    let expr_ids = expr_ids
        .iter()
        .map(|e| {
            erased_ghost_value_remove_type_if_possible(
                cx,
                &erasure_ctxt,
                *e,
                hir_expr.hir_id,
                hir_expr.span,
            )
            .unwrap_or(*e)
        })
        .collect::<Vec<_>>();

    erased_ghost_value_kind_with_args(
        cx,
        &erasure_ctxt,
        hir_expr.hir_id,
        hir_expr.span,
        ty,
        expr_ids,
    )
}

/// We have to be careful to not emit any `erased_ghost_value::<T>(...)` expressions where `T`
/// is unsized. An example of where this matters is in something like `&*"abc"`.
/// Note here that:
///     "abc" is &str
///     *"abc" is str
///     &*"abc" is &str
/// The middle one is problematic. Luckily, whenever this happens, it will always be as
/// the intermediary in some expression like this. i.e., if *"abc" is getting erased,
/// then &*"abc" is getting erased too (or something like it).
/// Thus, we can resolve this issue by always erasing the type on any intermediary.
/// So, for example, if we are creating `erased_ghost_value::<T>()` where one of the arguments is
/// `erased_ghost_value::<S>()`, we replace the latter with `erased_ghost_value::<()>()`.
/// The type param only matters for the return value anyway, which doesn't matter in this
/// context.
fn erased_ghost_value_remove_type_if_possible<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    e: ExprId,
    hir_id: HirId,
    span: Span,
) -> Option<ExprId> {
    match &cx.thir.exprs[e].kind {
        ExprKind::Call { fun, args, .. } => match cx.thir.exprs[*fun].ty.kind() {
            TyKind::FnDef(fn_def_id, _)
                if *fn_def_id == erasure_ctxt.erased_ghost_value_fn_def_id
                    || *fn_def_id == erasure_ctxt.shadow_ghost_value_fn_def_id =>
            {
                let tup_arg = args[0];
                let args = match &cx.thir.exprs[tup_arg].kind {
                    ExprKind::Tuple { fields } => fields.clone().into_vec(),
                    _ => {
                        panic!(
                            "erased_ghost_value should only be constructed with a tuple argument"
                        );
                    }
                };
                Some(some_ghost_value_with_args(
                    cx,
                    hir_id,
                    span,
                    Ty::new_tup(cx.tcx, &[]),
                    args,
                    *fn_def_id,
                ))
            }
            _ => None,
        },
        ExprKind::Scope { region_scope, value, hir_id } => {
            let region_scope = *region_scope;
            let hir_id = *hir_id;
            let value = *value;
            let value =
                erased_ghost_value_remove_type_if_possible(cx, erasure_ctxt, value, hir_id, span);
            match value {
                Some(v) => {
                    let mut expr = cx.thir.exprs[e].clone();
                    expr.kind = ExprKind::Scope { region_scope, value: v, hir_id };
                    expr.ty = cx.thir.exprs[v].ty;
                    Some(cx.thir.exprs.push(expr))
                }
                None => None,
            }
        }
        _ => None,
    }
}

/// Is the given THIR node the result of erasure or shadow?
fn is_erased_or_shadow<'tcx>(
    cx: &ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    expr_kind: &rustc_middle::thir::ExprKind<'tcx>,
) -> bool {
    match expr_kind {
        ExprKind::Call { fun, args: _, .. } => match cx.thir.exprs[*fun].ty.kind() {
            TyKind::FnDef(fn_def_id, _) => {
                *fn_def_id == erasure_ctxt.erased_ghost_value_fn_def_id
                    || *fn_def_id == erasure_ctxt.shadow_ghost_value_fn_def_id
            }
            _ => false,
        },
        ExprKind::Scope { region_scope: _, value, hir_id: _ } => {
            is_erased_or_shadow(cx, erasure_ctxt, &cx.thir.exprs[*value].kind)
        }
        _ => false,
    }
}

/// Given an expression like `&x`, `*x` or `x.field`, determine if it should be erased
/// by looking at if `x` is erased.
pub(crate) fn is_node_with_single_arg_erased_or_shadow<'tcx>(
    cx: &ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    expr_kind: &rustc_middle::thir::ExprKind<'tcx>,
) -> bool {
    match expr_kind {
        ExprKind::Call { ty: _, fun: _, args, from_hir_call: _, fn_span: _ } => {
            assert!(args.len() == 1);
            is_erased_or_shadow(cx, erasure_ctxt, &cx.thir.exprs[args[0]].kind)
        }
        ExprKind::Borrow { borrow_kind: _, arg }
        | ExprKind::RawBorrow { mutability: _, arg }
        | ExprKind::Deref { arg }
        | ExprKind::NeverToAny { source: arg }
        | ExprKind::Field { lhs: arg, .. } => {
            is_erased_or_shadow(cx, erasure_ctxt, &cx.thir.exprs[*arg].kind)
        }
        _ => {
            panic!("is_node_with_single_arg_erased got unexpected kind");
        }
    }
}

/// Produce an expression `builtin::erased_ghost_value::<T>(())`
/// The hir_id is used for the scope so it needs to correspond to something that will
/// get a scope in the final THIR.
pub(crate) fn erased_ghost_value<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
) -> ExprId {
    let kind = erased_ghost_value_kind(cx, erasure_ctxt, hir_id, span, ty);
    expr_id_from_kind(cx, kind, hir_id, span, ty)
}

fn erased_ghost_value_kind<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
) -> ExprKind<'tcx> {
    erased_ghost_value_kind_with_args(cx, erasure_ctxt, hir_id, span, ty, vec![])
}

fn some_ghost_value_with_args<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
    expr_args: Vec<ExprId>,
    fn_def_id: DefId,
) -> ExprId {
    let kind = some_ghost_value_kind_with_args(cx, hir_id, span, ty, expr_args, fn_def_id);
    expr_id_from_kind(cx, kind, hir_id, span, ty)
}

pub(crate) fn shadow_ghost_value_kind_with_args<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
    expr_args: Vec<ExprId>,
) -> ExprKind<'tcx> {
    some_ghost_value_kind_with_args(
        cx,
        hir_id,
        span,
        ty,
        expr_args,
        erasure_ctxt.shadow_ghost_value_fn_def_id,
    )
}

pub(crate) fn erased_ghost_value_kind_with_args<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
    expr_args: Vec<ExprId>,
) -> ExprKind<'tcx> {
    some_ghost_value_kind_with_args(
        cx,
        hir_id,
        span,
        ty,
        expr_args,
        erasure_ctxt.erased_ghost_value_fn_def_id,
    )
}

pub(crate) fn some_ghost_value_kind_with_args<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
    expr_args: Vec<ExprId>,
    fn_def_id: DefId,
) -> ExprKind<'tcx> {
    let tup_tys = expr_args.iter().map(|e| cx.thir.exprs[*e].ty).collect::<Vec<_>>();
    let tup_ty = Ty::new_tup(cx.tcx, &tup_tys);

    let arg1 = GenericArg::from(tup_ty);
    let arg2 = GenericArg::from(ty);
    let args = cx.tcx.mk_args(&[arg1, arg2]);
    let fn_ty =
        cx.tcx.mk_ty_from_kind(TyKind::FnDef(fn_def_id, rustc_middle::ty::Binder::dummy(args)));

    let fun_expr_kind = ExprKind::ZstLiteral { user_ty: None };
    let fun_expr = expr_id_from_kind(cx, fun_expr_kind, hir_id, span, fn_ty);

    let arg_expr_kind = ExprKind::Tuple { fields: expr_args.into_boxed_slice() };
    let arg_expr = expr_id_from_kind(cx, arg_expr_kind, hir_id, span, tup_ty);

    ExprKind::Call {
        ty: fn_ty,
        fun: fun_expr,
        args: Box::new([arg_expr]),
        from_hir_call: false,
        fn_span: span,
    }
}

pub(crate) fn erase_body<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    local_def_id: LocalDefId,
) -> Option<TreeErase> {
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        return None;
    };
    match erasure_ctxt.bodies.get(&local_def_id) {
        Some(BodyErasure { erase_body: true, erase_absolutely: false, .. }) => {
            Some(TreeErase::IncludeBasicChecks)
        }
        Some(BodyErasure { erase_body: true, erase_absolutely: true, .. }) => {
            Some(TreeErase::EraseAbsolutely)
        }
        _ => None,
    }
}

/// Remove all ghost-variable binders from the pattern
pub(crate) fn erase_pat<'tcx>(cx: &mut ThirBuildCx<'tcx>, pat: Box<Pat<'tcx>>) -> Box<Pat<'tcx>> {
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        return pat;
    };

    let mut p = pat;
    // Only ghost code uses the `__verus_param_N @` the macros add to complex parameter patterns
    // of functions, so we can strip them.
    if let PatKind::Binding { var, subpattern: subpattern @ Some(_), .. } = &mut p.kind
        && is_verus_param_binder(&cx.tcx.hir_ident(var.0))
        && match cx.tcx.parent_hir_node(var.0) {
            hir::Node::Param(_) => {
                matches!(
                    cx.tcx.def_kind(cx.body_owner),
                    hir::def::DefKind::Fn | hir::def::DefKind::AssocFn
                )
            }
            hir::Node::LetStmt(local) => matches!(local.source, hir::LocalSource::AsyncFn),
            _ => false,
        }
    {
        p = subpattern.take().unwrap();
    }
    erase_pat_rec(&PatBindingEraserMode::EraseGhost(erasure_ctxt), &mut p);
    p
}

/// Remove ALL binders from the pattern
pub(crate) fn erase_pat_all_binders<'tcx>(pat: Box<Pat<'tcx>>) -> Box<Pat<'tcx>> {
    let mut p = pat;
    erase_pat_rec(&PatBindingEraserMode::EraseAll, &mut p);
    p
}

enum PatBindingEraserMode {
    EraseAll,
    EraseGhost(Arc<VerusErasureCtxt>),
}

/// Prefix used for naming complex parameter patterns
const VERUS_PARAM: &str = "__verus_param_";

pub fn is_verus_param_binder(ident: &rustc_span::symbol::Ident) -> bool {
    ident.as_str().starts_with(VERUS_PARAM)
        && !ident.span.ctxt().normalize_to_macros_2_0().is_root()
}

fn erase_pat_rec<'tcx>(emode: &PatBindingEraserMode, p: &mut Pat<'tcx>) {
    match &mut p.kind {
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
            if let Some(subpat) = subpattern {
                erase_pat_rec(emode, subpat);
            }

            let erase_binder = match emode {
                PatBindingEraserMode::EraseAll => true,
                PatBindingEraserMode::EraseGhost(erasure_ctxt) => {
                    matches!(erasure_ctxt.binders.get(&var.0), Some(VarErasure::Erase))
                }
            };

            if erase_binder {
                // To remove the binder:
                //  - If there's a subpattern, just return the subpattern.
                //  - If there is no subpattern, return a wildcard.
                if subpattern.is_some() {
                    let mut subpat = None;
                    std::mem::swap(subpattern, &mut subpat);
                    let subpat = *subpat.unwrap();
                    *p = subpat;
                } else {
                    p.kind = PatKind::Wild;
                }
            }
        }
        PatKind::Variant { adt_def: _, args: _, variant_index: _, subpatterns }
        | PatKind::Leaf { subpatterns } => {
            for field_pat in subpatterns.iter_mut() {
                erase_pat_rec(emode, &mut field_pat.pattern);
            }
        }
        PatKind::Deref { subpattern, pin: _ } => {
            erase_pat_rec(emode, subpattern);
        }
        PatKind::DerefPattern { subpattern, borrow: _ } => {
            erase_pat_rec(emode, subpattern);
        }
        PatKind::Constant { value: _ } => {}
        PatKind::Range(_pat_range) => {}
        PatKind::Slice { prefix, slice, suffix } | PatKind::Array { prefix, slice, suffix } => {
            for p in prefix.iter_mut() {
                erase_pat_rec(emode, p);
            }
            if let Some(sl) = slice {
                erase_pat_rec(emode, sl);
            }
            for p in suffix.iter_mut() {
                erase_pat_rec(emode, p);
            }
        }
        PatKind::Or { pats } => {
            for p in pats.iter_mut() {
                erase_pat_rec(emode, p);
            }
        }
        PatKind::Guard { subpattern, condition: _ } => erase_pat_rec(emode, subpattern),
        PatKind::Never => {}
        PatKind::Error(_error_guaranteed) => {}
    }
}

pub(crate) struct Proj<'tcx> {
    pub ty: Ty<'tcx>,
    pub kind: ProjKind,
}

pub(crate) enum ProjKind {
    Deref,
    Field(rustc_abi::VariantIdx, rustc_abi::FieldIdx),
}

pub(crate) struct LocalUse<'tcx> {
    pub local: LocalVarId,
    pub hir_id: HirId,
    pub root_hir_id: HirId,
    pub span: Span,
    pub ty: Ty<'tcx>,
    pub projs: Vec<Proj<'tcx>>,
}

/// Get all nodes that need pattern checking (match expressions and let stmts)
fn get_all_stmts_with_pattern_checking<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    expr: &'tcx hir::Expr<'tcx>,
    root_hir_id: HirId,
) -> (Vec<ExprId>, Vec<LocalUse<'tcx>>) {
    use crate::rustc_hir::intravisit::Visitor;

    // We use two visitors, one that visits closure bodies and one that doesn't.

    let mut vis = VisitTreeForPats { cx, erasure_ctxt, root_hir_id, output_exprs: vec![] };
    vis.visit_expr(expr);
    let output_exprs = vis.output_exprs;

    let mut vis2 =
        VisitTreeForLocalUses { cx, erasure_ctxt, root_hir_id, output_local_uses: vec![] };
    vis2.visit_expr(expr);

    (output_exprs, vis2.output_local_uses)
}

struct VisitTreeForPats<'a, 'tcx> {
    cx: &'a mut ThirBuildCx<'tcx>,
    erasure_ctxt: &'a VerusErasureCtxt,
    root_hir_id: HirId,
    output_exprs: Vec<ExprId>,
}

impl<'a, 'tcx> rustc_hir::intravisit::Visitor<'tcx> for VisitTreeForPats<'a, 'tcx> {
    // Don't recurse into other items or closure bodies
    type NestedFilter = rustc_hir::intravisit::IgnoreNested;

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        match &expr.kind {
            hir::ExprKind::Call(..) | hir::ExprKind::MethodCall(..) => {
                if matches!(
                    self.erasure_ctxt.calls.get(&expr.hir_id),
                    Some((CallErasure::EraseTree(TreeErase::EraseAbsolutely), _))
                ) {
                    return;
                }
            }
            hir::ExprKind::Match(..) => {
                self.output_exprs.push(erase_match_for_pattern_checking(
                    self.cx,
                    self.erasure_ctxt,
                    self.root_hir_id,
                    expr,
                ));
            }
            hir::ExprKind::Block(_block, _) => {
                if let Some(b) = erase_block_for_pattern_checking(
                    self.cx,
                    self.erasure_ctxt,
                    self.root_hir_id,
                    expr,
                ) {
                    self.output_exprs.push(b);
                }
            }
            _ => {}
        }

        rustc_hir::intravisit::walk_expr(self, expr);
    }
}

struct VisitTreeForLocalUses<'a, 'tcx> {
    cx: &'a mut ThirBuildCx<'tcx>,
    erasure_ctxt: &'a VerusErasureCtxt,
    root_hir_id: HirId,
    output_local_uses: Vec<LocalUse<'tcx>>,
}

impl<'a, 'tcx> rustc_hir::intravisit::Visitor<'tcx> for VisitTreeForLocalUses<'a, 'tcx> {
    // Recurse into closures
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.cx.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        match &expr.kind {
            hir::ExprKind::Call(..) | hir::ExprKind::MethodCall(..) => {
                if matches!(
                    self.erasure_ctxt.calls.get(&expr.hir_id),
                    Some((CallErasure::EraseTree(TreeErase::EraseAbsolutely), _))
                ) {
                    return;
                }
            }
            _ => {
                if let Some(lu) = self.try_unadjusted(expr) {
                    self.output_local_uses.push(lu);
                    return;
                }
            }
        }

        rustc_hir::intravisit::walk_expr(self, expr);
    }
}

impl<'a, 'tcx> VisitTreeForLocalUses<'a, 'tcx> {
    fn try_unadjusted(&self, expr: &'tcx hir::Expr<'tcx>) -> Option<LocalUse<'tcx>> {
        match &expr.kind {
            hir::ExprKind::Path(QPath::Resolved(
                None,
                rustc_hir::Path { res: Res::Local(id), .. },
            )) => Some(LocalUse {
                local: LocalVarId(*id),
                span: expr.span,
                ty: self.cx.typeck_results.expr_ty(expr),
                hir_id: expr.hir_id,
                root_hir_id: self.root_hir_id,
                projs: vec![],
            }),
            hir::ExprKind::Field(inner, _f) => {
                let mut lu = self.try_adjusted(inner)?;
                lu.projs.push(Proj {
                    ty: self.cx.typeck_results.expr_ty(expr),
                    kind: ProjKind::Field(
                        rustc_abi::FIRST_VARIANT,
                        self.cx.typeck_results.field_index(expr.hir_id),
                    ),
                });
                Some(lu)
            }
            hir::ExprKind::Unary(rustc_hir::UnOp::Deref, inner) => {
                let mut lu = self.try_adjusted(inner)?;
                lu.projs
                    .push(Proj { ty: self.cx.typeck_results.expr_ty(expr), kind: ProjKind::Deref });
                Some(lu)
            }
            _ => None,
        }
    }

    fn try_adjusted(&self, expr: &'tcx hir::Expr<'tcx>) -> Option<LocalUse<'tcx>> {
        let mut projs = vec![];
        let adjustments = self.cx.typeck_results.expr_adjustments(expr);
        for adjustment in adjustments.iter() {
            if let rustc_middle::ty::adjustment::Adjust::Deref(DerefAdjustKind::Builtin) =
                &adjustment.kind
            {
                projs.push(Proj { ty: adjustment.target, kind: ProjKind::Deref });
            } else {
                return None;
            }
        }
        let mut lu = self.try_unadjusted(expr)?;
        lu.projs.extend(projs);
        Some(lu)
    }
}

fn erase_block_for_pattern_checking<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    root_hir_id: HirId,
    expr: &'tcx hir::Expr<'tcx>,
) -> Option<ExprId> {
    let hir::ExprKind::Block(block, _) = expr.kind else {
        unreachable!();
    };

    let mut stmts = vec![];
    for stmt in block.stmts.iter() {
        match &stmt.kind {
            hir::StmtKind::Let(..) => {
                stmts.push(erase_let_for_pattern_checking(
                    cx,
                    erasure_ctxt,
                    root_hir_id,
                    stmt,
                    block.hir_id.local_id,
                    stmts.len(),
                ));
            }
            _ => {}
        }
    }

    if stmts.len() == 0 {
        None
    } else {
        let block = Block {
            targeted_by_break: false,
            region_scope: region::Scope {
                local_id: block.hir_id.local_id,
                data: region::ScopeData::Node,
            },
            span: block.span,
            stmts: stmts.into_boxed_slice(),
            expr: None,
            safety_mode: BlockSafety::Safe,
        };
        let block = cx.thir.blocks.push(block);
        let kind = ExprKind::Block { block };
        Some(expr_id_from_kind(cx, kind, expr.hir_id, expr.span, Ty::new_tup(cx.tcx, &[])))
    }
}

fn erase_let_for_pattern_checking<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    root_hir_id: HirId,
    stmt: &'tcx hir::Stmt<'tcx>,
    block_id: hir::ItemLocalId,
    index: usize,
) -> StmtId {
    let hir::StmtKind::Let(local) = stmt.kind else {
        unreachable!();
    };
    let rustc_hir::LetStmt { super_: _, pat, ty: _, init, els, hir_id, span, source: _ } = local;
    if els.is_some() {
        panic!("erase_let_for_pattern_checking: let-else statement not expected in erased code");
    }

    let pattern = erase_pat_all_binders(cx.pattern_from_hir(pat));

    let init_ty = pattern.ty;
    let init =
        init.map(|init| erased_ghost_value(cx, erasure_ctxt, root_hir_id, init.span, init_ty));

    let remainder_scope = region::Scope {
        local_id: block_id,
        data: region::ScopeData::Remainder(region::FirstStatementIndex::new(index)),
    };
    let stmt = Stmt {
        kind: StmtKind::Let {
            hir_id: *hir_id,
            remainder_scope,
            init_scope: region::Scope { local_id: hir_id.local_id, data: region::ScopeData::Node },
            pattern,
            initializer: init,
            else_block: None,
            span: *span,
        },
    };
    cx.thir.stmts.push(stmt)
}

fn erase_match_for_pattern_checking<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    root_hir_id: HirId,
    expr: &'tcx hir::Expr<'tcx>,
) -> ExprId {
    let hir::ExprKind::Match(discr, arms, match_source) = expr.kind else {
        unreachable!();
    };

    let scrutinee_ty = cx.typeck_results.expr_ty_adjusted(discr);
    let match_ty = cx.typeck_results.expr_ty(expr);

    let scrutinee = erased_ghost_value(cx, erasure_ctxt, root_hir_id, discr.span, scrutinee_ty);

    let kind = ExprKind::Match {
        scrutinee,
        arms: arms
            .iter()
            .map(|a| erase_arm_for_pattern_checking(cx, erasure_ctxt, root_hir_id, a, match_ty))
            .collect(),
        match_source,
    };
    expr_id_from_kind(cx, kind, expr.hir_id, expr.span, match_ty)
}

fn erase_arm_for_pattern_checking<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    root_hir_id: HirId,
    arm: &'tcx hir::Arm<'tcx>,
    match_ty: Ty<'tcx>,
) -> ArmId {
    let pattern = erase_pat_all_binders(cx.pattern_from_hir(&arm.pat));
    let guard = arm.guard.map(|guard| {
        let bool_ty = cx.tcx.mk_ty_from_kind(TyKind::Bool);
        erased_ghost_value(cx, erasure_ctxt, root_hir_id, guard.span, bool_ty)
    });

    let body = erased_ghost_value(cx, erasure_ctxt, root_hir_id, arm.body.span, match_ty);

    let arm = Arm {
        hir_id: arm.hir_id,
        pattern,
        guard,
        body,
        scope: region::Scope { local_id: arm.hir_id.local_id, data: region::ScopeData::Node },
        span: arm.span,
    };
    cx.thir.arms.push(arm)
}

/*////// Closures

The capture set of a closure is computed during type-checking (in rustc_hir_typeck), since it
influences the closure's type. The rustc_hir_typeck fork computes the capture set without
"pure spec code" (e.g., `assert(...)` or `requires(...)`; see `pure_spec_fns` in
identify_ghost_code), so a variable that is only used in pure spec code isn't captured.
Pure spec code is erased entirely (see `CallErasure::EraseTree`), so the closure body never
refers to such a variable. (Variables used by other ghost code, e.g., `let ghost a = b;`,
are still captured.)

However, for time-travel prevention (see verus_time_travel_prevention.rs), the places used by
the closure's pure spec code (the "spec captures", computed by the typeck fork) still need to
be checked against their shadow variables. Inside the closure, shadow uses of captured variables
aren't emitted. Instead, for each spec capture that isn't covered by an actual capture,
we emit a shadow use at the point where the closure is created.
*/

/// Add shadow uses for the spec captures of a closure (see above) after the closure expression
pub(crate) fn closure_shadow_uses<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    closure_expr: &'tcx hir::Expr<'tcx>,
    closure_def_id: LocalDefId,
    kind: ExprKind<'tcx>,
) -> ExprKind<'tcx> {
    if !cx.verus_ctxt.do_time_travel_prevention {
        return kind;
    }
    let Some(erasure_ctxt) = cx.verus_ctxt.ctxt.clone() else {
        return kind;
    };
    let Some(spec_captures) = identify_ghost_code::get_closure_spec_captures(closure_def_id) else {
        return kind;
    };
    let tcx = cx.tcx;
    let captures = tcx.closure_captures(closure_def_id);
    let mut shadow_uses = vec![];
    for spec_capture in spec_captures.iter() {
        let var_hir_id = spec_capture.var_hir_id;
        if cx.is_upvar(var_hir_id) || crate::verus_expr::is_bound_via_pattern_guard(cx, var_hir_id)
        {
            // (handled by the enclosing closure, or not applicable)
            continue;
        }
        if matches!(erasure_ctxt.binders.get(&var_hir_id), Some(VarErasure::Erase)) {
            // A spec variable has no shadow variable
            continue;
        }
        if captures.iter().any(|captured| place_covers_spec_capture(&captured.place, spec_capture))
        {
            continue;
        }
        let place = spec_capture_to_place(cx, closure_def_id, spec_capture);
        let place_expr = cx.convert_captured_hir_place(closure_expr, place);
        let place_expr = cx.thir.exprs.push(place_expr);
        if let Some(shadow_place) = crate::verus_time_travel_prevention::shadow_place(
            cx,
            closure_expr.hir_id,
            closure_expr.span,
            place_expr,
        ) {
            shadow_uses.push(crate::verus_time_travel_prevention::shadow_use_expr(
                cx,
                closure_expr,
                shadow_place,
            ));
        }
    }
    let ty = cx.typeck_results.expr_ty(closure_expr);
    crate::verus_time_travel_prevention::insert_exprs_after_kind(
        cx,
        kind,
        ty,
        shadow_uses,
        closure_expr,
    )
}

/// Is the spec capture covered by (i.e., inside of) the given captured place?
fn place_covers_spec_capture<'tcx>(place: &Place<'tcx>, spec_capture: &SpecCapture) -> bool {
    let PlaceBase::Upvar(upvar_id) = place.base else {
        return false;
    };
    upvar_id.var_path.hir_id == spec_capture.var_hir_id
        && place.projections.len() <= spec_capture.projections.len()
        && place.projections.iter().zip(spec_capture.projections.iter()).all(|(p, q)| {
            match (p.kind, q) {
                (ProjectionKind::Deref, SpecCaptureProjection::Deref) => true,
                (ProjectionKind::Field(f1, v1), SpecCaptureProjection::Field(f2, v2)) => {
                    f1 == *f2 && v1 == *v2
                }
                _ => false,
            }
        })
}

/// The (typed) captured place for the given spec capture
fn spec_capture_to_place<'tcx>(
    cx: &ThirBuildCx<'tcx>,
    closure_def_id: LocalDefId,
    spec_capture: &SpecCapture,
) -> Place<'tcx> {
    let tcx = cx.tcx;
    let base_ty = cx.typeck_results.node_type(spec_capture.var_hir_id);
    let mut ty = base_ty;
    let mut projections = vec![];
    for proj in spec_capture.projections.iter() {
        let kind = match proj {
            SpecCaptureProjection::Deref => ProjectionKind::Deref,
            SpecCaptureProjection::Field(field, variant) => ProjectionKind::Field(*field, *variant),
        };
        let next_ty = apply_projection(tcx, &Projection { ty, kind }, ty);
        ty = tcx
            .try_normalize_erasing_regions(cx.typing_env, Unnormalized::new_wip(next_ty))
            .unwrap_or(next_ty);
        projections.push(Projection { ty, kind });
    }
    Place {
        base_ty,
        base: PlaceBase::Upvar(rustc_middle::ty::UpvarId::new(
            spec_capture.var_hir_id,
            closure_def_id,
        )),
        projections,
    }
}

pub(crate) fn apply_projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    projection: &Projection<'tcx>,
    ty: Ty<'tcx>,
) -> Ty<'tcx> {
    match &projection.kind {
        ProjectionKind::Deref => match ty.kind() {
            TyKind::Ref(_, ty, _) => *ty,
            TyKind::Adt(adt, args) if Some(adt.did()) == tcx.lang_items().owned_box() => {
                args[0].as_type().unwrap()
            }
            _ => {
                panic!("apply_projection: unexpected type");
            }
        },
        ProjectionKind::Field(field_idx, variant_idx) => match ty.kind() {
            TyKind::Tuple(tys) => tys[field_idx.as_usize()],
            TyKind::Adt(adt, args) =>
            // TODO(1.97.1): do we need to normalize here?
            {
                adt.variant(*variant_idx).fields[*field_idx].ty(tcx, args).skip_normalization()
            }
            _ => {
                panic!("apply_projection: unexpected type");
            }
        },
        _ => {
            panic!("apply_projection: unexpected projection");
        }
    }
}

/// Generate a fake function call by using 'erased_ghost_value' to create the *function*
/// then call the function.
pub(crate) fn make_fake_call_kind<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    hir_id: HirId,
    span: Span,
    fn_ty: Ty<'tcx>,
    args: Vec<ExprId>,
) -> ExprKind<'tcx> {
    let f = erased_ghost_value(cx, erasure_ctxt, hir_id, span, fn_ty);

    ExprKind::Call {
        ty: fn_ty,
        fun: f,
        args: args.into_boxed_slice(),
        from_hir_call: false,
        fn_span: span,
    }
}

// Utilities to replace Region::ReErased with bound regions

struct ReErasedReplacer<'tcx> {
    tcx: TyCtxt<'tcx>,
    current_index: rustc_middle::ty::DebruijnIndex,
    current_var: usize,
}

impl<'tcx> ReErasedReplacer<'tcx> {
    fn new(tcx: TyCtxt<'tcx>) -> Self {
        ReErasedReplacer { tcx, current_index: rustc_middle::ty::INNERMOST, current_var: 0 }
    }
}

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for ReErasedReplacer<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn fold_binder<T: TypeFoldable<TyCtxt<'tcx>>>(
        &mut self,
        t: rustc_middle::ty::Binder<'tcx, T>,
    ) -> rustc_middle::ty::Binder<'tcx, T> {
        self.current_index.shift_in(1);
        let t = t.super_fold_with(self);
        self.current_index.shift_out(1);
        t
    }

    fn fold_region(&mut self, r: rustc_middle::ty::Region<'tcx>) -> rustc_middle::ty::Region<'tcx> {
        match r.kind() {
            rustc_middle::ty::ReErased => {
                let var = self.current_var;
                self.current_var += 1;

                rustc_middle::ty::Region::new_bound(
                    self.tcx,
                    self.current_index,
                    BoundRegion { var: BoundVar::from_usize(var), kind: BoundRegionKind::Anon },
                )
            }
            rustc_middle::ty::ReBound(BoundVarIndexKind::Bound(debruijn), _br) => {
                assert!(debruijn < self.current_index);
                r
            }
            _ => r,
        }
    }
}

pub(crate) fn shr_ref_struct_wrap<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    erasure_ctxt: &VerusErasureCtxt,
    expr: &'tcx hir::Expr<'tcx>,
    kind: ExprKind<'tcx>,
) -> ExprKind<'tcx> {
    let hir::ExprKind::Call(_, hir_args) = expr.kind else { unreachable!() };
    let ExprKind::Call { args, .. } = kind else { unreachable!() };

    let mut replacer = ReErasedReplacer::new(cx.tcx);
    let result_ty = cx.typeck_results.expr_ty(expr).fold_with(&mut replacer);
    let TyKind::Ref(region, target_ty, _) = result_ty.kind() else { unreachable!() };
    let TyKind::Adt(adt, adt_args) = target_ty.kind() else {
        unreachable!("shr_ref_struct_wrap target checked by VIR well-formedness")
    };
    let string_arg = |i: usize| {
        let hir::ExprKind::Lit(lit) = hir_args[i].kind else { unreachable!() };
        let rustc_ast::LitKind::Str(s, _) = lit.node else { unreachable!() };
        s
    };
    let variant_name = string_arg(2);
    let field_name = string_arg(3);
    // VIR names union variants after their fields, but rustc has a single variant
    let variant = if adt.variants().len() == 1 {
        adt.variants().iter().next().unwrap()
    } else {
        adt.variants().iter().find(|v| v.ident(cx.tcx).name == variant_name).unwrap()
    };
    let field = variant.fields.iter().find(|f| f.ident(cx.tcx).name == field_name).unwrap();
    let field_ty = field.ty(cx.tcx, adt_args).skip_normalization();
    let input_ty = Ty::new_ref(cx.tcx, *region, field_ty, Mutability::Not);
    let mut input_tys = vec![input_ty];
    for arg in args.iter().skip(1) {
        input_tys.push(cx.thir.exprs[*arg].ty.fold_with(&mut replacer));
    }

    // for<'r, ...> fn(&'r Field<...>, ...) -> &'r Wrapper<...>: the field and result share regions
    let inputs_and_output =
        cx.tcx.mk_type_list_from_iter(input_tys.into_iter().chain(std::iter::once(result_ty)));
    let bound_vars = vec![BoundVariableKind::Region(BoundRegionKind::Anon); replacer.current_var];
    let fn_ty = cx.tcx.mk_ty_from_kind(TyKind::FnPtr(
        Binder::bind_with_vars(
            ty::FnSigTys { inputs_and_output },
            cx.tcx.mk_bound_variable_kinds(&bound_vars),
        ),
        ty::FnHeader {
            fn_sig_kind: FnSigKind::new(
                rustc_abi::ExternAbi::Rust,
                hir::Safety::Safe,
                false,
                None,
                args.len(),
            )
            .expect("valid signature"),
        },
    ));
    // MIR types must not contain free regions; only the user type annotation keeps them
    let erased_fn_ty = cx.tcx.erase_and_anonymize_regions(fn_ty);
    let mut call = make_fake_call_kind(
        cx,
        erasure_ctxt,
        expr.hir_id,
        expr.span,
        erased_fn_ty,
        args.into_vec(),
    );
    let ExprKind::Call { fun, .. } = &mut call else { unreachable!() };
    // Ascribe the type so MIR borrowck keeps fixed regions (e.g. 'static in the field declaration)
    let user_ty = ty::CanonicalUserType {
        max_universe: ty::UniverseIndex::ROOT,
        var_kinds: ty::List::empty(),
        value: ty::UserType::new(ty::UserTypeKind::Ty(fn_ty)),
    };
    *fun = expr_id_from_kind(
        cx,
        ExprKind::ValueTypeAscription {
            source: *fun,
            user_ty: Some(Box::new(user_ty)),
            user_ty_span: expr.span,
        },
        expr.hir_id,
        expr.span,
        erased_fn_ty,
    );
    call
}

/*////// Full erasure (see FullErasureCtxt) */

/// If we're in full-erasure mode and the given item is entirely ghost (e.g., a spec const),
/// then erase the entire body.
pub(crate) fn full_erasure_erase_body<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    local_def_id: LocalDefId,
    body_expr: &'tcx hir::Expr<'tcx>,
) -> Option<ExprId> {
    let fe = cx.verus_ctxt.full_erasure.clone()?;
    let hir_id = cx.tcx.local_def_id_to_hir_id(local_def_id);
    if !fe.ghost_detection.has_ghost_attrs(cx.tcx, hir_id) {
        return None;
    }

    let ty = cx.typeck_results.expr_ty(body_expr);
    let kind = full_erasure_value_kind(cx, &fe, body_expr.hir_id, body_expr.span, ty);
    let expr = expr_id_from_kind(cx, kind, body_expr.hir_id, body_expr.span, ty);
    let expr_scope =
        region::Scope { local_id: body_expr.hir_id.local_id, data: region::ScopeData::Node };
    let kind = ExprKind::Scope { hir_id: body_expr.hir_id, region_scope: expr_scope, value: expr };
    Some(expr_id_from_kind(cx, kind, body_expr.hir_id, body_expr.span, ty))
}

/// In full-erasure mode, should we drop the initializer of this `let` statement?
pub(crate) fn full_erasure_erase_let<'tcx>(
    cx: &ThirBuildCx<'tcx>,
    stmt: &'tcx hir::Stmt<'tcx>,
) -> bool {
    match &cx.verus_ctxt.full_erasure {
        Some(fe) => {
            let typeck_results = cx.typeck_results;
            fe.ghost_detection.is_ghost_stmt(cx.tcx, stmt, |e| expr_callee(typeck_results, e))
        }
        None => false,
    }
}

/// In full-erasure mode, check if the given expression is ghost code, and if so,
/// return the erased ExprKind (without visiting any subexpressions).
pub(crate) fn full_erasure_mirror_expr_pre<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
) -> Option<ExprKind<'tcx>> {
    let fe = cx.verus_ctxt.full_erasure.clone()?;

    if let hir::ExprKind::Call(_, [verified, compiled]) = expr.kind
        && expr_callee(cx.typeck_results, expr) == Some(fe.proof_with_callee_fn_def_id)
    {
        return Some(full_erasure_proof_with_callee(cx, &fe, expr, verified, compiled));
    }

    if is_ghost_expr(cx.tcx, cx.typeck_results, &fe.ghost_detection, expr) {
        let ty = cx.typeck_results.expr_ty(expr);
        Some(full_erasure_value_kind(cx, &fe, expr.hir_id, expr.span, ty))
    } else {
        None
    }
}

/// `proof_with_callee(verified, compiled)` becomes `compiled`, the call that the compiled
/// program makes. When `verified` also returns ghost outputs, its type is
/// `(type of compiled, outputs)`, and the result is `compiled` paired with erased outputs.
fn full_erasure_proof_with_callee<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    fe: &FullErasureCtxt,
    expr: &'tcx hir::Expr<'tcx>,
    verified: &'tcx hir::Expr<'tcx>,
    compiled: &'tcx hir::Expr<'tcx>,
) -> ExprKind<'tcx> {
    let verified_ty = cx.typeck_results.expr_ty_adjusted(verified);
    let compiled_ty = cx.typeck_results.expr_ty_adjusted(compiled);
    let compiled = cx.mirror_expr(compiled);
    if verified_ty == compiled_ty {
        return ExprKind::ValueExpr { source: compiled };
    }
    let outputs_ty = match verified_ty.kind() {
        TyKind::Tuple(tys) if tys.len() == 2 && tys[0] == compiled_ty => tys[1],
        _ => unreachable!("proof_with_callee: unexpected type {verified_ty:?} for {compiled_ty:?}"),
    };
    let outputs_kind = full_erasure_value_kind(cx, fe, expr.hir_id, expr.span, outputs_ty);
    let outputs = expr_id_from_kind(cx, outputs_kind, expr.hir_id, expr.span, outputs_ty);
    ExprKind::Tuple { fields: Box::new([compiled, outputs]) }
}

/// Produce a value of the given type to replace an erased expression.
fn full_erasure_value_kind<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    fe: &FullErasureCtxt,
    hir_id: HirId,
    span: Span,
    ty: Ty<'tcx>,
) -> ExprKind<'tcx> {
    let gd = &fe.ghost_detection;
    match ty.kind() {
        TyKind::Tuple(tys) if tys.is_empty() => ExprKind::Tuple { fields: Box::new([]) },
        TyKind::Adt(adt_def, args) if adt_def.did() == gd.ghost_struct_def_id => {
            mk_call_no_args_kind(cx, hir_id, span, gd.ghost_assume_new_fn_def_id, args)
        }
        TyKind::Adt(adt_def, args) if adt_def.did() == gd.tracked_struct_def_id => {
            mk_call_no_args_kind(cx, hir_id, span, gd.tracked_assume_new_fn_def_id, args)
        }
        _ => {
            let zeroed = cx
                .tcx
                .get_diagnostic_item(rustc_span::sym::mem_zeroed)
                .expect("core::mem::zeroed should exist");
            let args = cx.tcx.mk_args(&[GenericArg::from(ty)]);
            mk_call_no_args_kind(cx, hir_id, span, zeroed, args)
        }
    }
}

/// Produce the ExprKind for `f::<args>()`
fn mk_call_no_args_kind<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    hir_id: HirId,
    span: Span,
    fn_def_id: DefId,
    args: rustc_middle::ty::GenericArgsRef<'tcx>,
) -> ExprKind<'tcx> {
    let fn_ty =
        cx.tcx.mk_ty_from_kind(TyKind::FnDef(fn_def_id, rustc_middle::ty::Binder::dummy(args)));
    let fun_expr_kind = ExprKind::ZstLiteral { user_ty: None };
    let fun_expr = expr_id_from_kind(cx, fun_expr_kind, hir_id, span, fn_ty);
    ExprKind::Call {
        ty: fn_ty,
        fun: fun_expr,
        args: Box::new([]),
        from_hir_call: false,
        fn_span: span,
    }
}

/// Is the given expression ghost code, according to the full-erasure criteria?
/// (See `FullErasureCtxt` and `GhostDetectionCtxt`.) Note that this only looks at the node itself;
/// any subexpression of a ghost expression is also ghost code.
/// A `proof_with_callee(verified, compiled)` call is not ghost code: in normal erasure,
/// `verified` is the exec call that is checked (with `compiled` erased),
/// and full erasure replaces the call by `compiled` (see `full_erasure_proof_with_callee`).
fn is_ghost_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck_results: &ty::TypeckResults<'tcx>,
    gd: &GhostDetectionCtxt,
    expr: &'tcx hir::Expr<'tcx>,
) -> bool {
    gd.is_ghost_expr(tcx, expr, expr_callee(typeck_results, expr))
}

/*////// Ghost drop elision (see GhostDrops) */

/// Is the entire body ghost code? This is true for ghost items (e.g., proof fns)
/// and for closures that are nested inside ghost code.
fn body_is_ghost<'tcx>(
    tcx: TyCtxt<'tcx>,
    gd: &GhostDetectionCtxt,
    local_def_id: LocalDefId,
) -> bool {
    let typeck_results = tcx.typeck(local_def_id);
    gd.body_is_ghost(tcx, local_def_id, |e| expr_callee(typeck_results, e))
}

/// Called when we start mirroring the given HIR expression.
/// Returns true if this expression begins a region of ghost code.
pub(crate) fn ghost_enter_expr<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
) -> bool {
    if cx.verus_ctxt.ghost_expr_start.is_some() || cx.verus_ctxt.extra_thir.ghost_drops.ghost_body {
        return false;
    }
    let Some(gd) = &cx.verus_ctxt.ghost_detection else {
        return false;
    };
    if is_ghost_expr(cx.tcx, cx.typeck_results, gd, expr) {
        cx.verus_ctxt.ghost_expr_start = Some(cx.thir.exprs.len());
        true
    } else {
        false
    }
}

/// Called when we start mirroring the given statement.
/// Returns true if this statement begins a region of ghost code
/// (e.g., a `let` statement that declares ghost variables)
pub(crate) fn ghost_enter_stmt<'tcx>(
    cx: &mut ThirBuildCx<'tcx>,
    stmt: &'tcx hir::Stmt<'tcx>,
) -> bool {
    if cx.verus_ctxt.ghost_expr_start.is_some() || cx.verus_ctxt.extra_thir.ghost_drops.ghost_body {
        return false;
    }
    let Some(gd) = &cx.verus_ctxt.ghost_detection else {
        return false;
    };
    let typeck_results = cx.typeck_results;
    if gd.is_ghost_stmt(cx.tcx, stmt, |e| expr_callee(typeck_results, e)) {
        cx.verus_ctxt.ghost_expr_start = Some(cx.thir.exprs.len());
        true
    } else {
        false
    }
}

/// Mark a single THIR node as ghost code (so the MIR builder emits no drops for it)
pub(crate) fn mark_ghost_expr<'tcx>(cx: &mut ThirBuildCx<'tcx>, expr_id: ExprId) {
    cx.verus_ctxt.extra_thir.ghost_drops.ghost_exprs.insert(expr_id);
}

/// Called after mirroring a node for which `ghost_enter_expr` or `ghost_enter_stmt`
/// returned `entered`. Marks all THIR nodes created in the meantime as ghost.
pub(crate) fn ghost_exit<'tcx>(cx: &mut ThirBuildCx<'tcx>, entered: bool) {
    if entered {
        let start = cx.verus_ctxt.ghost_expr_start.take().unwrap();
        let end = cx.thir.exprs.len();
        let ghost_exprs = &mut cx.verus_ctxt.extra_thir.ghost_drops.ghost_exprs;
        ghost_exprs.extend((start..end).map(ExprId::from_usize));
    }
}

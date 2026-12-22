/*!
Verus: delayed type-checking of ghost code.

Verus type-checks and verifies a crate with its ghost (spec and proof) code present,
but the compiled program has all ghost code erased. If ghost code were allowed to influence
type inference for non-ghost code, the two could disagree; for example, in

```ignore
let a = 255;
proof { let g: u8 = a; }
(!a) as u32
```

the ghost code would make `a: u8` for verification, while the compiled program would
have `a: i32`. (See https://github.com/verus-lang/verus/issues/3172.)

To prevent this, the typeck fork type-checks each body in two phases:

 1. It type-checks all the non-ghost code, skipping over ghost code (which is recorded in
    `VerusTypeckState::deferred`). It then performs inference fallback (e.g., an unconstrained
    integer literal becomes `i32`) and ensures that all non-ghost code has fully resolved types,
    reporting "type annotations needed" otherwise.
 2. It type-checks the ghost code.

Ghost code is identified syntactically by the `identify_ghost_code` crate, using exactly the
same criteria as the rustc_mir_build fork. Specifically, the following are delayed:

 - Any expression with ghost attributes (e.g., a `proof { ... }` block).
   Its type must be `()`.
 - The arguments of a call to a ghost function (e.g., `requires`, `assert`,
   or `ghost_exec`, which is used for `Ghost(...)`). In the first phase, the callee
   is type-checked, so the call's type is known (e.g., `Ghost<T>` for `Ghost(e)`,
   where `T` must be determined by the non-ghost code).
 - Any ghost `let` statement: one with ghost attributes (e.g., `let ghost x = ...;`),
   or `let PATTERN = f(...);` for a function `f` that begins an invariant block or atomic update
   block (e.g., `open_atomic_invariant_begin`; see `ghost_stmt_fns` in identify_ghost_code).
   In the first phase, its variables are declared, with type variables for their types.
 - A statement `f(...);` for such a function (e.g., `open_invariant_end`).
   Delayed statements are skipped entirely in the first phase.

A use of a variable declared by a delayed ghost `let` in non-ghost code is reported as a mode
error, since the variable's type isn't known until the ghost code is type-checked.
(Verus's mode checking would reject it anyway.)

All type variables in non-ghost code must be resolved after the first phase.
(The one exception is a node marked with `#[verus::internal(ghost_determined_type)]`,
see `is_ghost_determined_type_attrs` in identify_ghost_code: the type variables in its type
may remain unresolved in the types of non-ghost expressions and variables, but not in the
type arguments of non-ghost paths or method calls, which determine which code is run.)
For example, in `let x = Ghost(e);`, the `T` in `x: Ghost<T>` must be determined by non-ghost code
(e.g., by a type annotation), not by `e`. (In the compiled program, `Ghost(e)` is
`Ghost::assume_new_fallback(|| unreachable!())`, so `e` doesn't determine `T` there either.)

The body of a ghost item (e.g., a spec function) is entirely ghost code,
so it is type-checked normally.
*/

use std::cell::{Cell, RefCell};
use std::ops::ControlFlow;
use std::rc::Rc;
use std::sync::Arc;

use identify_ghost_code::{GhostDetectionCtxt, GhostVarMode, SpecCapture, SpecCaptureProjection};
use rustc_data_structures::fx::FxHashSet;
use rustc_errors::ErrorGuaranteed;
use rustc_hir as hir;
use rustc_hir::def::Res;
use rustc_hir::def_id::LocalDefId;
use rustc_hir::def_id::LocalDefIdMap;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{HirId, HirIdMap, HirIdSet};
use rustc_middle::hir::nested_filter;
use rustc_middle::hir::place::{Place, PlaceBase, PlaceWithHirId, ProjectionKind};
use rustc_middle::mir::FakeReadCause;
use rustc_middle::ty::adjustment::AllowTwoPhase;
use rustc_middle::ty::{
    self, GenericArg, Ty, TyCtxt, TyVid, TypeSuperVisitable, TypeVisitable, TypeVisitableExt,
    TypeVisitor,
};
use rustc_span::{Span, span_bug};
use rustc_trait_selection::error_reporting::infer::need_type_info::TypeAnnotationNeeded;

use crate::TupleArgumentsFlag;
use crate::callee::SplatLoweringInfo;
use crate::coercion::CoerceMany;
use crate::expr_use_visitor::Delegate;
use crate::fn_ctxt::FnCtxt;
use crate::gather_locals::GatherLocalsVisitor;

/// Per-typeck-root state (stored in the `TypeckRootCtxt`)
pub(crate) struct VerusTypeckState<'tcx> {
    /// None if there's no ghost code to delay (e.g., the entire body is ghost code)
    ghost_detection: Option<Arc<GhostDetectionCtxt>>,
    /// For identifying pure spec code in closures (even if the entire body is ghost code);
    /// None if there's no ghost code to identify
    pure_spec_detection: Option<Arc<GhostDetectionCtxt>>,
    /// Set during the second phase, when we type-check the delayed ghost code.
    /// (Ghost code nested in delayed ghost code is checked along with it.)
    checking_ghost: Cell<bool>,
    /// The ghost code delayed until the second phase, in the order it was encountered
    deferred: RefCell<Vec<DeferredGhost<'tcx>>>,
    /// The HirIds of all the delayed nodes (expressions, calls, and let statements)
    ghost_nodes: RefCell<HirIdSet>,
    /// The type arguments of the delayed calls to ghost functions (only used for diagnostics)
    ghost_callee_args: RefCell<Vec<ty::GenericArgsRef<'tcx>>>,
    /// The variables declared by delayed ghost `let` statements, with their modes (if known)
    ghost_vars: RefCell<HirIdMap<Option<GhostVarMode>>>,
    /// The spec captures of the closures analyzed so far (see `verus_set_closure_spec_captures`)
    closure_spec_places: RefCell<LocalDefIdMap<Vec<Place<'tcx>>>>,
}

struct DeferredGhost<'tcx> {
    /// The body (function or closure) that the ghost code appears in
    body_def_id: LocalDefId,
    param_env: ty::ParamEnv<'tcx>,
    /// The return type of the body, if any (so that `return` can be type-checked)
    ret_ty: Option<Ty<'tcx>>,
    kind: DeferredGhostKind<'tcx>,
}

enum DeferredGhostKind<'tcx> {
    /// An expression with ghost attributes, or a ghost statement's expression.
    /// `ty` is the type it must have (if any).
    Expr { expr: &'tcx hir::Expr<'tcx>, ty: Option<Ty<'tcx>> },
    /// The arguments of a call to a ghost function, along with the formal parameter types
    CallArgs { args: Vec<(&'tcx hir::Expr<'tcx>, Ty<'tcx>)> },
    /// A `let` statement with ghost attributes (whose variables are already declared)
    Let { local: &'tcx hir::LetStmt<'tcx> },
}

impl<'tcx> VerusTypeckState<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> Self {
        let pure_spec_detection = identify_ghost_code::get_ghost_detection_ctxt();
        let ghost_detection = pure_spec_detection.clone().filter(|gd| {
            // Note: since this body is a typeck root (not a closure), it is ghost only if it
            // belongs to a ghost item, or it is nested inside ghost code (e.g., an array length).
            // Type-checking results aren't available, so we can only use the calls whose
            // callee is known before type-checking (this doesn't matter for the
            // bodies that this applies to, like array lengths).
            !gd.body_is_ghost(tcx, def_id, identify_ghost_code::resolved_path_callee)
        });
        VerusTypeckState {
            ghost_detection,
            pure_spec_detection,
            checking_ghost: Cell::new(false),
            deferred: RefCell::new(Vec::new()),
            ghost_nodes: RefCell::new(HirIdSet::default()),
            ghost_callee_args: RefCell::new(Vec::new()),
            ghost_vars: RefCell::new(HirIdMap::default()),
            closure_spec_places: RefCell::new(Default::default()),
        }
    }
}

impl<'a, 'tcx> FnCtxt<'a, 'tcx> {
    /// Returns Some if we're in the first phase, and ghost code needs to be delayed
    fn verus_ghost_detection(&self) -> Option<&'a GhostDetectionCtxt> {
        let verus = &self.root_ctxt.verus;
        if verus.checking_ghost.get() { None } else { verus.ghost_detection.as_deref() }
    }

    /// Are we type-checking delayed ghost code? (i.e., the second phase)
    pub(crate) fn verus_checking_ghost(&self) -> bool {
        self.root_ctxt.verus.checking_ghost.get()
    }

    /// Is this a node whose type-checking was delayed, and hasn't happened yet?
    /// (For a call to a ghost function, this means its arguments haven't been type-checked.)
    pub(crate) fn verus_is_unchecked_ghost(&self, hir_id: HirId) -> bool {
        let verus = &self.root_ctxt.verus;
        !verus.checking_ghost.get() && verus.ghost_nodes.borrow().contains(&hir_id)
    }

    fn verus_defer(&self, hir_id: HirId, kind: DeferredGhostKind<'tcx>) {
        let verus = &self.root_ctxt.verus;
        let ret_ty = self.ret_coercion.as_ref().and_then(|ret_coercion| {
            ret_coercion.try_borrow().ok().map(|ret_coercion| ret_coercion.expected_ty())
        });
        verus.deferred.borrow_mut().push(DeferredGhost {
            body_def_id: self.body_def_id,
            param_env: self.param_env,
            ret_ty,
            kind,
        });
        verus.ghost_nodes.borrow_mut().insert(hir_id);
    }

    /// If `expr` has ghost attributes, delay type-checking it, and return its type,
    /// which must be `()` (e.g., for a `proof { ... }` block).
    pub(crate) fn verus_try_defer_ghost_expr(
        &self,
        expr: &'tcx hir::Expr<'tcx>,
    ) -> Option<Ty<'tcx>> {
        let gd = self.verus_ghost_detection()?;
        // We don't know the callee yet (that's handled by `verus_try_defer_ghost_call_args`)
        if !gd.is_ghost_expr(self.tcx, expr, None) {
            return None;
        }
        let ty = self.tcx.types.unit;
        self.verus_defer(expr.hir_id, DeferredGhostKind::Expr { expr, ty: Some(ty) });
        Some(ty)
    }

    /// If this is a call to a ghost function, delay type-checking the arguments,
    /// and return true. (The callee has already been type-checked at this point.)
    pub(crate) fn verus_try_defer_ghost_call_args(
        &self,
        call_expr: &'tcx hir::Expr<'tcx>,
        fn_id: SplatLoweringInfo<'tcx>,
        formal_input_tys: &[Ty<'tcx>],
        provided_args: &'tcx [hir::Expr<'tcx>],
        c_variadic: bool,
        tuple_arguments: TupleArgumentsFlag,
    ) -> bool {
        let Some(gd) = self.verus_ghost_detection() else {
            return false;
        };
        let SplatLoweringInfo::FnDef(def_id) = fn_id else {
            return false;
        };
        if !gd.is_ghost_expr(self.tcx, call_expr, Some(def_id)) {
            return false;
        }
        if let hir::ExprKind::MethodCall(..) = call_expr.kind {
            // We identify ghost code before type-checking it, which relies on the calls
            // to ghost functions being resolvable without type-checking (see `erase_call_fns`).
            span_bug!(
                call_expr.span,
                "verus: the ghost function {} cannot be called as a method",
                self.tcx.def_path_str(def_id)
            );
        }
        if c_variadic
            || tuple_arguments != TupleArgumentsFlag::DontTupleArguments
            || formal_input_tys.len() != provided_args.len()
        {
            // This isn't expected for ghost functions; we let rustc report any errors
            return false;
        }
        let args = provided_args.iter().zip(formal_input_tys.iter().copied()).collect();
        self.verus_defer(call_expr.hir_id, DeferredGhostKind::CallArgs { args });
        if let hir::ExprKind::Call(callee, _) = call_expr.kind
            && let Some(callee_ty) = self.typeck_results.borrow().node_type_opt(callee.hir_id)
            && let ty::FnDef(_, callee_args) = *callee_ty.kind()
        {
            self.root_ctxt.verus.ghost_callee_args.borrow_mut().push(callee_args.skip_binder());
        }
        true
    }

    /// A variable declared by a delayed ghost `let` statement can't be used in non-ghost code.
    /// (Its type isn't known until the ghost code is type-checked; Verus's mode checking
    /// would reject this use anyway.) If `qpath` refers to such a variable, report an error.
    pub(crate) fn verus_check_ghost_var_use(
        &self,
        qpath: &'tcx hir::QPath<'tcx>,
        expr: &'tcx hir::Expr<'tcx>,
    ) -> Option<ErrorGuaranteed> {
        self.verus_ghost_detection()?;
        let hir::QPath::Resolved(None, path) = qpath else {
            return None;
        };
        let Res::Local(var_id) = path.res else {
            return None;
        };
        let mode = *self.root_ctxt.verus.ghost_vars.borrow().get(&var_id)?;
        let mode = mode.or_else(|| self.verus_unwrapped_param_mode(var_id));
        let msg = match mode {
            Some(GhostVarMode::Spec) => "cannot access spec-mode place in executable context",
            Some(GhostVarMode::Proof) => "cannot access proof-mode place in executable context",
            None => "cannot access spec-mode or proof-mode place in executable context",
        };
        Some(self.dcx().struct_span_err(expr.span, msg).emit_err())
    }

    /// The mode of a variable `x` declared for a `Ghost(x)` or `Tracked(x)` parameter.
    /// The macro-generated encoding is (see `pre_header.rs` in rust_verify):
    /// ```ignore
    /// fn f(verus_tmp_x: Tracked<T>) {
    ///     #[verus::internal(header_unwrap_parameter)] let x;
    ///     #[verus::internal(proof_block)] { x = verus_tmp_x.get() };
    /// ```
    /// so the mode is determined by the type of the parameter (`Ghost` or `Tracked`).
    fn verus_unwrapped_param_mode(&self, var_id: HirId) -> Option<GhostVarMode> {
        let tcx = self.tcx;
        let gd = self.root_ctxt.verus.ghost_detection.as_deref()?;
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(var_id) else {
            return None;
        };
        let hir::Node::Block(block) = tcx.parent_hir_node(tcx.parent_hir_id(local.hir_id)) else {
            return None;
        };
        let idx = block.stmts.iter().position(
            |stmt| matches!(stmt.kind, hir::StmtKind::Let(l) if l.hir_id == local.hir_id),
        )?;
        let next = block.stmts.get(idx + 1)?;
        let (hir::StmtKind::Semi(e) | hir::StmtKind::Expr(e)) = next.kind else {
            return None;
        };
        let hir::ExprKind::Block(proof_block, _) = e.kind else {
            return None;
        };
        let assign = proof_block.expr.or_else(|| match proof_block.stmts.first()?.kind {
            hir::StmtKind::Semi(e) | hir::StmtKind::Expr(e) => Some(e),
            _ => None,
        })?;
        let hir::ExprKind::Assign(_, rhs, _) = assign.kind else {
            return None;
        };
        let hir::ExprKind::MethodCall(_, rcvr, _, _) = rhs.kind else {
            return None;
        };
        let hir::ExprKind::Path(hir::QPath::Resolved(None, path)) = rcvr.kind else {
            return None;
        };
        let Res::Local(param_id) = path.res else {
            return None;
        };
        let param_ty = self.deeply_resolve_ignoring_regions(self.local_ty(rcvr.span, param_id));
        match param_ty.kind() {
            ty::Adt(adt, _) if adt.did() == gd.ghost_struct_def_id => Some(GhostVarMode::Spec),
            ty::Adt(adt, _) if adt.did() == gd.tracked_struct_def_id => Some(GhostVarMode::Proof),
            _ => None,
        }
    }

    /// Is `vid` related (by equality or subtyping) to a type argument of a delayed call to a
    /// ghost function (e.g., the `A` of `ghost_exec<A>`, which is used for `Ghost(...)`)?
    /// Such a type is only determined by ghost code (the call's arguments), unless the non-ghost
    /// code determines it. (This is only used for diagnostics.)
    fn verus_is_ghost_callee_ty_var(&self, vid: TyVid) -> bool {
        if self.verus_ghost_detection().is_none() {
            return false;
        }
        let root = |vid| self.verus_ty_var_root(vid);
        let vid_root = root(vid);
        self.root_ctxt.verus.ghost_callee_args.borrow().iter().any(|args| {
            args.types().any(|ty| {
                self.deeply_resolve_ignoring_regions(ty).walk().any(|arg| {
                    matches!(arg.as_type().map(|t| *t.kind()),
                        Some(ty::Infer(ty::TyVar(v))) if root(v) == vid_root)
                })
            })
        })
    }

    /// Report an error for a type that must be known, but is only determined by ghost code
    /// (see `verus_is_ghost_callee_ty_var`). Returns None if this doesn't apply to `ty`.
    fn verus_report_ghost_determined_type(
        &self,
        sp: Span,
        ty: ty::Term<'tcx>,
    ) -> Option<ErrorGuaranteed> {
        let ty::Infer(ty::TyVar(vid)) = *self.shallow_resolve(ty.as_type()?).kind() else {
            return None;
        };
        if !self.verus_is_ghost_callee_ty_var(vid) {
            return None;
        }
        let mut err = self.dcx().struct_span_err(
            sp,
            "type annotations needed: this type is only determined by ghost code",
        );
        err.note(
            "Verus type-checks ghost code after non-ghost code, \
             so ghost code cannot determine the types of non-ghost code",
        );
        Some(err.emit_err())
    }

    /// If `ty` must be known at this point, but it is only determined by ghost code,
    /// report an error explaining this.
    pub(crate) fn verus_ghost_type_must_be_known(
        &self,
        sp: Span,
        ty: Ty<'tcx>,
    ) -> Option<ErrorGuaranteed> {
        self.verus_report_ghost_determined_type(sp, ty.into())
    }

    /// If `local` is a ghost `let` statement, declare its variables, delay type-checking the rest,
    /// and return true.
    pub(crate) fn verus_try_defer_ghost_let(&self, local: &'tcx hir::LetStmt<'tcx>) -> bool {
        let Some(gd) = self.verus_ghost_detection() else {
            return false;
        };
        let callee = identify_ghost_code::resolved_path_callee;
        if !gd.is_ghost_let(self.tcx, local, callee) {
            return false;
        }
        // Declare the variables now, in case non-ghost code refers to them
        // (which is reported by `verus_check_ghost_var_use`)
        GatherLocalsVisitor::gather_from_local(self, local);
        let mode = gd.ghost_let_var_mode(self.tcx, local, callee);
        local.pat.each_binding(|_, hir_id, _, _| {
            self.root_ctxt.verus.ghost_vars.borrow_mut().insert(hir_id, mode);
        });
        self.verus_defer(local.hir_id, DeferredGhostKind::Let { local });
        true
    }

    /// If `stmt` is a ghost statement `f(...);` (see `is_ghost_stmt`), delay type-checking it,
    /// and return true. (Ghost `let` statements are handled by `verus_try_defer_ghost_let`.)
    pub(crate) fn verus_try_defer_ghost_expr_stmt(&self, stmt: &'tcx hir::Stmt<'tcx>) -> bool {
        let Some(gd) = self.verus_ghost_detection() else {
            return false;
        };
        let (expr, ty) = match stmt.kind {
            hir::StmtKind::Semi(e) => (e, None),
            hir::StmtKind::Expr(e) => (e, Some(self.tcx.types.unit)),
            hir::StmtKind::Let(_) | hir::StmtKind::Item(_) => return false,
        };
        if !gd.is_ghost_stmt(self.tcx, stmt, identify_ghost_code::resolved_path_callee) {
            return false;
        }
        self.verus_defer(expr.hir_id, DeferredGhostKind::Expr { expr, ty });
        true
    }

    /// Called after the first phase (i.e., when all the non-ghost code has been type-checked).
    /// Finishes type inference for the non-ghost code and then type-checks the ghost code.
    pub(crate) fn verus_check_deferred_ghost_code(&mut self, body: &'tcx hir::Body<'tcx>) {
        let verus = &self.root_ctxt.verus;
        assert!(!verus.checking_ghost.get());
        if verus.deferred.borrow().is_empty() {
            // There's no ghost code, so we don't need to change anything
            return;
        }

        // Finish type inference for the non-ghost code, following the steps performed
        // at the end of type-checking (see `typeck_with_inspect`)
        self.check_repeat_exprs();
        self.type_inference_fallback();
        self.check_casts();
        self.select_obligations_where_possible(|_| {});

        if self.tainted_by_errors().is_none() {
            self.verus_check_non_ghost_types_resolved(body);
        }

        // Type-check the ghost code
        verus.checking_ghost.set(true);
        let deferred = std::mem::take(&mut *verus.deferred.borrow_mut());
        for DeferredGhost { body_def_id, param_env, ret_ty, kind } in deferred {
            let mut fcx = FnCtxt::new(self.root_ctxt, param_env, body_def_id);
            fcx.ret_coercion = ret_ty.map(|ret_ty| RefCell::new(CoerceMany::new(ret_ty)));
            match kind {
                DeferredGhostKind::Expr { expr, ty: Some(ty) } => {
                    let expr_ty = fcx.check_expr_with_hint(expr, ty);
                    fcx.demand_coerce(expr, expr_ty, ty, None, AllowTwoPhase::No);
                }
                DeferredGhostKind::Expr { expr, ty: None } => {
                    fcx.check_expr(expr);
                }
                DeferredGhostKind::CallArgs { args } => {
                    // Following `check_argument_types`
                    for (arg, formal_ty) in args {
                        let checked_ty = fcx.check_expr_with_hint(arg, formal_ty);
                        fcx.demand_coerce(arg, checked_ty, formal_ty, None, AllowTwoPhase::Yes);
                    }
                }
                DeferredGhostKind::Let { local } => {
                    // Following `check_decl_local`
                    let ty = fcx.check_decl(local.into());
                    fcx.write_ty(local.hir_id, ty);
                }
            }
        }
        assert!(verus.deferred.borrow().is_empty());
    }

    /// The representative of all type variables related to `vid` by equality or subtyping
    /// (e.g., `let x = e;` makes `x: ?T2`, where `?T1 <: ?T2` for `e: ?T1`)
    fn verus_ty_var_root(&self, vid: TyVid) -> TyVid {
        self.sub_unification_table_root_var(self.root_var(vid))
    }

    /// The roots (see `verus_ty_var_root`) of the unresolved type variables in the types of
    /// nodes marked with `ghost_determined_type` (see `is_ghost_determined_type_attrs`)
    fn verus_ghost_determined_type_vars(&self, body: &'tcx hir::Body<'tcx>) -> FxHashSet<TyVid> {
        let Some(gd) = self.verus_ghost_detection() else {
            return FxHashSet::default();
        };
        struct MarkedVisitor<'a, 'b, 'tcx> {
            fcx: &'a FnCtxt<'b, 'tcx>,
            gd: &'a GhostDetectionCtxt,
            tys: Vec<Ty<'tcx>>,
        }
        impl<'a, 'b, 'tcx> Visitor<'tcx> for MarkedVisitor<'a, 'b, 'tcx> {
            type NestedFilter = nested_filter::OnlyBodies;

            fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
                self.fcx.tcx
            }

            fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
                if self.gd.has_ghost_determined_type(self.fcx.tcx, expr.hir_id) {
                    self.tys.extend(self.fcx.node_ty_opt(expr.hir_id));
                }
                intravisit::walk_expr(self, expr);
            }

            fn visit_local(&mut self, local: &'tcx hir::LetStmt<'tcx>) {
                if self.gd.has_ghost_determined_type(self.fcx.tcx, local.hir_id) {
                    local.pat.each_binding(|_, hir_id, _, _| {
                        self.tys.extend(self.fcx.node_ty_opt(hir_id));
                    });
                }
                intravisit::walk_local(self, local);
            }
        }
        let mut visitor = MarkedVisitor { fcx: self, gd, tys: vec![] };
        visitor.visit_body(body);
        let mut vars = FxHashSet::default();
        for ty in visitor.tys {
            for arg in self.deeply_resolve_ignoring_regions(ty).walk() {
                if let Some(t) = arg.as_type()
                    && let ty::Infer(ty::TyVar(vid)) = *t.kind()
                {
                    vars.insert(self.verus_ty_var_root(vid));
                }
            }
        }
        vars
    }

    /// Check that all non-ghost code has fully resolved types
    /// (except as allowed by `verus_ghost_determined_type_vars`)
    fn verus_check_non_ghost_types_resolved(&self, body: &'tcx hir::Body<'tcx>) {
        let verus = &self.root_ctxt.verus;
        let exempt_vars = self.verus_ghost_determined_type_vars(body);
        let ghost_nodes = verus.ghost_nodes.borrow();
        let mut visitor =
            NonGhostTypesVisitor { fcx: self, ghost_nodes: &ghost_nodes, exempt_vars, done: false };
        visitor.visit_body(body);
    }
}

/// Visits all the non-ghost code in a body, checking that the types are resolved.
/// Stops at the first error.
struct NonGhostTypesVisitor<'a, 'b, 'tcx> {
    fcx: &'a FnCtxt<'b, 'tcx>,
    ghost_nodes: &'a HirIdSet,
    /// See `verus_ghost_determined_type_vars`
    exempt_vars: FxHashSet<TyVid>,
    done: bool,
}

impl<'a, 'b, 'tcx> NonGhostTypesVisitor<'a, 'b, 'tcx> {
    fn check_node(&mut self, hir_id: HirId, span: Span) {
        if self.done {
            return;
        }
        let fcx = self.fcx;
        let (ty, args) = {
            let typeck_results = fcx.typeck_results.borrow();
            (typeck_results.node_type_opt(hir_id), typeck_results.node_args_opt(hir_id))
        };
        // (The exemption doesn't apply to type arguments, which determine which code is run)
        let no_exempt_vars = FxHashSet::default();
        let tys = ty
            .into_iter()
            .map(|ty| (GenericArg::from(ty), &self.exempt_vars))
            .chain(args.into_iter().flatten().map(|arg| (arg, &no_exempt_vars)));
        for (arg, exempt_vars) in tys {
            let arg = fcx.deeply_resolve_ignoring_regions(arg);
            if !arg.has_non_region_infer() {
                continue;
            }
            let mut finder = FindUnresolved { fcx, exempt_vars };
            if let ControlFlow::Break(unresolved) = arg.visit_with(&mut finder) {
                if fcx.verus_report_ghost_determined_type(span, unresolved).is_none() {
                    fcx.err_ctxt()
                        .emit_inference_failure_err(
                            fcx.body_def_id,
                            span,
                            unresolved,
                            TypeAnnotationNeeded::E0282,
                            true,
                        )
                        .emit();
                }
                self.done = true;
                return;
            }
        }
    }
}

impl<'a, 'b, 'tcx> Visitor<'tcx> for NonGhostTypesVisitor<'a, 'b, 'tcx> {
    // Visit closure bodies (which are type-checked along with this body)
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.fcx.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        if self.done || self.ghost_nodes.contains(&expr.hir_id) {
            return;
        }
        // Check the subexpressions first, so that we report the innermost error
        intravisit::walk_expr(self, expr);
        self.check_node(expr.hir_id, expr.span);
    }

    fn visit_pat(&mut self, pat: &'tcx hir::Pat<'tcx>) {
        if self.done {
            return;
        }
        intravisit::walk_pat(self, pat);
        self.check_node(pat.hir_id, pat.span);
    }

    fn visit_local(&mut self, local: &'tcx hir::LetStmt<'tcx>) {
        if self.done || self.ghost_nodes.contains(&local.hir_id) {
            return;
        }
        intravisit::walk_local(self, local);
    }
}

/// Finds an unresolved inference variable (other than the exempt ones)
struct FindUnresolved<'a, 'b, 'tcx> {
    fcx: &'a FnCtxt<'b, 'tcx>,
    exempt_vars: &'a FxHashSet<TyVid>,
}

impl<'a, 'b, 'tcx> TypeVisitor<TyCtxt<'tcx>> for FindUnresolved<'a, 'b, 'tcx> {
    type Result = ControlFlow<ty::Term<'tcx>>;

    fn visit_ty(&mut self, t: Ty<'tcx>) -> Self::Result {
        let t = self.fcx.shallow_resolve(t);
        if !t.has_non_region_infer() {
            return ControlFlow::Continue(());
        }
        match *t.kind() {
            ty::Infer(ty::TyVar(vid))
                if self.exempt_vars.contains(&self.fcx.verus_ty_var_root(vid)) =>
            {
                ControlFlow::Continue(())
            }
            ty::Infer(_) => ControlFlow::Break(t.into()),
            ty::Closure(_, args) => {
                // The closure kind and the captures are only determined by closure analysis,
                // after type-checking. The captures' types are checked separately.
                let args = args.as_closure();
                args.parent_args().visit_with(self)?;
                args.sig_as_fn_ptr_ty().visit_with(self)
            }
            // Similarly, these contain information determined after type-checking
            ty::CoroutineClosure(..) | ty::Coroutine(..) | ty::CoroutineWitness(..) => {
                ControlFlow::Continue(())
            }
            _ => t.super_visit_with(self),
        }
    }

    fn visit_const(&mut self, c: ty::Const<'tcx>) -> Self::Result {
        let c = self.fcx.shallow_resolve_const(c);
        match c.kind() {
            ty::ConstKind::Infer(_) => ControlFlow::Break(c.into()),
            _ => c.super_visit_with(self),
        }
    }
}

/*////// Closure captures

The capture set of a closure is computed during type-checking (in upvar.rs), since it influences
the closure's type. Verus computes the capture set without pure spec code
(see `pure_spec_fns` in identify_ghost_code), so that a variable that is only used in
pure spec code (e.g., in an `assert`) isn't captured. Pure spec code is erased entirely
for lifetime checking, so the closure body's MIR never refers to such a variable.
(Variables used by other ghost code, e.g., `let ghost a = b;`, are still captured.)

For time-travel prevention, the rustc_mir_build fork still needs the places used by the
closure's pure spec code (the "spec captures"), which it checks against their shadow variables
at the point where the closure is created. These are computed by a second pass of the
ExprUseVisitor that only visits pure spec code (including the spec captures of nested closures),
skipping uses that don't need time-travel checks (see `no_shadow_check_fns` in identify_ghost_code),
minimized in the same way as captures, and recorded in `identify_ghost_code`'s side table.
*/

/// How the ExprUseVisitor treats pure spec code
pub(crate) enum PureSpecMode {
    /// Don't visit pure spec code (to compute a closure's captures)
    Skip(Arc<GhostDetectionCtxt>),
    /// Visit only pure spec code (to compute a closure's spec captures). The counter is the number
    /// of enclosing pure spec calls; `PureSpecOnlyDelegate` only forwards uses when it's nonzero.
    Only(Arc<GhostDetectionCtxt>, Rc<Cell<u32>>),
}

/// What the ExprUseVisitor should do with an expression (see `PureSpecMode`)
pub(crate) enum PureSpecAction {
    Visit,
    Skip,
    /// Visit the expression, counting it as an enclosing pure spec call
    EnterPureSpec,
}

impl PureSpecMode {
    pub(crate) fn action<'tcx>(
        &self,
        typeck_results: &ty::TypeckResults<'tcx>,
        expr: &hir::Expr<'_>,
    ) -> PureSpecAction {
        let callee = identify_ghost_code::expr_callee(typeck_results, expr);
        match self {
            PureSpecMode::Skip(gd) if gd.is_pure_spec_call(callee) => PureSpecAction::Skip,
            PureSpecMode::Skip(_) => PureSpecAction::Visit,
            // Uses in `old(...)` etc. don't need time-travel checks, so they aren't spec captures
            PureSpecMode::Only(gd, _) if gd.is_no_shadow_check_call(callee) => PureSpecAction::Skip,
            PureSpecMode::Only(gd, _) if gd.is_pure_spec_call(callee) => {
                PureSpecAction::EnterPureSpec
            }
            PureSpecMode::Only(_, _) => PureSpecAction::Visit,
        }
    }
}

/// A delegate that only forwards uses inside pure spec code (see `PureSpecMode::Only`)
pub(crate) struct PureSpecOnlyDelegate<D> {
    pub(crate) inner: D,
    pub(crate) depth: Rc<Cell<u32>>,
}

impl<D> PureSpecOnlyDelegate<D> {
    fn active(&self) -> bool {
        self.depth.get() > 0
    }
}

impl<'tcx, D: Delegate<'tcx>> Delegate<'tcx> for PureSpecOnlyDelegate<D> {
    fn consume(&mut self, place_with_id: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        if self.active() {
            self.inner.consume(place_with_id, diag_expr_id)
        }
    }

    fn use_cloned(&mut self, place_with_id: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        if self.active() {
            self.inner.use_cloned(place_with_id, diag_expr_id)
        }
    }

    fn borrow(
        &mut self,
        place_with_id: &PlaceWithHirId<'tcx>,
        diag_expr_id: HirId,
        bk: ty::BorrowKind,
    ) {
        if self.active() {
            self.inner.borrow(place_with_id, diag_expr_id, bk)
        }
    }

    fn copy(&mut self, place_with_id: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        if self.active() {
            self.inner.copy(place_with_id, diag_expr_id)
        }
    }

    fn mutate(&mut self, assignee_place: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        if self.active() {
            self.inner.mutate(assignee_place, diag_expr_id)
        }
    }

    fn bind(&mut self, binding_place: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        if self.active() {
            self.inner.bind(binding_place, diag_expr_id)
        }
    }

    fn fake_read(
        &mut self,
        place_with_id: &PlaceWithHirId<'tcx>,
        cause: FakeReadCause,
        diag_expr_id: HirId,
    ) {
        if self.active() {
            self.inner.fake_read(place_with_id, cause, diag_expr_id)
        }
    }
}

impl<'a, 'tcx> FnCtxt<'a, 'tcx> {
    /// The mode for computing a closure's captures (None if there's no ghost code to skip)
    pub(crate) fn verus_capture_pure_spec_mode(&self) -> Option<PureSpecMode> {
        self.root_ctxt.verus.pure_spec_detection.clone().map(PureSpecMode::Skip)
    }

    /// The mode for computing a closure's spec captures, with the counter for
    /// `PureSpecOnlyDelegate` (None if there's no ghost code)
    pub(crate) fn verus_spec_capture_pure_spec_mode(
        &self,
    ) -> Option<(PureSpecMode, Rc<Cell<u32>>)> {
        let gd = self.root_ctxt.verus.pure_spec_detection.clone()?;
        let depth = Rc::new(Cell::new(0));
        Some((PureSpecMode::Only(gd, depth.clone()), depth))
    }

    /// The variables used by a closure body (including nested closures) outside of pure spec code.
    /// Returns None if pure spec code isn't skipped (see `verus_capture_pure_spec_mode`).
    /// (This is used when precise captures are disabled, i.e., before edition 2021,
    /// where every variable mentioned in the body is captured.)
    pub(crate) fn verus_vars_used_outside_pure_spec(
        &self,
        body: &'tcx hir::Body<'tcx>,
    ) -> Option<FxHashSet<HirId>> {
        let gd = self.root_ctxt.verus.pure_spec_detection.clone()?;
        struct VarsVisitor<'a, 'b, 'tcx> {
            fcx: &'a FnCtxt<'b, 'tcx>,
            gd: &'a GhostDetectionCtxt,
            vars: FxHashSet<HirId>,
        }
        impl<'a, 'b, 'tcx> Visitor<'tcx> for VarsVisitor<'a, 'b, 'tcx> {
            type NestedFilter = nested_filter::OnlyBodies;

            fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
                self.fcx.tcx
            }

            fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
                let callee =
                    identify_ghost_code::expr_callee(&self.fcx.typeck_results.borrow(), expr);
                if self.gd.is_pure_spec_call(callee) {
                    return;
                }
                if let hir::ExprKind::Path(hir::QPath::Resolved(None, path)) = expr.kind
                    && let Res::Local(var_id) = path.res
                {
                    self.vars.insert(var_id);
                }
                intravisit::walk_expr(self, expr);
            }
        }
        let mut visitor = VarsVisitor { fcx: self, gd: &gd, vars: FxHashSet::default() };
        visitor.visit_body(body);
        Some(visitor.vars)
    }

    /// The spec captures of the closures directly nested in a closure body, restricted to
    /// variables from outside the (outer) closure, as places relative to the outer closure
    pub(crate) fn verus_nested_closure_spec_places(
        &self,
        closure_def_id: LocalDefId,
        body: &'tcx hir::Body<'tcx>,
    ) -> Vec<Place<'tcx>> {
        struct ClosuresVisitor {
            closures: Vec<LocalDefId>,
        }
        impl<'tcx> Visitor<'tcx> for ClosuresVisitor {
            // (by default, nested bodies aren't visited)
            fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
                if let hir::ExprKind::Closure(closure) = expr.kind {
                    self.closures.push(closure.def_id);
                }
                intravisit::walk_expr(self, expr);
            }
        }
        let mut visitor = ClosuresVisitor { closures: vec![] };
        visitor.visit_body(body);
        let Some(upvars) = self.tcx.upvars_mentioned(closure_def_id) else {
            return vec![];
        };
        let spec_places = self.root_ctxt.verus.closure_spec_places.borrow();
        let mut places = vec![];
        for nested in visitor.closures {
            for place in spec_places.get(&nested).into_iter().flatten() {
                let PlaceBase::Upvar(upvar_id) = place.base else { continue };
                let var_id = upvar_id.var_path.hir_id;
                if upvars.contains_key(&var_id) {
                    let base = PlaceBase::Upvar(ty::UpvarId::new(var_id, closure_def_id));
                    places.push(Place { base, ..place.clone() });
                }
            }
        }
        places
    }

    /// Record the spec captures of a closure (see `identify_ghost_code::get_closure_spec_captures`)
    pub(crate) fn verus_set_closure_spec_captures(
        &self,
        closure_def_id: LocalDefId,
        min_captures: &ty::RootVariableMinCaptureList<'tcx>,
    ) {
        let places: Vec<Place<'tcx>> =
            min_captures.values().flatten().map(|captured| captured.place.clone()).collect();
        let captures = places
            .iter()
            .filter_map(|place| {
                let PlaceBase::Upvar(upvar_id) = place.base else { return None };
                let mut projections = vec![];
                for proj in place.projections.iter() {
                    match proj.kind {
                        ProjectionKind::Deref => projections.push(SpecCaptureProjection::Deref),
                        ProjectionKind::Field(field, variant) => {
                            projections.push(SpecCaptureProjection::Field(field, variant))
                        }
                        // (Captures are truncated at other projections; to be conservative,
                        // we truncate here too)
                        _ => break,
                    }
                }
                Some(SpecCapture { var_hir_id: upvar_id.var_path.hir_id, projections })
            })
            .collect();
        identify_ghost_code::set_closure_spec_captures(closure_def_id, captures);
        self.root_ctxt.verus.closure_spec_places.borrow_mut().insert(closure_def_id, places);
    }
}

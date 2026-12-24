//! Syntactic identification of ghost code.
//!
//! Some parts of the Verus pipeline need to know which code is ghost (spec or proof) code
//! *before* Verus's mode checking runs. This crate identifies ghost code purely
//! syntactically, via a fixed set of functions (e.g., `assert`, `requires`) and attributes
//! (e.g., the attribute on a `proof { ... }` block or on a ghost variable declaration).
//! It is shared by:
//!
//!  - the rustc_mir_build fork, which uses it to build MIR in "full erasure" mode
//!    (for const evaluation) and to avoid emitting drops for ghost code, and
//!  - the rustc_hir_typeck fork, which uses it to type-check ghost code only after
//!    all the non-ghost code has been type-checked (so that ghost code cannot influence
//!    the types of non-ghost code).
//!
//! The criteria are:
//!  - A call to any function in `erase_call_fns` is ghost code, along with all its arguments.
//!  - Any expression with ghost attributes (e.g., a proof block) is ghost code.
//!  - Any `let` statement with ghost attributes is ghost code.
//!  - A statement `let PATTERN = f(...);` or `f(...);` is ghost code (the entire statement)
//!    if `f` is in `ghost_stmt_fns` (the functions that begin and end an invariant block
//!    or an atomic update block).
//!  - Any function or const with ghost attributes (e.g., spec mode) has an entirely ghost body.
//!  - Any subexpression of ghost code is ghost code.

#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir as hir;
use rustc_hir::HirId;
use rustc_hir::def::Res;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::ty::{self, TyCtxt, TyKind};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, RwLock};

/// Information used to identify ghost code syntactically (see the crate documentation).
pub struct GhostDetectionCtxt {
    /// Calls to these functions are ghost code. These are the functions that mark the boundary
    /// between non-ghost code and ghost code (e.g., `assert`, `requires`, or `ghost_exec`,
    /// which is used for `Ghost(...)`); functions that only appear inside ghost code anyway
    /// (e.g., `Ghost::view`) aren't needed.
    /// These must not be callable with method-call syntax: the rustc_hir_typeck fork needs to
    /// identify ghost code before type-checking it, but a method can only be resolved by
    /// type-checking its receiver. (The fork checks this.)
    pub erase_call_fns: HashSet<DefId>,
    /// A statement `let PATTERN = f(...);` or `f(...);` where `f` is one of these functions
    /// is ghost code (the entire statement, including the variables declared by the pattern).
    /// These are the functions that begin and end an invariant block
    /// (`open_atomic_invariant_begin`, `open_local_invariant_begin`, and `open_invariant_end`)
    /// or an atomic update block (`try_open_atomic_update_begin`, `bind_lifetime_internal`,
    /// and `try_open_atomic_update_end`).
    pub ghost_stmt_fns: HashSet<DefId>,
    /// Calls to these functions are "pure spec code": the call and all its arguments are
    /// spec code with no possible side effects, which is erased entirely for lifetime checking.
    /// (These are the functions recorded with `record_spec_fn_pure_args_only` or
    /// `record_loop_spec` in rust_verify, e.g., `assert`, `requires`, `forall`, or `invariant`.)
    /// This is a subset of ghost code. The rustc_hir_typeck fork's closure capture analysis
    /// skips pure spec code, so that it doesn't cause variables to be captured.
    pub pure_spec_fns: HashSet<DefId>,
    /// Uses of variables inside calls to these functions don't need time-travel checks
    /// (`old`, `after_borrow`, `has_resolved`, `final`, and `mut_ref_future`; these correspond to `in_old` and
    /// `in_explicit_prophecy_node` in rust_verify), so they don't count as spec captures.
    pub no_shadow_check_fns: HashSet<DefId>,
    pub ghost_struct_def_id: DefId,
    pub tracked_struct_def_id: DefId,
    pub ghost_assume_new_fn_def_id: DefId,
    pub tracked_assume_new_fn_def_id: DefId,
    /// Returns true if the attributes (on an expression, let statement, or item)
    /// indicate that the node is ghost code.
    pub is_ghost_attrs: fn(&[rustc_hir::Attribute]) -> bool,
    /// For a ghost `let` statement, the mode of the variables it declares,
    /// if the attributes determine it
    pub ghost_var_mode: fn(&[rustc_hir::Attribute]) -> Option<GhostVarMode>,
    /// Returns true if the attributes (on an expression, or a non-ghost let statement) indicate
    /// that the type of the expression (or of the variables declared by the let statement)
    /// may be determined by ghost code. Such a value may only be used by ghost code.
    /// (This is used by vstd's `try_open_atomic_update!` macro, whose result is only
    /// related to the atomic update's type by ghost code.)
    pub is_ghost_determined_type_attrs: fn(&[rustc_hir::Attribute]) -> bool,
}

/// The mode of a variable declared by a ghost `let` statement
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GhostVarMode {
    Spec,
    Proof,
}

/// Used to communicate the GhostDetectionCtxt. This needs to be set before rustc's type-checking.
static GHOST_DETECTION_CTXT: RwLock<Option<Arc<GhostDetectionCtxt>>> = RwLock::new(None);

pub fn set_ghost_detection_ctxt(gd: Arc<GhostDetectionCtxt>) {
    let v: &mut Option<Arc<GhostDetectionCtxt>> = &mut GHOST_DETECTION_CTXT.write().unwrap();
    if v.is_some() {
        panic!("GHOST_DETECTION_CTXT has already been set");
    }
    *v = Some(gd);
}

/// Returns None if there is no ghost code to identify (e.g., there's no verus_builtin crate)
pub fn get_ghost_detection_ctxt() -> Option<Arc<GhostDetectionCtxt>> {
    GHOST_DETECTION_CTXT.read().unwrap().clone()
}

impl GhostDetectionCtxt {
    /// Is a call to the given function ghost code?
    pub fn is_ghost_callee(&self, def_id: DefId) -> bool {
        self.erase_call_fns.contains(&def_id)
    }

    /// Is the given expression a call to a pure spec function (see `pure_spec_fns`)?
    /// `callee` should be the function called by `expr`, if any (see `expr_callee`).
    pub fn is_pure_spec_call(&self, callee: Option<DefId>) -> bool {
        callee.is_some_and(|c| self.pure_spec_fns.contains(&c))
    }

    /// Is the given expression a call to a function in `no_shadow_check_fns`?
    /// `callee` should be the function called by `expr`, if any (see `expr_callee`).
    pub fn is_no_shadow_check_call(&self, callee: Option<DefId>) -> bool {
        callee.is_some_and(|c| self.no_shadow_check_fns.contains(&c))
    }

    /// Do the attributes of the given node (expression, let statement, or item) mark ghost code?
    pub fn has_ghost_attrs<'tcx>(&self, tcx: TyCtxt<'tcx>, hir_id: HirId) -> bool {
        (self.is_ghost_attrs)(tcx.hir_attrs(hir_id))
    }

    /// Do the attributes of the given node (expression or let statement) indicate that its type
    /// may be determined by ghost code? (See `is_ghost_determined_type_attrs`.)
    pub fn has_ghost_determined_type<'tcx>(&self, tcx: TyCtxt<'tcx>, hir_id: HirId) -> bool {
        (self.is_ghost_determined_type_attrs)(tcx.hir_attrs(hir_id))
    }

    /// Is the given expression ghost code? `callee` should be the function called by `expr`,
    /// if `expr` is a call (see `expr_callee`). Note that this only looks at the node itself;
    /// any subexpression of a ghost expression is also ghost code.
    pub fn is_ghost_expr<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        expr: &'tcx hir::Expr<'tcx>,
        callee: Option<DefId>,
    ) -> bool {
        self.has_ghost_attrs(tcx, expr.hir_id) || callee.is_some_and(|c| self.is_ghost_callee(c))
    }

    /// Is the given statement ghost code (the entire statement)?
    /// This is true for a ghost `let` statement (see `is_ghost_let`), and for a statement `f(...);`
    /// where `f` is in `ghost_stmt_fns`.
    /// `expr_callee` determines the function called by a call expression (see `expr_callee`).
    pub fn is_ghost_stmt<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        stmt: &'tcx hir::Stmt<'tcx>,
        expr_callee: impl Fn(&'tcx hir::Expr<'tcx>) -> Option<DefId>,
    ) -> bool {
        match stmt.kind {
            hir::StmtKind::Let(local) => self.is_ghost_let(tcx, local, expr_callee),
            hir::StmtKind::Expr(e) | hir::StmtKind::Semi(e) => {
                self.is_ghost_stmt_call(e, expr_callee)
            }
            hir::StmtKind::Item(_) => false,
        }
    }

    /// Is the given `let` statement ghost code (i.e., does it declare ghost variables)?
    /// This is true if it has ghost attributes, or if it is `let PATTERN = f(...);`
    /// where `f` is in `ghost_stmt_fns`.
    /// (Attributes on a `let` statement are shared between the `Stmt` and the `LetStmt`.)
    pub fn is_ghost_let<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        local: &'tcx hir::LetStmt<'tcx>,
        expr_callee: impl Fn(&'tcx hir::Expr<'tcx>) -> Option<DefId>,
    ) -> bool {
        self.has_ghost_attrs(tcx, local.hir_id)
            || local.init.is_some_and(|init| self.is_ghost_stmt_call(init, expr_callee))
    }

    /// Is `expr` a call to a function in `ghost_stmt_fns`?
    fn is_ghost_stmt_call<'tcx>(
        &self,
        expr: &'tcx hir::Expr<'tcx>,
        expr_callee: impl Fn(&'tcx hir::Expr<'tcx>) -> Option<DefId>,
    ) -> bool {
        expr_callee(expr).is_some_and(|c| self.ghost_stmt_fns.contains(&c))
    }

    /// For a ghost `let` statement (see `is_ghost_let`), the mode of the variables it declares,
    /// if it is determined by the attributes or by the function call.
    pub fn ghost_let_var_mode<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        local: &'tcx hir::LetStmt<'tcx>,
        expr_callee: impl Fn(&'tcx hir::Expr<'tcx>) -> Option<DefId>,
    ) -> Option<GhostVarMode> {
        (self.ghost_var_mode)(tcx.hir_attrs(local.hir_id)).or_else(|| {
            // The guard and the contents of an opened invariant or atomic update are tracked
            let call = local.init.is_some_and(|init| self.is_ghost_stmt_call(init, expr_callee));
            call.then_some(GhostVarMode::Proof)
        })
    }

    /// Is the entire body ghost code? This is true for ghost items (e.g., proof fns)
    /// and for closures (and other nested bodies) that are nested inside ghost code.
    /// `expr_callee` determines the function called by a call expression (see `expr_callee`).
    pub fn body_is_ghost<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        local_def_id: LocalDefId,
        expr_callee: impl Fn(&'tcx hir::Expr<'tcx>) -> Option<DefId>,
    ) -> bool {
        let hir_id = tcx.local_def_id_to_hir_id(local_def_id);
        let nodes =
            std::iter::once((hir_id, tcx.hir_node(hir_id))).chain(tcx.hir_parent_iter(hir_id));
        for (id, node) in nodes {
            match node {
                hir::Node::Expr(e) => {
                    if self.is_ghost_expr(tcx, e, expr_callee(e)) {
                        return true;
                    }
                }
                hir::Node::LetStmt(local) => {
                    if self.is_ghost_let(tcx, local, &expr_callee) {
                        return true;
                    }
                }
                hir::Node::Stmt(stmt) => {
                    if self.is_ghost_stmt(tcx, stmt, &expr_callee) {
                        return true;
                    }
                }
                hir::Node::Item(_)
                | hir::Node::ImplItem(_)
                | hir::Node::TraitItem(_)
                | hir::Node::ForeignItem(_) => {
                    return self.has_ghost_attrs(tcx, id);
                }
                _ => {}
            }
        }
        false
    }
}

/// The function called by the given expression, if it is a call to a known function
pub fn expr_callee<'tcx>(
    typeck_results: &ty::TypeckResults<'tcx>,
    expr: &hir::Expr<'_>,
) -> Option<DefId> {
    match &expr.kind {
        hir::ExprKind::Call(fun, _args) => {
            match typeck_results.node_type_opt(fun.hir_id).map(|ty| ty.kind()) {
                Some(TyKind::FnDef(def_id, _)) => Some(*def_id),
                _ => None,
            }
        }
        hir::ExprKind::MethodCall(..) => typeck_results.type_dependent_def_id(expr.hir_id),
        _ => None,
    }
}

/// The function called by the given expression, if it is a call to a function
/// given by a path that name resolution has already resolved (e.g., `f(x)` or `m::f(x)`).
/// Unlike `expr_callee`, this does not need type-checking results; it returns `None` for calls
/// that need type-checking to resolve (e.g., method calls and `T::f(x)`).
pub fn resolved_path_callee<'tcx>(expr: &'tcx hir::Expr<'tcx>) -> Option<DefId> {
    match &expr.kind {
        hir::ExprKind::Call(
            hir::Expr { kind: hir::ExprKind::Path(hir::QPath::Resolved(_, path)), .. },
            _args,
        ) => match path.res {
            Res::Def(_, def_id) => Some(def_id),
            _ => None,
        },
        _ => None,
    }
}

/*////// Spec captures of closures

The rustc_hir_typeck fork's closure capture analysis skips pure spec code (see `pure_spec_fns`),
so variables that are only used in pure spec code aren't captured.
However, for time-travel prevention, the rustc_mir_build fork still needs to know which places
the closure's pure spec code uses (the "spec captures"), so that it can check their shadow
variables at the point where the closure is created. (Uses inside `no_shadow_check_fns`, e.g.,
in `old(...)`, don't need these checks, so they don't count.) The typeck fork computes these (minimized in
the same way as the captures) and communicates them via this table.
*/

/// A projection in a spec capture
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecCaptureProjection {
    Deref,
    Field(FieldIdx, VariantIdx),
}

/// A place used by a closure's pure spec code, rooted at a variable from outside the closure
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecCapture {
    pub var_hir_id: HirId,
    pub projections: Vec<SpecCaptureProjection>,
}

static CLOSURE_SPEC_CAPTURES: RwLock<Option<HashMap<LocalDefId, Arc<Vec<SpecCapture>>>>> =
    RwLock::new(None);

pub fn set_closure_spec_captures(closure_def_id: LocalDefId, captures: Vec<SpecCapture>) {
    let map: &mut Option<HashMap<LocalDefId, Arc<Vec<SpecCapture>>>> =
        &mut CLOSURE_SPEC_CAPTURES.write().unwrap();
    map.get_or_insert_with(HashMap::new).insert(closure_def_id, Arc::new(captures));
}

/// The spec captures of the given closure (None if they weren't computed,
/// e.g., when there's no ghost code to identify)
pub fn get_closure_spec_captures(closure_def_id: LocalDefId) -> Option<Arc<Vec<SpecCapture>>> {
    CLOSURE_SPEC_CAPTURES.read().unwrap().as_ref()?.get(&closure_def_id).cloned()
}

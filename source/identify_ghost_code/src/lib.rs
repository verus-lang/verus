//! Identification of ghost code before mode checking.
//!
//! The Verus macros mark the ghost code that they emit with `#[verus::internal(..)]` attributes
//! (`Marker`). The erasure map (`ErasureMap`) collects the marked nodes of a body and says what the
//! compiled program has in their place. It is read by:
//!
//!  - the rustc_hir_typeck fork, which type-checks ghost code last, so that ghost code cannot
//!    influence the types of non-ghost code;
//!  - the rustc_mir_build fork, which erases ghost code, and emits no drops for it in the lifetime
//!    check (`GhostDrops`);
//!  - rust_verify, which checks the map against VIR.
//!
//! `ClosureCaptureCtxt` has the functions whose arguments closures do not capture.

#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_data_structures;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

mod erasure_map;
mod markers;

pub use erasure_map::{Action, Entry, ErasureMap, erasure_map, has_stub_body, typeck_roots};
pub use markers::{Marker, has_marker};

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir as hir;
use rustc_hir::HirId;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::ty::{self, TyKind};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock, RwLock};

/// The typeck roots that Verus verifies, or None in the build session
static VERIFIED_BODIES: OnceLock<Option<Arc<HashSet<LocalDefId>>>> = OnceLock::new();

/// Must be called before rustc type-checks any body
pub fn set_verified_bodies(roots: Option<Arc<HashSet<LocalDefId>>>) {
    assert!(VERIFIED_BODIES.set(roots).is_ok(), "VERIFIED_BODIES has already been set");
}

pub fn verified_bodies() -> Option<&'static HashSet<LocalDefId>> {
    VERIFIED_BODIES.get()?.as_deref()
}

pub fn is_build_session() -> bool {
    matches!(VERIFIED_BODIES.get(), Some(None))
}

/// Whether this session handles the body `def_id` as the compiled program does, without its ghost
/// code: every body in the build session, and a body that Verus does not verify
pub fn is_compiled_body(tcx: ty::TyCtxt<'_>, def_id: LocalDefId) -> bool {
    match VERIFIED_BODIES.get() {
        None => false,
        Some(None) => true,
        Some(Some(roots)) => !roots.contains(&tcx.typeck_root_def_id_local(def_id)),
    }
}

/// The callees that the closure capture analysis treats specially, set before type checking
/// (`set_closure_capture_ctxt`)
pub struct ClosureCaptureCtxt {
    /// Calls to these functions are "pure spec code": the call and all its arguments are
    /// spec code with no possible side effects, which is erased entirely for lifetime checking.
    /// (These are the functions recorded with `record_spec_fn_pure_args_only` or
    /// `record_loop_spec` in rust_verify, e.g., `assert`, `requires`, `forall`, or `invariant`.)
    /// This is a subset of ghost code. The rustc_hir_typeck fork's closure capture analysis
    /// skips pure spec code, so that it doesn't cause variables to be captured.
    pub pure_spec_fns: HashSet<DefId>,
    /// Uses of variables inside calls to these functions don't need time-travel checks
    /// (`old`, `after_borrow`, and `has_resolved`; these correspond to `in_old` and
    /// `in_explicit_prophecy_node` in rust_verify), so they don't count as spec captures.
    pub no_shadow_check_fns: HashSet<DefId>,
}

static CLOSURE_CAPTURE_CTXT: RwLock<Option<Arc<ClosureCaptureCtxt>>> = RwLock::new(None);

pub fn set_closure_capture_ctxt(ctxt: Arc<ClosureCaptureCtxt>) {
    let v: &mut Option<Arc<ClosureCaptureCtxt>> = &mut CLOSURE_CAPTURE_CTXT.write().unwrap();
    if v.is_some() {
        panic!("CLOSURE_CAPTURE_CTXT has already been set");
    }
    *v = Some(ctxt);
}

/// Returns None if there is no ghost code to identify (e.g., there's no verus_builtin crate)
pub fn get_closure_capture_ctxt() -> Option<Arc<ClosureCaptureCtxt>> {
    CLOSURE_CAPTURE_CTXT.read().unwrap().clone()
}

impl ClosureCaptureCtxt {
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

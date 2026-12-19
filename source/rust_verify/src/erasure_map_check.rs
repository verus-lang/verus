//! Checks the erasure maps against VIR. In verified exec code, what the macros marked must be ghost
//! code for VIR, and what is ghost code for VIR must be marked. A `pub` proof const must have no
//! ghost code: the compiled program computes its value without it, and can get another value than
//! the verified one.

use crate::context::{BodyCtxt, Context, ErasureInfo};
use crate::erase::ResolvedCall;
use crate::external::{CrateItems, VerifOrExternal};
use crate::query::{PreCrate, Query, Res as QueryRes};
use identify_ghost_code::{Action, Entry, ErasureMap, Marker, typeck_roots};
use rustc_hir as hir;
use rustc_hir::HirId;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::LocalDefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::Span;
use std::collections::{HashMap, HashSet};
use std::ops::ControlFlow;
use std::sync::Arc;
use vir::ast::{Fun, FunX, FunctionStub, ItemKind, Mode, VirErr};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BodyMode {
    /// Ghost code, in a spec or proof function or a spec const
    Ghost,
    /// Exec code, in an exec function, const or static
    Exec,
    /// A proof const. The compiled program keeps its body unless it `has_stub_body`.
    ProofConst,
}

/// The `BodyMode` of `stub`. A const or static's body has the mode of its value.
fn body_mode(stub: &FunctionStub) -> BodyMode {
    match stub.x.item_kind {
        ItemKind::Const | ItemKind::Static => match stub.x.outer_ret.x.mode {
            Mode::Exec => BodyMode::Exec,
            Mode::Proof => BodyMode::ProofConst,
            Mode::Spec => BodyMode::Ghost,
        },
        ItemKind::Function => match stub.x.mode {
            Mode::Exec => BodyMode::Exec,
            Mode::Spec | Mode::Proof => BodyMode::Ghost,
        },
    }
}

/// Whether `call` in ghost code calls a spec or proof function, also in place of an exec function
/// (`when_used_as_spec`). `is_ghost_read` handles the reads of consts, some of which VIR translates
/// as calls.
fn has_non_exec_callee(call: &ResolvedCall, stubs: &HashMap<Fun, FunctionStub>) -> bool {
    match call {
        ResolvedCall::SpecPure
        | ResolvedCall::SpecAllowProofArgs
        | ResolvedCall::NonStaticProof(_)
        | ResolvedCall::MiscEraseAbsolutely
        | ResolvedCall::LoopSpec(..) => true,
        ResolvedCall::Call(name, resolved, _) => {
            let stub = stubs.get(resolved).or_else(|| stubs.get(name));
            stub.is_some_and(|stub| {
                (stub.x.mode != Mode::Exec || stub.x.attrs.autospec.is_some())
                    && !matches!(stub.x.item_kind, ItemKind::Const | ItemKind::Static)
            })
        }
        ResolvedCall::MiscCall(_)
        | ResolvedCall::Ctor(..)
        | ResolvedCall::BracesCtor(..)
        | ResolvedCall::NonStaticExec => false,
    }
}

/// The typeck roots that VIR mode-checks, with their VIR functions. The bodies of `external_body`
/// functions and `assume_specification`s are not mode-checked.
pub(crate) fn mode_checked_roots(
    crate_items: &CrateItems,
    pre_crate: &PreCrate<'_>,
) -> HashMap<LocalDefId, Fun> {
    let mut roots: HashMap<LocalDefId, Fun> = HashMap::new();
    for item in &crate_items.items {
        let def_id = item.id.owner_id().def_id;
        if let VerifOrExternal::VerusAware {
            external_body: false,
            external_fn_specification: false,
            ..
        } = item.verif
            && let Some(Some(fun)) =
                pre_crate.def_id_to_fun_name_for_erasure.get(&def_id.to_def_id())
        {
            roots.insert(def_id, fun.clone());
        }
    }
    let anon_consts = pre_crate.anon_consts.iter();
    roots.extend(anon_consts.map(|anon_const| (anon_const.def_id, anon_const.fun.clone())));
    roots
}

/// Errors for the erasure map entries that VIR checks as exec code, since erasing them would remove
/// verified code, and for ghost code in `pub` proof consts. rust_to_vir records what it translates
/// as ghost code (`ErasureInfo::ghost_constructs`).
pub(crate) fn entry_errors<'tcx>(
    ctxt: &Context<'tcx>,
    query: &Query<'tcx>,
    mode_checked: &HashMap<LocalDefId, Fun>,
) -> QueryRes<Vec<VirErr>> {
    let tcx = ctxt.tcx;
    let stubs = query.get_all_function_stubs()?;
    let mut errors = vec![];
    for root in typeck_roots(tcx) {
        let erasure_map = identify_ghost_code::erasure_map(tcx, root);
        for (&pair, entry) in erasure_map.entries() {
            if entry.action == Action::ProofWithCall {
                let types = tcx.typeck(root);
                errors.extend(
                    crate::rust_to_vir_expr::check_proof_with_pair(ctxt, types, pair).err(),
                );
            }
        }
        let Some(fun) = mode_checked.get(&root) else { continue };
        let info = query.get_erasure_info(fun)?;
        match stubs.get(fun).map(body_mode) {
            Some(BodyMode::Ghost) => continue,
            Some(BodyMode::ProofConst) => {
                if !erasure_map.erases_root()
                    && let Some(span) =
                        proof_const_ghost_code(ctxt, root, &erasure_map, &info, &stubs)
                {
                    errors.push(proof_const_error(tcx, root, span));
                }
                continue;
            }
            Some(BodyMode::Exec) | None => {}
        }
        let ghost_constructs: HashSet<HirId> = info.ghost_constructs.iter().copied().collect();
        let root_node = tcx.local_def_id_to_hir_id(root);
        for (&hir_id, entry) in erasure_map.entries() {
            // `check_proof_with_pair` checks the entries without a marker
            let Some(marker) = entry.marker else { continue };
            let mut with_ancestors = std::iter::once(hir_id)
                .chain(tcx.hir_parent_id_iter(hir_id))
                .take_while(|id| *id != root_node);
            if !with_ancestors.any(|id| ghost_constructs.contains(&id)) {
                errors.push(entry_error(tcx, hir_id, entry, marker));
            }
        }
    }
    Ok(errors)
}

/// The first ghost code in the body of the proof const `root`, other than its contract. The
/// compiled program runs the body without it, and could compute another value than the verified
/// one.
fn proof_const_ghost_code<'tcx>(
    ctxt: &Context<'tcx>,
    root: LocalDefId,
    erasure_map: &ErasureMap,
    info: &ErasureInfo,
    stubs: &HashMap<Fun, FunctionStub>,
) -> Option<Span> {
    let body = ctxt.tcx.hir_maybe_body_owned_by(root)?;
    let calls = info.resolved_calls.iter();
    let ghost_calls = calls
        .filter(|(_, _, call, _)| has_non_exec_callee(call, stubs))
        .map(|(hir_id, _, _, _)| *hir_id)
        .collect();
    let typeck = ctxt.tcx.typeck(root);
    GhostCodeVisitor { ctxt, erasure_map, typeck, stubs, ghost_calls }
        .visit_body(body)
        .break_value()
}

struct GhostCodeVisitor<'a, 'tcx> {
    ctxt: &'a Context<'tcx>,
    erasure_map: &'a ErasureMap,
    typeck: &'tcx ty::TypeckResults<'tcx>,
    stubs: &'a HashMap<Fun, FunctionStub>,
    /// The calls of non-exec callees
    ghost_calls: HashSet<HirId>,
}

impl<'a, 'tcx> GhostCodeVisitor<'a, 'tcx> {
    /// Whether `qpath` reads a const that has no value in the compiled program, also in place of an
    /// exec const (`when_used_as_spec`). A proof const of another crate is `pub`, so it has one.
    fn is_ghost_read(&self, qpath: &hir::QPath<'tcx>, hir_id: HirId) -> bool {
        let Res::Def(
            DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::Static { .. },
            def_id,
        ) = self.typeck.qpath_res(qpath, hir_id)
        else {
            return false;
        };
        let fun = Arc::new(FunX { path: self.ctxt.def_id_to_vir_path(def_id) });
        let Some(stub) = self.stubs.get(&fun) else { return false };
        match body_mode(stub) {
            BodyMode::Ghost => true,
            BodyMode::ProofConst => def_id
                .as_local()
                .is_some_and(|local| identify_ghost_code::has_stub_body(self.ctxt.tcx, local)),
            BodyMode::Exec => stub.x.attrs.autospec.is_some(),
        }
    }
}

impl<'a, 'tcx> Visitor<'tcx> for GhostCodeVisitor<'a, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
    type Result = ControlFlow<Span>;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.ctxt.tcx
    }

    // An anonymous constant is a typeck root of its own
    fn visit_anon_const(&mut self, _: &'tcx hir::AnonConst) -> ControlFlow<Span> {
        ControlFlow::Continue(())
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) -> ControlFlow<Span> {
        let entry = self.erasure_map.entry(e.hir_id);
        if entry.is_some_and(|entry| entry.marker == Some(Marker::HeaderCall)) {
            return ControlFlow::Continue(());
        }
        if entry.is_some()
            || self.ghost_calls.contains(&e.hir_id)
            || matches!(&e.kind, hir::ExprKind::Path(qpath) if self.is_ghost_read(qpath, e.hir_id))
        {
            return ControlFlow::Break(e.span);
        }
        intravisit::walk_expr(self, e)
    }

    fn visit_local(&mut self, local: &'tcx hir::LetStmt<'tcx>) -> ControlFlow<Span> {
        if self.erasure_map.entry(local.hir_id).is_some() {
            return ControlFlow::Break(local.span);
        }
        intravisit::walk_local(self, local)
    }

    // A const in a pattern, including a range end, reads the const's value
    fn visit_pat_expr(&mut self, expr: &'tcx hir::PatExpr<'tcx>) -> ControlFlow<Span> {
        if let hir::PatExprKind::Path(qpath) = &expr.kind
            && self.is_ghost_read(qpath, expr.hir_id)
        {
            return ControlFlow::Break(expr.span);
        }
        intravisit::walk_pat_expr(self, expr)
    }
}

/// The error for the entry of the node `hir_id`, which disagrees with VIR
fn entry_error(tcx: TyCtxt<'_>, hir_id: HirId, entry: &Entry, marker: Marker) -> VirErr {
    let construct = match entry.action {
        Action::EraseBlock => "this block",
        Action::EraseCall | Action::ProofWithCall => "this call",
        Action::ReplaceCall => "the argument of this call",
        Action::EraseLet => "this `let`",
    };
    vir::messages::error(
        &crate::spans::err_air_span(tcx.hir_span(hir_id)),
        format!(
            "`#[verus::internal({})]` makes {construct} ghost code for erasure, but \
            verification checks it as exec code",
            marker.name()
        ),
    )
    .help(
        "only the Verus macros write this marker, and a macro that forwards their output must \
        leave it on the code that they put it on",
    )
}

/// The error for ghost code at `span` in the body of the proof const `root`
fn proof_const_error(tcx: TyCtxt<'_>, root: LocalDefId, span: Span) -> VirErr {
    let name = tcx.def_path_str(root.to_def_id());
    vir::messages::error(
        &crate::spans::err_air_span(span),
        format!(
            "the proof const `{name}` has ghost code, but the compiled program evaluates \
            its body without its ghost code"
        ),
    )
    .help(format!(
        "state the property that the proof shows in a lemma, or declare `{name}` with \
        `exec const` if the compiled program needs its value"
    ))
}

/// Records that rust_to_vir translates `hir_id` as ghost code or leaves it out
pub(crate) fn record_ghost_construct<'tcx>(bctx: &BodyCtxt<'tcx>, hir_id: HirId) {
    bctx.erasure_info.borrow_mut().ghost_constructs.push(hir_id);
}

/// `check_ghost_construct` for the `let` or expression of each statement
pub(crate) fn check_ghost_stmts<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    stmts: [&hir::Stmt<'tcx>; 2],
) -> Result<(), VirErr> {
    for stmt in stmts {
        match stmt.kind {
            hir::StmtKind::Let(local) => check_ghost_construct(bctx, local.hir_id)?,
            hir::StmtKind::Expr(e) | hir::StmtKind::Semi(e) => {
                check_ghost_construct(bctx, e.hir_id)?
            }
            hir::StmtKind::Item(_) => {}
        }
    }
    Ok(())
}

/// Records `hir_id` as ghost code. It is an error if ghost code in an exec function has no marker,
/// such as a hand-written `requires(..)`, which the compiled program would run.
pub(crate) fn check_ghost_construct<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    hir_id: HirId,
) -> Result<(), VirErr> {
    record_ghost_construct(bctx, hir_id);
    if bctx.in_ghost || bctx.mode != Mode::Exec {
        return Ok(());
    }
    let tcx = bctx.ctxt.tcx;
    let erasure_map = identify_ghost_code::erasure_map(tcx, tcx.hir_enclosing_body_owner(hir_id));
    if erasure_map.entry(hir_id).is_some() || erasure_map.is_erased(hir_id) {
        return Ok(());
    }
    Err(vir::messages::error(
        &crate::spans::err_air_span(tcx.hir_span(hir_id)),
        "ghost code written by hand in exec code, which the compiled program runs",
    )
    .help(
        "write ghost code in the syntax of the Verus macros, such as `proof { .. }`, \
        `let ghost x = ..;`, `Ghost(..)` and `requires` clauses",
    ))
}

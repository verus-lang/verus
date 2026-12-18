//! Rejects the shapes through which rust-lang/rust#160598 and #166316 let verified code read
//! through a mutable borrow that is already active.
//!
//! rustc's borrow checker treats a two-phase borrow (the autoref of a method receiver
//! `v.push(..)`, or the reborrow of a `&mut` argument) as a reservation between the creation
//! `R` of the borrow and its activation `A` (the call), and allows reads of the borrowed place
//! in between. It decides whether the borrow is still in the reservation phase at a location
//! `p` by a dominator test (`is_active` in `rustc_borrowck/src/path_utils.rs`): `p` is
//! reserved-only when the successor of `R` dominates `p` and `A` does not. The test assumes that
//! no path leaves `A` and reaches `p` without passing `R` again, which is wrong when an
//! argument leaves the call with `break`, `continue` or a labeled block: `p` is then reached
//! both from `R` without `A` and from `A`.
//!
//! Verus rejects a function in which some location `p` accesses a place that overlaps the
//! borrowed place while the loan is in scope, and `p` is reachable from the successor of `R` along
//! a path that avoids `A`, and from `A` along a path that avoids `R` (unwind edges ignored). This
//! is the precondition of the wrong answer of `is_active`, so the rule does not depend on the
//! syntax that creates the path. It covers every two-phase borrow of rustc's `BorrowSet`: method
//! receivers and reborrowed `&mut` arguments. The loan is in scope at `p` when `p` is reachable
//! from `R` without passing a location at which the loan's region ends (rustc's
//! `calculate_borrows_out_of_scope_at_location`); assignments to the borrowed place, which also end
//! the loan in rustc's `Borrows` analysis, are ignored, so a loan that rustc ends there is still
//! in scope here (stricter). The computation fails closed: when the MIR or the borrow set cannot
//! be obtained, the function is rejected.
use rustc_borrowck::consumers::{
    BodyWithBorrowckFacts, BorrowData, BorrowIndex, ConsumerOptions, PlaceConflictBias,
    TwoPhaseActivation, calculate_borrows_out_of_scope_at_location, get_bodies_with_borrowck_facts,
    places_conflict,
};
use rustc_data_structures::fx::FxHashSet;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{
    Body, BorrowKind, Location, MutBorrowKind, Place, Statement, Terminator, TerminatorKind,
};
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::Span;

/// The successors of a location, without the unwind edges (cleanup blocks are never entered)
fn successors<'tcx>(body: &Body<'tcx>, loc: Location) -> Vec<Location> {
    let bb = &body.basic_blocks[loc.block];
    if loc.statement_index < bb.statements.len() {
        return vec![loc.successor_within_block()];
    }
    bb.terminator()
        .successors()
        .filter(|s| !body.basic_blocks[*s].is_cleanup)
        .map(|s| Location { block: s, statement_index: 0 })
        .collect()
}

/// The locations reachable from `start` (included) along paths that do not enter `forbidden`
/// or a location of `stop`
fn reach<'tcx>(
    body: &Body<'tcx>,
    start: Vec<Location>,
    forbidden: Option<Location>,
    stop: &FxHashSet<Location>,
) -> FxHashSet<Location> {
    let mut seen: FxHashSet<Location> = FxHashSet::default();
    let mut stack = start;
    while let Some(l) = stack.pop() {
        if Some(l) == forbidden || stop.contains(&l) || !seen.insert(l) {
            continue;
        }
        stack.extend(successors(body, l));
    }
    seen
}

struct Places<'tcx>(Vec<Place<'tcx>>);

impl<'tcx> Visitor<'tcx> for Places<'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, ctx: PlaceContext, _: Location) {
        if !matches!(ctx, PlaceContext::NonUse(_)) {
            self.0.push(*place);
        }
    }
}

/// The places that the statement or terminator at `loc` accesses
fn accessed_places<'tcx>(body: &Body<'tcx>, loc: Location) -> Vec<Place<'tcx>> {
    let mut v = Places(Vec::new());
    let bb = &body.basic_blocks[loc.block];
    if loc.statement_index < bb.statements.len() {
        let stmt: &Statement<'tcx> = &bb.statements[loc.statement_index];
        v.visit_statement(stmt, loc);
    } else {
        let term: &Terminator<'tcx> = bb.terminator();
        v.visit_terminator(term, loc);
    }
    v.0
}

/// The name of the call whose receiver or argument is borrowed. Verus's MIR builder passes the
/// reference through `two_phase_mutable_reference_tie` (the activation), and the call that
/// follows is the one to name.
fn call_name<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, a: Location) -> String {
    let mut bb = a.block;
    for _ in 0..8 {
        let data = &body.basic_blocks[bb];
        match &data.terminator().kind {
            TerminatorKind::Call { func, target, .. } => {
                if let TyKind::FnDef(id, _) = func.ty(&body.local_decls, tcx).kind() {
                    let name = tcx.def_path_str(*id);
                    if !name.ends_with("two_phase_mutable_reference_tie") {
                        return format!("`{name}`");
                    }
                }
                match target {
                    Some(t) => bb = *t,
                    None => break,
                }
            }
            TerminatorKind::Goto { target } => bb = *target,
            _ => break,
        }
    }
    "this call".to_string()
}

fn span_of<'tcx>(body: &Body<'tcx>, loc: Location) -> Span {
    body.source_info(loc).span
}

/// Checks one body with the borrowck facts; returns the errors (span, message, span of the access)
fn check_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    facts: &BodyWithBorrowckFacts<'tcx>,
) -> Vec<(Span, String, Span)> {
    let body = &facts.body;
    let borrow_set = &facts.borrow_set;
    let two_phase: Vec<(BorrowIndex, &BorrowData<'tcx>)> = borrow_set
        .iter_enumerated()
        .filter(|(_, b)| {
            matches!(b.kind(), BorrowKind::Mut { kind: MutBorrowKind::TwoPhaseBorrow })
        })
        .collect();
    if two_phase.is_empty() {
        return Vec::new();
    }
    let out_of_scope = calculate_borrows_out_of_scope_at_location(
        body,
        &facts.region_inference_context,
        borrow_set,
    );
    let mut errors = Vec::new();
    for (idx, b) in two_phase {
        let a = match b.activation_location() {
            TwoPhaseActivation::ActivatedAt(a) => a,
            // a reservation that is never activated is not a mutable use
            _ => continue,
        };
        let r = b.reserve_location();
        let none = FxHashSet::default();
        let killed: FxHashSet<Location> =
            out_of_scope.iter().filter(|(_, ids)| ids.contains(&idx)).map(|(l, _)| *l).collect();
        // from the reservation, avoiding the activation
        let from_r = reach(body, successors(body, r), Some(a), &none);
        if from_r.is_empty() {
            continue;
        }
        // from the activation, avoiding the reservation
        let from_a = reach(body, successors(body, a), Some(r), &none);
        // while the loan is in scope
        let in_scope = reach(body, successors(body, r), None, &killed);
        let mut candidates: Vec<Location> =
            from_r.iter().filter(|l| from_a.contains(l) && in_scope.contains(l)).copied().collect();
        candidates.sort();
        for p in candidates {
            let hit = accessed_places(body, p).into_iter().any(|q| {
                places_conflict(tcx, body, b.borrowed_place(), q, PlaceConflictBias::Overlap)
            });
            if hit {
                errors.push((
                    span_of(body, r),
                    format!(
                        "the two-phase mutable borrow for {} can be left without performing the call (an \
                         argument that uses `break`, `continue` or a labeled block), and the borrowed \
                         place is accessed afterwards while the borrow is in scope. rustc's borrow \
                         checker assumes that the borrow is still only reserved there and allows the \
                         access, but on the path through the call the borrow is active \
                         (rust-lang/rust#160598, #166316). Verus relies on rustc's borrow check and \
                         rejects the call. Evaluate the argument before the call (`let x = ..; \
                         v.push(x)`)",
                        call_name(tcx, body, a)
                    ),
                    span_of(body, p),
                ));
                break;
            }
        }
    }
    errors
}

/// Checks the function `root` (a typeck root) and its nested bodies, and reports an error for
/// each call that has the shape. Fails closed when the MIR is not available.
pub(crate) fn check_function<'tcx>(tcx: TyCtxt<'tcx>, root: LocalDefId) {
    if tcx.mir_borrowck(root).is_err() {
        // (rustc has reported the error; the compilation fails anyway)
        return;
    }
    if tcx.mir_promoted(root).0.is_stolen() {
        tcx.dcx().span_err(
            tcx.def_span(root),
            "Verus cannot check the two-phase borrows of this function (its MIR is not available), \
             which it does to work around rust-lang/rust#160598",
        );
        return;
    }
    let bodies = get_bodies_with_borrowck_facts(tcx, root, ConsumerOptions::RegionInferenceContext);
    if !bodies.contains_key(&root) {
        tcx.dcx().span_err(
            tcx.def_span(root),
            "Verus cannot check the two-phase borrows of this function (no borrow set), which it \
             does to work around rust-lang/rust#160598",
        );
        return;
    }
    let mut keys: Vec<&LocalDefId> = bodies.keys().collect();
    keys.sort_by_key(|k| k.local_def_index.as_u32());
    for k in keys {
        for (span, msg, access) in check_body(tcx, &bodies[k]) {
            tcx.dcx()
                .struct_span_err(span, msg)
                .with_span_note(access, "the borrowed place is accessed here")
                .emit();
        }
    }
}

use crate::ast::{
    CallTarget, Dt, Expr, ExprX, Label, PatternX, PlaceX, Stmt, StmtX, VarIdent, VirErr,
};
use crate::ast_visitor::{VisitorControlFlow, VisitorScopeMap, expr_visitor_dfs};
use crate::messages::Span;
use crate::messages::error;
use air::scope_map::ScopeMap;

#[derive(Clone, Debug)]
enum StatementType {
    Return,
    BreakOrContinue { _label: Label },
}

#[derive(Clone, Debug)]
struct EarlyExitInst {
    span: Span,
    _statement: StatementType,
}

pub fn assert_no_early_exit_in_inv_block(inv_span: &Span, expr: &Expr) -> Result<(), VirErr> {
    let v = expr_get_early_exits(expr);
    if v.len() == 0 {
        Ok(())
    } else {
        Err(error(inv_span, "invariant block might exit early")
            .primary_label(&v[0].span, "would exit from here"))
    }
}

/// Like `assert_no_early_exit_in_inv_block`, but for the statements between an
/// `OpenInvariantBegin` and its matching `OpenInvariantEnd`.
fn assert_no_early_exit_in_inv_stmt(inv_span: &Span, stmt: &Stmt) -> Result<(), VirErr> {
    let block = crate::ast::SpannedTyped::new(
        &stmt.span,
        &crate::ast_util::unit_typ(),
        ExprX::Block(std::sync::Arc::new(vec![stmt.clone()]), None),
    );
    assert_no_early_exit_in_inv_block(inv_span, &block)
}

/// If `stmt` is `let (guard, ..) = OpenInvariantBegin(..);`, return `guard`
fn open_invariant_begin_guard(stmt: &Stmt) -> Option<&VarIdent> {
    let StmtX::Decl { pattern, init: Some(init), .. } = &stmt.x else { return None };
    let PlaceX::Temporary(e) = &init.x else { return None };
    let ExprX::OpenInvariantBegin(..) = &e.x else { return None };
    let PatternX::Constructor(Dt::Tuple(2), _, binders) = &pattern.x else { return None };
    let b = binders.iter().find(|b| b.name == crate::def::positional_field_ident(0))?;
    let PatternX::Var(binding) = &b.a.x else { return None };
    Some(&binding.name)
}

/// Is `e` an OpenInvariantEnd for `guard`, or a proof block containing one as a statement?
fn closes_open_invariant(e: &Expr, guard: &VarIdent) -> bool {
    let is_end = |e: &Expr| match &e.x {
        ExprX::OpenInvariantEnd(g, _) => match &g.x {
            ExprX::Var(x) => x == guard,
            ExprX::ReadPlace(p, _) => matches!(&p.x, PlaceX::Local(x) if x == guard),
            _ => false,
        },
        _ => false,
    };
    if is_end(e) {
        return true;
    }
    if let ExprX::Ghost { alloc_wrapper: false, tracked: false, expr: body } = &e.x
        && let ExprX::Block(ss, tail) = &body.x
    {
        ss.iter().any(|s| matches!(&s.x, StmtX::Expr(e) if is_end(e)))
            || tail.as_ref().is_some_and(|e| is_end(e))
    } else {
        false
    }
}

/// Check that there are no early exits between the statements of a block that
/// open and close an invariant.
/// (The pairing of the begin and end statements is checked by modes.rs;
/// here, we just check the statements following each begin, up until the matching end.)
pub fn assert_no_early_exit_in_open_invariants(
    stmts: &Vec<Stmt>,
    tail: &Option<Expr>,
) -> Result<(), VirErr> {
    for (i, stmt) in stmts.iter().enumerate() {
        let Some(guard) = open_invariant_begin_guard(stmt) else { continue };
        let mut closed = false;
        for s in stmts[i + 1..].iter() {
            if let StmtX::Expr(e) = &s.x
                && closes_open_invariant(e, guard)
            {
                closed = true;
                break;
            }
            assert_no_early_exit_in_inv_stmt(&stmt.span, s)?;
        }
        if !closed && let Some(tail) = tail {
            if !closes_open_invariant(tail, guard) {
                assert_no_early_exit_in_inv_block(&stmt.span, tail)?;
            }
        }
    }
    Ok(())
}

/// Walk the AST and find all return/break/continue statements that would cause an
/// 'early exit' from the expression.
fn expr_get_early_exits(expr: &Expr) -> Vec<EarlyExitInst> {
    let mut v = Vec::new();
    let mut scope_map = ScopeMap::new();
    expr_get_early_exits_rec(expr, false, &mut scope_map, &mut v);
    v
}

/// While recursing, we keep track of whether we entered a loop or not; then we can know
/// if a break/continue would cause an exit at the high-level expr.
/// (Well, it will be useful when we implement break/continue, anyway.)
fn expr_get_early_exits_rec(
    expr: &Expr,
    in_loop: bool,
    scope_map: &mut VisitorScopeMap,
    results: &mut Vec<EarlyExitInst>,
) {
    expr_visitor_dfs::<(), _>(expr, scope_map, &mut |scope_map, expr| match &expr.x {
        ExprX::Const(..)
        | ExprX::Var(..)
        | ExprX::VarAt(..)
        | ExprX::ConstVar(..)
        | ExprX::StaticVar(..)
        | ExprX::Call { target: CallTarget::Fun(..), .. }
        | ExprX::Call { target: CallTarget::FnSpec(..), .. }
        | ExprX::Call { target: CallTarget::BuiltinSpecFun(..), .. }
        | ExprX::Call { target: CallTarget::AssumeExternal, .. }
        | ExprX::ArrayLiteral(..)
        | ExprX::Ctor(..)
        | ExprX::NullaryOpr(..)
        | ExprX::Unary(..)
        | ExprX::UnaryOpr(..)
        | ExprX::Logical(..)
        | ExprX::Binary(..)
        | ExprX::BinaryOpr(..)
        | ExprX::AtomicUpdateInitDummy
        | ExprX::Atomically(..)
        | ExprX::Update(..)
        | ExprX::InvMask(..)
        | ExprX::Multi(..)
        | ExprX::Assign { .. }
        | ExprX::If(..)
        | ExprX::Match(..)
        | ExprX::Ghost { .. }
        | ExprX::ProofInSpec(..)
        | ExprX::NeverToAny { .. }
        | ExprX::Nondeterministic { .. }
        | ExprX::TwoPhaseBorrowMut(_)
        | ExprX::BorrowMut(_)
        | ExprX::BorrowMutTracked(_)
        | ExprX::ImplicitReborrowOrSpecRead(..)
        | ExprX::ReadPlace(..)
        | ExprX::EvalAndResolve(..)
        | ExprX::Old(..)
        | ExprX::ForcePureAndNonProphetic(..)
        | ExprX::Block(..)
        | ExprX::MatchGuardFreeze(..)
        | ExprX::ShrRefStructWrap(..)
        | ExprX::AssertAssumeUserDefinedTypeInvariant { .. }
        | ExprX::TryOpenAtomicUpdate(..)
        | ExprX::OpenInvariantBegin(..)
        | ExprX::OpenInvariantEnd(..)
        | ExprX::Await(_) => VisitorControlFlow::Recurse,
        ExprX::Quant(..)
        | ExprX::Closure(..)
        | ExprX::NonSpecClosure { .. }
        | ExprX::ExecFnByName { .. }
        | ExprX::Choose { .. }
        | ExprX::WithTriggers { .. }
        | ExprX::AssertCompute(..)
        | ExprX::Fuel(..)
        | ExprX::Header(..)
        | ExprX::AssertAssume { .. }
        | ExprX::AssertBy { .. }
        | ExprX::RevealString(_)
        | ExprX::RevealByteString(_)
        | ExprX::AirStmt(_) => VisitorControlFlow::Return,
        ExprX::AssertQuery { .. } => VisitorControlFlow::Return,
        ExprX::Loop { cond, body, .. } => {
            if let Some(cond) = cond {
                expr_get_early_exits_rec(cond, in_loop, scope_map, results);
            }
            expr_get_early_exits_rec(body, true, scope_map, results);
            VisitorControlFlow::Return
        }
        ExprX::Return(_) => {
            results
                .push(EarlyExitInst { span: expr.span.clone(), _statement: StatementType::Return });
            VisitorControlFlow::Recurse
        }
        ExprX::BreakOrContinue { label, .. } => {
            results.push(EarlyExitInst {
                span: expr.span.clone(),
                _statement: StatementType::BreakOrContinue { _label: label.clone() },
            });
            VisitorControlFlow::Recurse
        }
    });
}

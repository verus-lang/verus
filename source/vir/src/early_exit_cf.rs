use crate::ast::{CallTarget, Expr, ExprX, Label, PlaceX, Stmt, StmtX, VirErr};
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

/// Is `e` (an expression statement or tail expression) an OpenInvariantBegin (as the rhs of
/// an assignment) or an OpenInvariantEnd? Return +1 for begin, -1 for end, 0 otherwise.
fn expr_inv_op(e: &Expr) -> i64 {
    match &e.x {
        ExprX::OpenInvariantEnd(..) => -1,
        ExprX::Assign { rhs, .. } if matches!(&rhs.x, ExprX::OpenInvariantBegin(..)) => 1,
        _ => 0,
    }
}

fn stmt_inv_op(stmt: &Stmt) -> i64 {
    match &stmt.x {
        StmtX::Expr(e) => expr_inv_op(e),
        StmtX::Decl { init: Some(init), .. } => match &init.x {
            PlaceX::Temporary(e) if matches!(&e.x, ExprX::OpenInvariantBegin(..)) => 1,
            _ => 0,
        },
        StmtX::Decl { init: None, .. } => 0,
    }
}

/// The begins (+1) and ends (-1) in a statement or tail expression `e` of a block,
/// either `e` itself, or the statements and tail of a proof block `e`
fn expr_inv_ops(e: &Expr) -> Vec<i64> {
    if let ExprX::Ghost { alloc_wrapper: false, tracked: false, expr: body } = &e.x
        && let ExprX::Block(ss, tail) = &body.x
    {
        let mut ops: Vec<i64> = ss.iter().map(stmt_inv_op).collect();
        ops.extend(tail.iter().map(expr_inv_op));
        ops
    } else {
        vec![expr_inv_op(e)]
    }
}

/// Check that there are no early exits between the statements of a block that
/// open and close an invariant.
/// (The pairing of the begin and end statements is checked by modes.rs;
/// here, we just use the nesting of the begins and ends to find the statements
/// where invariants are open.)
pub fn assert_no_early_exit_in_open_invariants(
    stmts: &Vec<Stmt>,
    tail: &Option<Expr>,
) -> Result<(), VirErr> {
    // Spans of the statements that opened the currently open invariants
    let mut open: Vec<Span> = Vec::new();
    let update = |open: &mut Vec<Span>, span: &Span, ops: Vec<i64>| {
        for op in ops {
            if op > 0 {
                open.push(span.clone());
            } else if op < 0 {
                open.pop();
            }
        }
    };
    for stmt in stmts.iter() {
        let ops = match &stmt.x {
            StmtX::Expr(e) => expr_inv_ops(e),
            StmtX::Decl { .. } => vec![stmt_inv_op(stmt)],
        };
        if let Some(span) = open.last()
            && ops.iter().all(|op| *op == 0)
        {
            assert_no_early_exit_in_inv_stmt(span, stmt)?;
        }
        update(&mut open, &stmt.span, ops);
    }
    if let Some(tail) = tail {
        let ops = expr_inv_ops(tail);
        if let Some(span) = open.last()
            && ops.iter().all(|op| *op == 0)
        {
            assert_no_early_exit_in_inv_block(span, tail)?;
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

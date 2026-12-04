//! Specification inference for loop-free exec functions.
//!
//! For a function with no specification, computes from its (pre-poly) SST:
//!  - a precondition: the weakest condition under which every obligation in the body
//!    (overflow and bounds checks, callee preconditions, asserts) holds, and
//!  - a postcondition: the strongest relation between the parameters and the return value,
//!    assuming the precondition.
//!
//! Both come from one symbolic execution of the body. Calls are handled modularly through
//! the callee's declared specification.

use crate::ast::{
    Constant, Dt, Fun, InequalityOp, IntRange, Quant, SpannedTyped, Typ, TypX, UnaryOp, UnaryOpr,
    VarAt, VarBinderX, VarIdent, VarIdentDisambiguate,
};
use crate::ast_util::{bool_typ, undecorate_typ};
use crate::context::Ctx;
use crate::messages::Span;
use crate::sst::{
    ArithOp, BinaryOp, BndX, CallFun, CallTarget, Dest, Exp, ExpX, FuncCheckSst, FunctionSst,
    KrateSst, Stm, StmX,
};
use crate::sst_util::{free_vars_exp, subst_exp};
use air::ast::Ident;
use num_bigint::BigInt;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

/// A callee of an analyzed function, with what its declaration specifies.
pub struct CalleeInfo {
    pub name: String,
    pub has_requires: bool,
    pub has_ensures: bool,
}

/// The inferred specification, as Verus source text. Each entry is one clause.
pub struct InferredSpec {
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    /// The expression of a `returns` clause, when the return value is a single expression
    /// over the parameters. It has the function's return type.
    pub returns: Option<String>,
    /// The name the `ensures` clauses use for the return value, if they mention it.
    pub ret_name: Option<String>,
    pub callees: Vec<CalleeInfo>,
}

pub enum Outcome {
    Inferred(InferredSpec),
    /// The function already has a `requires` or `ensures`.
    Skipped,
    Unsupported(String),
}

pub struct FunctionReport {
    pub name: String,
    pub span: Span,
    pub outcome: Outcome,
    /// Every function the body calls, whatever the outcome.
    pub all_callees: Vec<CalleeInfo>,
}

/// Infer a specification for each exec function of the current module that has a body and no
/// specification, and report the result per function.
pub fn infer_krate(ctx: &Ctx, krate: &KrateSst) -> Vec<FunctionReport> {
    let mut reports: Vec<FunctionReport> = Vec::new();
    for function in krate.functions.iter() {
        let in_module = function.x.owning_module.as_ref() == Some(&ctx.module.x.path);
        let check = match &function.x.exec_proof_check {
            Some(check) if in_module && function.x.mode == crate::ast::Mode::Exec => check,
            _ => continue,
        };
        let outcome = if function.x.has.has_requires || function.x.has.has_ensures {
            Outcome::Skipped
        } else {
            match infer_function(ctx, function, check) {
                Ok(spec) => Outcome::Inferred(spec),
                Err(reason) => Outcome::Unsupported(reason),
            }
        };
        reports.push(FunctionReport {
            name: fun_source_path(ctx, &function.x.name),
            span: function.span.clone(),
            outcome,
            all_callees: callees_of_body(ctx, &check.body),
        });
    }
    reports
}

fn callee_info(ctx: &Ctx, callee: &Fun) -> CalleeInfo {
    let (has_requires, has_ensures) = match ctx.func_sst_map.get(callee) {
        Some(f) => (f.x.has.has_requires, f.x.has.has_ensures),
        None => (false, false),
    };
    CalleeInfo { name: fun_source_path(ctx, callee), has_requires, has_ensures }
}

/// The functions called by statements of `body`, in order of first appearance.
fn callees_of_body(ctx: &Ctx, body: &Stm) -> Vec<CalleeInfo> {
    let mut seen: HashSet<Fun> = HashSet::new();
    let mut callees: Vec<CalleeInfo> = Vec::new();
    let _ = crate::sst_visitor::stm_visitor_dfs::<(), _>(body, &mut |stm| {
        if let StmX::Call { fun: CallTarget::Fun(fun), .. } = &stm.x {
            if seen.insert(fun.clone()) {
                callees.push(callee_info(ctx, fun));
            }
        }
        crate::sst_visitor::VisitorControlFlow::Recurse
    });
    callees
}

/// The name of the variant of `x`, from its `Debug` form.
fn variant_name<T: std::fmt::Debug>(x: &T) -> String {
    let s = format!("{:?}", x);
    s.split(|c: char| !(c.is_alphanumeric() || c == '_')).next().unwrap_or("").to_string()
}

/// A short description of a type the printer does not handle.
fn describe_typ(typ: &Typ) -> String {
    match &*undecorate_typ(typ) {
        TypX::Datatype(Dt::Path(path), _, _) => {
            format!("datatype {}", crate::ast_util::path_as_friendly_rust_name(path))
        }
        TypX::Datatype(Dt::Tuple(n), _, _) => format!("tuple of {}", n),
        TypX::Primitive(p, _) => format!("{:?}", p),
        t => variant_name(t),
    }
}

/// A short description of an expression the printer does not handle.
fn describe_exp(e: &Exp) -> String {
    match &e.x {
        ExpX::Unary(op, _) => format!("unary {}", variant_name(op)),
        ExpX::UnaryOpr(op, _) => format!("unary {}", variant_name(op)),
        ExpX::Call(f, _, _) => format!("call {}", variant_name(f)),
        ExpX::Ctor(Dt::Path(path), _, _) => {
            format!("constructor of {}", crate::ast_util::path_as_friendly_rust_name(path))
        }
        ExpX::Const(c) => format!("constant {}", variant_name(c)),
        x => variant_name(x),
    }
}

fn infer_function(
    ctx: &Ctx,
    function: &FunctionSst,
    check: &FuncCheckSst,
) -> Result<InferredSpec, String> {
    if function.x.has.is_recursive {
        return Err("recursive function".to_string());
    }
    if function.x.typ_params.len() > 0 {
        return Err("generic function".to_string());
    }
    let param_names: HashSet<VarIdent> = function.x.pars.iter().map(|p| p.x.name.clone()).collect();
    let ret = check.post_condition.dest.clone();
    let ret_name = pick_ret_name(function, &param_names);
    let mut engine = Engine {
        ctx,
        span: function.span.clone(),
        printer: Printer { ctx, ret: ret.clone(), ret_name: ret_name.clone() },
        ret: ret.as_ref().map(|x| (x.clone(), function.x.inner_ret.x.typ.clone())),
        used_names: param_names
            .iter()
            .map(|p| (*p.0).clone())
            .chain(std::iter::once(ret_name.clone()))
            .collect(),
        fresh: 0,
        steps: 0,
        callees: Vec::new(),
    };
    let work: VecDeque<Stm> = VecDeque::from(vec![check.body.clone()]);
    let (pre, post) = engine.run(work, State::default())?;

    let requires = conjuncts(&pre);
    let mut ensures = conjuncts(&post);
    // A postcondition `ret == e` is reported as `returns e`, which must have the return type.
    let mut returns_text: Option<String> = None;
    if let Some(ret) = &ret {
        let definition =
            ensures.iter().enumerate().find_map(|(i, e)| Some((i, as_definition_of(e, ret)?)));
        if let Some((i, value)) = definition {
            let expected = int_range_of_typ(&function.x.inner_ret.x.typ);
            returns_text = Some(engine.printer.print_as(&value, expected, 0)?);
            ensures.remove(i);
        }
    }
    let print_all = |es: &Vec<Exp>| -> Result<Vec<String>, String> {
        es.iter().map(|e| engine.printer.print(e, 0)).collect()
    };
    let requires_text = print_all(&requires)?;
    let ensures_text = print_all(&ensures)?;
    let mentions_ret = match &ret {
        Some(ret) => ensures.iter().any(|e| free_vars_exp(e).contains_key(ret)),
        None => false,
    };

    let mut callees: Vec<CalleeInfo> = Vec::new();
    let mut seen: HashSet<Fun> = HashSet::new();
    for callee in engine.callees.iter() {
        if seen.insert(callee.clone()) {
            callees.push(callee_info(ctx, callee));
        }
    }

    Ok(InferredSpec {
        requires: requires_text,
        ensures: ensures_text,
        returns: returns_text,
        ret_name: if mentions_ret { Some(ret_name) } else { None },
        callees,
    })
}

/// The name for the return value: the one in the source if there is one, otherwise a name
/// that no parameter uses.
fn pick_ret_name(function: &FunctionSst, param_names: &HashSet<VarIdent>) -> String {
    let source_name = &function.x.outer_ret.x.name.0;
    if function.x.has.has_return_name && is_source_ident(source_name) {
        return (**source_name).clone();
    }
    let mut name = "ret".to_string();
    while param_names.iter().any(|p| *p.0 == name) {
        name.push('_');
    }
    name
}

fn is_source_ident(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_alphabetic() || c == '_' => chars.all(|c| c.is_alphanumeric() || c == '_'),
        _ => false,
    }
}

/// A function's path as written in source (`crate::m::f` for the current crate), if every
/// segment of it can be named in source.
fn fun_source_path_opt(ctx: &Ctx, fun: &Fun) -> Option<String> {
    use crate::ast::CrateId;
    let krate = if fun.path.krate == ctx.global.crate_name {
        "crate".to_string()
    } else {
        match &fun.path.krate {
            CrateId::Internal => return None,
            CrateId::Core => "core".to_string(),
            CrateId::Alloc => "alloc".to_string(),
            CrateId::Vstd => "vstd".to_string(),
            CrateId::Id(name, _) => (**name).clone(),
        }
    };
    let mut path = krate;
    for segment in fun.path.segments.iter() {
        let name = segment.name()?;
        if !is_source_ident(name) {
            return None;
        }
        path.push_str("::");
        path.push_str(name);
    }
    Some(path)
}

/// A function's path for reports: as written in source where possible.
fn fun_source_path(ctx: &Ctx, fun: &Fun) -> String {
    fun_source_path_opt(ctx, fun).unwrap_or_else(|| crate::ast_util::fun_as_friendly_rust_name(fun))
}

// ---------------------------------------------------------------------------
// Expression construction
// ---------------------------------------------------------------------------

fn mk_bool(span: &Span, b: bool) -> Exp {
    crate::sst_util::sst_bool(span, b)
}

fn is_bool_const(e: &Exp, b: bool) -> bool {
    matches!(&strip(e).x, ExpX::Const(Constant::Bool(c)) if *c == b)
}

/// Look through wrappers that do not change the value.
fn strip(e: &Exp) -> &Exp {
    match &e.x {
        ExpX::Unary(
            UnaryOp::Trigger(..)
            | UnaryOp::CoerceMode { .. }
            | UnaryOp::MustBeFinalized
            | UnaryOp::MustBeElaborated,
            inner,
        ) => strip(inner),
        ExpX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_) | UnaryOpr::CustomErr(_), inner) => {
            strip(inner)
        }
        ExpX::Loc(inner) => strip(inner),
        _ => e,
    }
}

fn mk_binary(span: &Span, op: BinaryOp, e1: &Exp, e2: &Exp) -> Exp {
    SpannedTyped::new(span, &bool_typ(), ExpX::Binary(op, e1.clone(), e2.clone()))
}

fn mk_and(e1: &Exp, e2: &Exp) -> Exp {
    if is_bool_const(e1, true) || is_bool_const(e2, false) {
        e2.clone()
    } else if is_bool_const(e2, true) || is_bool_const(e1, false) {
        e1.clone()
    } else {
        mk_binary(&e1.span, BinaryOp::And, e1, e2)
    }
}

fn mk_implies(e1: &Exp, e2: &Exp) -> Exp {
    if is_bool_const(e1, true) || is_bool_const(e2, true) {
        e2.clone()
    } else if is_bool_const(e1, false) {
        mk_bool(&e1.span, true)
    } else {
        mk_binary(&e1.span, BinaryOp::Implies, e1, e2)
    }
}

fn mk_not(e: &Exp) -> Exp {
    match &strip(e).x {
        ExpX::Const(Constant::Bool(b)) => mk_bool(&e.span, !b),
        ExpX::Unary(UnaryOp::Not, inner) => inner.clone(),
        ExpX::Binary(BinaryOp::Eq, e1, e2) => mk_binary(&e.span, BinaryOp::Ne, e1, e2),
        ExpX::Binary(BinaryOp::Ne, e1, e2) => mk_binary(&e.span, BinaryOp::Eq, e1, e2),
        ExpX::Binary(BinaryOp::Inequality(op), e1, e2) => {
            let op = match op {
                InequalityOp::Le => InequalityOp::Gt,
                InequalityOp::Gt => InequalityOp::Le,
                InequalityOp::Lt => InequalityOp::Ge,
                InequalityOp::Ge => InequalityOp::Lt,
            };
            mk_binary(&e.span, BinaryOp::Inequality(op), e1, e2)
        }
        _ => SpannedTyped::new(&e.span, &bool_typ(), ExpX::Unary(UnaryOp::Not, e.clone())),
    }
}

fn mk_quant(span: &Span, quant: air::ast::Quant, x: &VarIdent, typ: &Typ, body: &Exp) -> Exp {
    let binder = Arc::new(VarBinderX { name: x.clone(), a: typ.clone() });
    let bndx = BndX::Quant(Quant { quant }, Arc::new(vec![binder]), Arc::new(vec![]), None);
    let bnd = crate::def::Spanned::new(span.clone(), bndx);
    SpannedTyped::new(span, &bool_typ(), ExpX::Bind(bnd, body.clone()))
}

/// Split a conjunction into its conjuncts, dropping `true`.
fn conjuncts(e: &Exp) -> Vec<Exp> {
    fn go(e: &Exp, out: &mut Vec<Exp>) {
        match &strip(e).x {
            ExpX::Binary(BinaryOp::And, e1, e2) => {
                go(e1, out);
                go(e2, out);
            }
            ExpX::Const(Constant::Bool(true)) => {}
            _ => out.push(e.clone()),
        }
    }
    let mut out = Vec::new();
    go(e, &mut out);
    out
}

/// If `e` is `x == rhs` or `rhs == x` with `x` not free in `rhs`, return `rhs`.
fn as_definition_of(e: &Exp, x: &VarIdent) -> Option<Exp> {
    let ExpX::Binary(BinaryOp::Eq, e1, e2) = &strip(e).x else {
        return None;
    };
    let is_x = |e: &Exp| matches!(&strip(e).x, ExpX::Var(y) if y == x);
    let rhs = if is_x(e1) {
        e2
    } else if is_x(e2) {
        e1
    } else {
        return None;
    };
    if free_vars_exp(rhs).contains_key(x) { None } else { Some(rhs.clone()) }
}

// ---------------------------------------------------------------------------
// Integer ranges
// ---------------------------------------------------------------------------

/// Whether every value of `r1` is a value of `r2`, on every supported architecture.
fn range_subset(r1: &IntRange, r2: &IntRange) -> bool {
    use IntRange::*;
    match (r1, r2) {
        _ if r1 == r2 => true,
        (_, Int) => true,
        (Nat | U(_) | USize, Nat) => true,
        (U(n), U(m)) => n <= m,
        (U(n), USize) => *n <= 32,
        (U(n), I(m)) => n < m,
        (U(n), ISize) => *n < 32,
        (I(n), I(m)) => n <= m,
        (I(n), ISize) => *n <= 32,
        _ => false,
    }
}

fn const_in_range(i: &BigInt, range: &IntRange) -> bool {
    let pow2 = |n: u32| BigInt::from(2).pow(n);
    let zero = BigInt::from(0);
    match range {
        IntRange::Int => true,
        IntRange::Nat => *i >= zero,
        IntRange::U(n) => *i >= zero && *i < pow2(*n),
        IntRange::USize => *i >= zero && *i < pow2(32),
        IntRange::I(n) => *i >= -pow2(*n - 1) && *i < pow2(*n - 1),
        IntRange::ISize => *i >= -pow2(31) && *i < pow2(31),
        IntRange::Char => false,
    }
}

fn int_range_of_typ(typ: &Typ) -> Option<IntRange> {
    match &*undecorate_typ(typ) {
        TypX::Int(range) => Some(*range),
        _ => None,
    }
}

fn range_is_nonneg(range: &IntRange) -> bool {
    matches!(range, IntRange::Nat | IntRange::U(_) | IntRange::USize | IntRange::Char)
}

/// Whether `e` is an expression whose static type bounds its value. Arithmetic nodes are
/// typed by their operands but compute over mathematical integers, so they are excluded.
fn typ_bounds_value(e: &Exp) -> bool {
    matches!(
        &strip(e).x,
        ExpX::Var(_)
            | ExpX::Call(..)
            | ExpX::CallLambda(..)
            | ExpX::UnaryOpr(UnaryOpr::Field(_), _)
            | ExpX::Unary(UnaryOp::Clip { .. }, _)
    )
}

/// The integer type that `e` has when printed as source: arithmetic is over `int`, while
/// variables, calls, fields and casts keep their declared type. `None` for a literal, which
/// takes whatever type its context needs, and for non-integers.
fn source_int_range(e: &Exp) -> Option<IntRange> {
    let e = strip(e);
    match &e.x {
        ExpX::Const(_) => None,
        ExpX::Binary(BinaryOp::Arith(_), _, _) => Some(IntRange::Int),
        ExpX::Unary(UnaryOp::Clip { range, .. }, _) => Some(*range),
        ExpX::If(_, e1, e2) => match (source_int_range(e1), source_int_range(e2)) {
            (Some(r1), Some(r2)) if r1 != r2 => Some(IntRange::Int),
            (Some(r), _) | (_, Some(r)) => Some(r),
            (None, None) => None,
        },
        _ => int_range_of_typ(&e.typ),
    }
}

fn is_nonneg(e: &Exp) -> bool {
    let e = strip(e);
    match &e.x {
        ExpX::Const(Constant::Int(i)) => *i >= BigInt::from(0),
        ExpX::Unary(UnaryOp::Clip { range, .. }, _) => range_is_nonneg(range),
        ExpX::Binary(
            BinaryOp::Arith(
                ArithOp::Add | ArithOp::Mul | ArithOp::EuclideanDiv | ArithOp::EuclideanMod,
            ),
            e1,
            e2,
        ) => is_nonneg(e1) && is_nonneg(e2),
        ExpX::If(_, e1, e2) => is_nonneg(e1) && is_nonneg(e2),
        _ if typ_bounds_value(e) => int_range_of_typ(&e.typ).is_some_and(|r| range_is_nonneg(&r)),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Symbolic execution
// ---------------------------------------------------------------------------

#[derive(Clone, Default)]
struct State {
    /// The current value of each assigned local, over the parameters and bound call results.
    store: HashMap<VarIdent, Exp>,
    /// Printed forms of the conditions known to hold on this path.
    facts: HashSet<String>,
    /// Printed forms of expressions known to lie in an integer range on this path.
    ranges: Vec<(String, IntRange)>,
}

struct Engine<'a> {
    ctx: &'a Ctx,
    span: Span,
    printer: Printer<'a>,
    ret: Option<(VarIdent, Typ)>,
    /// Names that a quantified call result must not reuse.
    used_names: HashSet<String>,
    fresh: u64,
    steps: u64,
    callees: Vec<Fun>,
}

const MAX_STEPS: u64 = 100_000;

impl<'a> Engine<'a> {
    fn key(&self, e: &Exp) -> Option<String> {
        self.printer.print(e, 0).ok()
    }

    fn in_range(&self, st: &State, e: &Exp, range: &IntRange) -> bool {
        let e = strip(e);
        match &e.x {
            ExpX::Const(Constant::Int(i)) => return const_in_range(i, range),
            ExpX::If(_, e1, e2) => {
                return self.in_range(st, e1, range) && self.in_range(st, e2, range);
            }
            ExpX::Unary(UnaryOp::Clip { range: r, .. }, _) if range_subset(r, range) => {
                return true;
            }
            _ => {}
        }
        if typ_bounds_value(e) {
            if let Some(r) = int_range_of_typ(&e.typ) {
                if range_subset(&r, range) {
                    return true;
                }
            }
        }
        match self.key(e) {
            Some(key) => st.ranges.iter().any(|(k, r)| *k == key && range_subset(r, range)),
            None => false,
        }
    }

    /// Remove integer clips and range conditions that are known to be redundant on this path.
    fn simplify(&self, st: &State, e: &Exp) -> Exp {
        crate::sst_visitor::map_exp_visitor(e, &mut |e| match &e.x {
            ExpX::Unary(UnaryOp::Clip { range, .. }, inner) if self.in_range(st, inner, range) => {
                inner.clone()
            }
            ExpX::UnaryOpr(UnaryOpr::HasType(typ), inner) => match &**typ {
                TypX::Int(range) if self.in_range(st, inner, range) => mk_bool(&e.span, true),
                _ => e.clone(),
            },
            ExpX::Unary(UnaryOp::Not, inner)
                if matches!(&inner.x, ExpX::Const(Constant::Bool(_))) =>
            {
                mk_not(inner)
            }
            _ => e.clone(),
        })
    }

    fn check_supported_exp(&self, e: &Exp) -> Result<(), String> {
        let mut scope = crate::sst_visitor::VisitorScopeMap::new();
        crate::sst_visitor::exp_visitor_check(e, &mut scope, &mut |e, _| match &e.x {
            ExpX::VarAt(..) | ExpX::VarLoc(..) | ExpX::Loc(..) | ExpX::Old(..) => {
                Err("reference to a place or to an earlier state".to_string())
            }
            _ => Ok(()),
        })
    }

    /// The value of `e` in the current state.
    fn eval(&self, st: &State, e: &Exp) -> Result<Exp, String> {
        self.check_supported_exp(e)?;
        let e = subst_exp(&HashMap::new(), &st.store, e);
        Ok(self.simplify(st, &e))
    }

    /// Record that `e` holds on this path. Returns false if that was already known.
    fn learn(&self, st: &mut State, e: &Exp) -> bool {
        if is_bool_const(e, true) {
            return false;
        }
        if let ExpX::UnaryOpr(UnaryOpr::HasType(typ), inner) = &strip(e).x {
            if let (TypX::Int(range), Some(key)) = (&**typ, self.key(inner)) {
                st.ranges.push((key, *range));
            }
        }
        match self.key(e) {
            Some(key) => st.facts.insert(key),
            None => true,
        }
    }

    /// `e` must hold here: it becomes part of the precondition.
    fn obligation(
        &mut self,
        work: VecDeque<Stm>,
        mut st: State,
        e: &Exp,
    ) -> Result<(Exp, Exp), String> {
        let mut pre_here = mk_bool(&e.span, true);
        for conjunct in conjuncts(e) {
            if self.learn(&mut st, &conjunct) {
                pre_here = mk_and(&pre_here, &conjunct);
            }
        }
        let (pre, post) = self.run(work, st)?;
        Ok((mk_and(&pre_here, &pre), post))
    }

    /// `e` may be assumed here: it guards the rest of the precondition and is part of the
    /// postcondition.
    fn assumption(
        &mut self,
        work: VecDeque<Stm>,
        mut st: State,
        e: &Exp,
    ) -> Result<(Exp, Exp), String> {
        let mut assumed = mk_bool(&e.span, true);
        for conjunct in conjuncts(e) {
            if self.learn(&mut st, &conjunct) {
                assumed = mk_and(&assumed, &conjunct);
            }
        }
        let (pre, post) = self.run(work, st)?;
        Ok((mk_implies(&assumed, &pre), mk_and(&assumed, &post)))
    }

    fn dest_var(dest: &Dest) -> Result<VarIdent, String> {
        match &dest.dest.x {
            ExpX::VarLoc(x) => Ok(x.clone()),
            ExpX::Loc(inner) => match &inner.x {
                ExpX::VarLoc(x) => Ok(x.clone()),
                _ => Err("assignment through a field, index, or reference".to_string()),
            },
            _ => Err("assignment through a field, index, or reference".to_string()),
        }
    }

    /// Returns (precondition, postcondition) of running `work` from `st`.
    fn run(&mut self, mut work: VecDeque<Stm>, mut st: State) -> Result<(Exp, Exp), String> {
        loop {
            self.steps += 1;
            if self.steps > MAX_STEPS {
                return Err("too many paths".to_string());
            }
            let Some(stm) = work.pop_front() else {
                let t = mk_bool(&self.span, true);
                return Ok((t.clone(), t));
            };
            match &stm.x {
                StmX::Block(stms) => {
                    for s in stms.iter().rev() {
                        work.push_front(s.clone());
                    }
                }
                StmX::Fuel(..) | StmX::RevealString(..) | StmX::RevealByteString(..) => {}
                StmX::Assert(_, _, e) => {
                    let e = self.eval(&st, e)?;
                    return self.obligation(work, st, &e);
                }
                StmX::Assume(e) => {
                    let e = self.eval(&st, e)?;
                    return self.assumption(work, st, &e);
                }
                StmX::Assign { lhs, rhs } => {
                    let x = Self::dest_var(lhs)?;
                    let value = self.eval(&st, rhs)?;
                    st.store.insert(x, value);
                }
                StmX::Return { ret_exp, .. } => {
                    let t = mk_bool(&stm.span, true);
                    let post = match (&self.ret, ret_exp) {
                        (Some((x, typ)), Some(e)) => {
                            let value = self.eval(&st, e)?;
                            let var = SpannedTyped::new(&stm.span, typ, ExpX::Var(x.clone()));
                            mk_binary(&stm.span, BinaryOp::Eq, &var, &value)
                        }
                        _ => t.clone(),
                    };
                    return Ok((t, post));
                }
                StmX::If(cond, s1, s2) => {
                    let cond = self.eval(&st, cond)?;
                    if is_bool_const(&cond, true) {
                        work.push_front(s1.clone());
                        continue;
                    }
                    if is_bool_const(&cond, false) {
                        if let Some(s2) = s2 {
                            work.push_front(s2.clone());
                        }
                        continue;
                    }
                    let not_cond = mk_not(&cond);
                    let mut work1 = work.clone();
                    work1.push_front(s1.clone());
                    let mut st1 = st.clone();
                    self.learn(&mut st1, &cond);
                    let (pre1, post1) = self.run(work1, st1)?;
                    if let Some(s2) = s2 {
                        work.push_front(s2.clone());
                    }
                    self.learn(&mut st, &not_cond);
                    let (pre2, post2) = self.run(work, st)?;
                    let pre = mk_and(&mk_implies(&cond, &pre1), &mk_implies(&not_cond, &pre2));
                    return Ok((pre, self.merge_posts(&cond, &post1, &post2)));
                }
                StmX::Call {
                    fun: CallTarget::Fun(fun),
                    typ_args,
                    args,
                    split: None,
                    dest,
                    body: None,
                    ..
                } => {
                    return self.call(work, st, &stm.span, fun, typ_args, args, dest);
                }
                StmX::Call { fun, split, body, .. } => {
                    return Err(format!(
                        "unsupported form of call: {}{}{}",
                        variant_name(fun),
                        if split.is_some() { ", split" } else { "" },
                        if body.is_some() { ", with body" } else { "" }
                    ));
                }
                StmX::Loop { .. } | StmX::BreakOrContinue { .. } => return Err("loop".to_string()),
                StmX::AssertBitVector { .. }
                | StmX::AssertQuery { .. }
                | StmX::AssertCompute(..) => {
                    return Err("assert-by proof block".to_string());
                }
                StmX::DeadEnd(_) => return Err("nested proof block".to_string()),
                StmX::OpenInvariant(_) => return Err("invariant block".to_string()),
                StmX::ClosureInner { .. } => return Err("closure".to_string()),
                StmX::Air(_) => return Err("inline AIR".to_string()),
            }
        }
    }

    /// The postcondition of `if cond { post1 } else { post2 }`.
    fn merge_posts(&self, cond: &Exp, post1: &Exp, post2: &Exp) -> Exp {
        if let (Some(k1), Some(k2)) = (self.key(post1), self.key(post2)) {
            if k1 == k2 {
                return post1.clone();
            }
        }
        // `ret == a` and `ret == b` merge to `ret == if cond { a } else { b }`.
        if let Some((ret, _)) = &self.ret {
            if let (Some(v1), Some(v2)) =
                (as_definition_of(post1, ret), as_definition_of(post2, ret))
            {
                let ExpX::Binary(_, lhs, _) = &strip(post1).x else { unreachable!() };
                let var = if matches!(&strip(lhs).x, ExpX::Var(x) if x == ret) {
                    lhs.clone()
                } else {
                    SpannedTyped::new(&post1.span, &v1.typ, ExpX::Var(ret.clone()))
                };
                let ite = SpannedTyped::new(
                    &cond.span,
                    &v1.typ,
                    ExpX::If(cond.clone(), v1.clone(), v2.clone()),
                );
                return mk_binary(&post1.span, BinaryOp::Eq, &var, &ite);
            }
        }
        SpannedTyped::new(
            &cond.span,
            &bool_typ(),
            ExpX::If(cond.clone(), post1.clone(), post2.clone()),
        )
    }

    fn call(
        &mut self,
        mut work: VecDeque<Stm>,
        mut st: State,
        span: &Span,
        fun: &Fun,
        typ_args: &crate::ast::Typs,
        args: &crate::sst::Exps,
        dest: &Option<Dest>,
    ) -> Result<(Exp, Exp), String> {
        let Some(callee) = self.ctx.func_sst_map.get(fun) else {
            return Err("call to a function with no declaration".to_string());
        };
        let callee = callee.clone();
        self.callees.push(fun.clone());
        let decl = &callee.x.decl;
        if decl.req_inv_pars.len() != args.len() || callee.x.typ_params.len() != typ_args.len() {
            return Err("unsupported form of call".to_string());
        }

        let mut typ_substs: HashMap<Ident, Typ> = HashMap::new();
        for (x, t) in callee.x.typ_params.iter().zip(typ_args.iter()) {
            typ_substs.insert(x.clone(), t.clone());
        }
        let mut substs: HashMap<VarIdent, Exp> = HashMap::new();
        for (par, arg) in decl.req_inv_pars.iter().zip(args.iter()) {
            substs.insert(par.x.name.clone(), self.eval(&st, arg)?);
        }
        // In a callee's specification, `old(x)` of a parameter is the argument's value.
        let entry_vars = |e: &Exp| {
            crate::sst_visitor::map_exp_visitor(e, &mut |e| match &e.x {
                ExpX::VarAt(x, VarAt::Pre) => e.new_x(ExpX::Var(x.clone())),
                _ => e.clone(),
            })
        };
        let instantiate = |this: &Self,
                           st: &State,
                           substs: &HashMap<VarIdent, Exp>,
                           e: &Exp|
         -> Result<Exp, String> {
            let e = entry_vars(e);
            this.check_supported_exp(&e)?;
            let e = subst_exp(&typ_substs, substs, &e);
            // Report failures at the call site, not inside the callee's declaration.
            let e = SpannedTyped::new(span, &e.typ, e.x.clone());
            Ok(this.simplify(st, &e))
        };

        // The callee's preconditions are obligations here.
        let mut pre_here = mk_bool(span, true);
        for req in decl.reqs.iter() {
            let req = instantiate(self, &st, &substs, req)?;
            for conjunct in conjuncts(&req) {
                if self.learn(&mut st, &conjunct) {
                    pre_here = mk_and(&pre_here, &conjunct);
                }
            }
        }

        let enss: Vec<Exp> = decl.enss.0.iter().chain(decl.enss.1.iter()).cloned().collect();
        let dest_var = match dest {
            Some(dest) => Some((Self::dest_var(dest)?, dest.dest.typ.clone())),
            None => None,
        };
        let ret_par = if callee.x.ens_has_return { decl.ens_pars.last().cloned() } else { None };

        let (pre, post) = match (dest_var, ret_par) {
            (Some((x, x_typ)), Some(ret_par)) => {
                let ret_name = &ret_par.x.name;
                let ens_conjuncts: Vec<Exp> = enss.iter().flat_map(|e| conjuncts(e)).collect();
                let definition =
                    ens_conjuncts.iter().find_map(|e| as_definition_of(&entry_vars(e), ret_name));
                if let Some(definition) = definition {
                    // One-point rule: the callee's ensures pins the result, so the result
                    // is that value and the remaining ensures are facts about it.
                    let value = instantiate(self, &st, &substs, &definition)?;
                    substs.insert(ret_name.clone(), value.clone());
                    st.store.insert(x, value.clone());
                    let mut assumed = mk_bool(span, true);
                    if let Some(range) = int_range_of_typ(&x_typ) {
                        // The result also has the destination's type.
                        if !self.in_range(&st, &value, &range) {
                            let has_type = UnaryOpr::HasType(Arc::new(TypX::Int(range)));
                            let e = ExpX::UnaryOpr(has_type, value.clone());
                            assumed = SpannedTyped::new(span, &bool_typ(), e);
                        }
                    }
                    for ens in ens_conjuncts.iter() {
                        let ens = instantiate(self, &st, &substs, ens)?;
                        let trivial = match &strip(&ens).x {
                            ExpX::Binary(BinaryOp::Eq, e1, e2) => {
                                match (self.key(e1), self.key(e2)) {
                                    (Some(k1), Some(k2)) => k1 == k2,
                                    _ => false,
                                }
                            }
                            _ => false,
                        };
                        if !trivial {
                            assumed = mk_and(&assumed, &ens);
                        }
                    }
                    self.assumption(work, st, &assumed)?
                } else {
                    // The result is some value satisfying the callee's ensures.
                    let name = loop {
                        self.fresh += 1;
                        let name = format!("r{}", self.fresh);
                        if self.used_names.insert(name.clone()) {
                            break name;
                        }
                    };
                    let bound = VarIdent(Arc::new(name), VarIdentDisambiguate::VirExprNoNumber);
                    let bound_exp = SpannedTyped::new(span, &x_typ, ExpX::Var(bound.clone()));
                    substs.insert(ret_name.clone(), bound_exp.clone());
                    st.store.insert(x, bound_exp);
                    let mut assumed = mk_bool(span, true);
                    for ens in ens_conjuncts.iter() {
                        assumed = mk_and(&assumed, &instantiate(self, &st, &substs, ens)?);
                    }
                    for conjunct in conjuncts(&assumed) {
                        self.learn(&mut st, &conjunct);
                    }
                    let (pre, post) = self.run(work, st)?;
                    let pre = mk_implies(&assumed, &pre);
                    let post = mk_and(&assumed, &post);
                    // Where the result is used, the precondition must hold for every such
                    // value and the postcondition holds for some such value.
                    let uses = |e: &Exp| free_vars_exp(e).contains_key(&bound);
                    let pre = if uses(&pre) {
                        mk_quant(span, air::ast::Quant::Forall, &bound, &x_typ, &pre)
                    } else {
                        pre
                    };
                    let post = if uses(&post) {
                        mk_quant(span, air::ast::Quant::Exists, &bound, &x_typ, &post)
                    } else {
                        post
                    };
                    (pre, post)
                }
            }
            (None, None) => {
                let mut assumed = mk_bool(span, true);
                for ens in enss.iter() {
                    assumed = mk_and(&assumed, &instantiate(self, &st, &substs, ens)?);
                }
                self.assumption(std::mem::take(&mut work), st, &assumed)?
            }
            _ => return Err("unsupported form of call".to_string()),
        };
        Ok((mk_and(&pre_here, &pre), post))
    }
}

// ---------------------------------------------------------------------------
// Printing as Verus source
// ---------------------------------------------------------------------------

// Precedence levels; an expression is parenthesized when its level is below the context's.
const P_IMPLIES: u32 = 1;
const P_OR: u32 = 3;
const P_AND: u32 = 4;
const P_CMP: u32 = 5;
const P_ADD: u32 = 10;
const P_MUL: u32 = 11;
const P_AS: u32 = 12;
const P_UNARY: u32 = 13;
const P_ATOM: u32 = 14;

struct Printer<'a> {
    ctx: &'a Ctx,
    ret: Option<VarIdent>,
    ret_name: String,
}

fn int_range_name(range: &IntRange) -> String {
    crate::ast_util::int_range_to_type_string(range)
}

impl<'a> Printer<'a> {
    fn var(&self, x: &VarIdent) -> Result<String, String> {
        if Some(x) == self.ret.as_ref() {
            return Ok(self.ret_name.clone());
        }
        if is_source_ident(&x.0) {
            Ok((*x.0).clone())
        } else {
            Err(format!("cannot print internal variable {}", x.0))
        }
    }

    fn typ(&self, typ: &Typ) -> Result<String, String> {
        match &*undecorate_typ(typ) {
            TypX::Bool => Ok("bool".to_string()),
            TypX::Int(range) => Ok(int_range_name(range)),
            _ => Err(format!("cannot print this type: {}", describe_typ(typ))),
        }
    }

    /// `e` has integer type `range`, as bounds on `e`.
    fn has_int_range(&self, e: &Exp, range: &IntRange) -> Result<(String, u32), String> {
        let s = self.print(e, P_CMP + 1)?;
        let name = int_range_name(range);
        let lower = if is_nonneg(e) {
            None
        } else if range_is_nonneg(range) {
            Some(format!("0 <= {}", s))
        } else {
            Some(format!("{}::MIN <= {}", name, s))
        };
        let upper = match range {
            IntRange::Int | IntRange::Nat => None,
            IntRange::Char => return Err("cannot print a char range condition".to_string()),
            _ => Some(format!("{} <= {}::MAX", s, name)),
        };
        Ok(match (lower, upper) {
            (None, None) => ("true".to_string(), P_ATOM),
            (Some(s), None) | (None, Some(s)) => (s, P_CMP),
            (Some(lower), Some(upper)) => (format!("{} && {}", lower, upper), P_AND),
        })
    }

    fn call(&self, fun: &Fun, args: &[Exp]) -> Result<(String, u32), String> {
        let path = crate::ast_util::fun_as_friendly_rust_name(fun);
        let Some(name) = fun.path.segments.last().and_then(|s| s.name()) else {
            return Err(format!("cannot print a call to {}", path));
        };
        let params = self.ctx.func_map.get(fun).map(|f| f.x.params.clone());
        let is_method = match &params {
            Some(params) => params.first().is_some_and(|p| p.x.name.0.as_str() == "self"),
            None => false,
        };
        // Arguments are cast where their printed type differs from the parameter's.
        let print_arg = |i: usize, prec: u32| -> Result<String, String> {
            let expected = match &params {
                Some(params) if i < params.len() => int_range_of_typ(&params[i].x.typ),
                _ => None,
            };
            self.print_as(&args[i], expected, prec)
        };
        if is_method && args.len() >= 1 {
            let receiver = print_arg(0, P_ATOM)?;
            let rest: Result<Vec<String>, String> =
                (1..args.len()).map(|i| print_arg(i, 0)).collect();
            let rest = rest?;
            return Ok(match (path.as_str(), rest.len()) {
                ("vstd::view::View::view", 0) => (format!("{}@", receiver), P_ATOM),
                ("vstd::seq::Seq::index", 1) => (format!("{}[{}]", receiver, rest[0]), P_ATOM),
                _ => (format!("{}.{}({})", receiver, name, rest.join(", ")), P_ATOM),
            });
        }
        let Some(source_path) = fun_source_path_opt(self.ctx, fun) else {
            return Err(format!("cannot print a call to {}", path));
        };
        let args: Result<Vec<String>, String> = (0..args.len()).map(|i| print_arg(i, 0)).collect();
        Ok((format!("{}({})", source_path, args?.join(", ")), P_ATOM))
    }

    /// Print `e` where source of integer type `expected` is needed, casting if `e` would
    /// print with a different integer type.
    fn print_as(&self, e: &Exp, expected: Option<IntRange>, prec: u32) -> Result<String, String> {
        match (expected, source_int_range(e)) {
            (Some(expected), Some(actual)) if expected != actual => {
                let s = format!("{} as {}", self.print(e, P_AS)?, int_range_name(&expected));
                Ok(if P_AS >= prec { s } else { format!("({})", s) })
            }
            _ => self.print(e, prec),
        }
    }

    /// Print `e`, parenthesized if it binds more loosely than `prec`.
    fn print(&self, e: &Exp, prec: u32) -> Result<String, String> {
        let (s, inner) = self.print_prec(e)?;
        Ok(if inner >= prec { s } else { format!("({})", s) })
    }

    fn print_prec(&self, e: &Exp) -> Result<(String, u32), String> {
        let e = strip(e);
        let binary = |op: &str, level: u32, left: u32, right: u32, e1: &Exp, e2: &Exp| {
            let s = format!("{} {} {}", self.print(e1, left)?, op, self.print(e2, right)?);
            Ok::<(String, u32), String>((s, level))
        };
        match &e.x {
            ExpX::Const(Constant::Bool(b)) => Ok((format!("{}", b), P_ATOM)),
            ExpX::Const(Constant::Int(i)) => {
                Ok((format!("{}", i), if *i < BigInt::from(0) { P_UNARY } else { P_ATOM }))
            }
            ExpX::Var(x) => Ok((self.var(x)?, P_ATOM)),
            ExpX::Unary(UnaryOp::Not, inner) => {
                Ok((format!("!{}", self.print(inner, P_UNARY)?), P_UNARY))
            }
            ExpX::Unary(UnaryOp::Clip { range, .. }, inner) => {
                Ok((format!("{} as {}", self.print(inner, P_AS)?, int_range_name(range)), P_AS))
            }
            ExpX::UnaryOpr(UnaryOpr::HasType(typ), inner) => match &**typ {
                TypX::Int(range) => self.has_int_range(inner, range),
                _ => Err(format!("cannot print a type condition: {}", describe_typ(typ))),
            },
            ExpX::UnaryOpr(UnaryOpr::Field(field), inner) => {
                let is_enum = match self.ctx.datatype_map.get(&field.datatype) {
                    Some(datatype) => datatype.x.variants.len() != 1,
                    None => false,
                };
                let inner = self.print(inner, P_ATOM)?;
                Ok(if is_enum {
                    (format!("{}->{}_{}", inner, field.variant, field.field), P_ATOM)
                } else {
                    (format!("{}.{}", inner, field.field), P_ATOM)
                })
            }
            ExpX::UnaryOpr(UnaryOpr::IsVariant { variant, .. }, inner) => {
                Ok((format!("{} is {}", self.print(inner, P_ATOM)?, variant), P_CMP))
            }
            ExpX::Binary(op, e1, e2) => match op {
                BinaryOp::And => binary("&&", P_AND, P_AND, P_AND + 1, e1, e2),
                BinaryOp::Or => binary("||", P_OR, P_OR, P_OR + 1, e1, e2),
                BinaryOp::Implies => binary("==>", P_IMPLIES, P_IMPLIES + 1, P_IMPLIES, e1, e2),
                BinaryOp::Eq => binary("==", P_CMP, P_CMP + 1, P_CMP + 1, e1, e2),
                BinaryOp::Ne => binary("!=", P_CMP, P_CMP + 1, P_CMP + 1, e1, e2),
                BinaryOp::Inequality(op) => {
                    let op = match op {
                        InequalityOp::Le => "<=",
                        InequalityOp::Ge => ">=",
                        InequalityOp::Lt => "<",
                        InequalityOp::Gt => ">",
                    };
                    binary(op, P_CMP, P_CMP + 1, P_CMP + 1, e1, e2)
                }
                BinaryOp::Arith(op) => match op {
                    ArithOp::Add => binary("+", P_ADD, P_ADD, P_ADD + 1, e1, e2),
                    ArithOp::Sub => binary("-", P_ADD, P_ADD, P_ADD + 1, e1, e2),
                    ArithOp::Mul => binary("*", P_MUL, P_MUL, P_MUL + 1, e1, e2),
                    ArithOp::EuclideanDiv => binary("/", P_MUL, P_MUL, P_MUL + 1, e1, e2),
                    ArithOp::EuclideanMod => binary("%", P_MUL, P_MUL, P_MUL + 1, e1, e2),
                },
                _ => Err(format!("cannot print this operator: {}", variant_name(op))),
            },
            ExpX::If(cond, e1, e2) => {
                // Both branches must print with the same type.
                let expected = source_int_range(e);
                let s = format!(
                    "if {} {{ {} }} else {{ {} }}",
                    self.print(cond, 0)?,
                    self.print_as(e1, expected, 0)?,
                    self.print_as(e2, expected, 0)?
                );
                // Parenthesized everywhere except as a whole clause.
                Ok((s, 0))
            }
            ExpX::Call(CallFun::Fun(fun, _), _, args) => self.call(fun, args),
            ExpX::Bind(bnd, body) => match &bnd.x {
                BndX::Quant(quant, binders, _, _) => {
                    let q = match quant.quant {
                        air::ast::Quant::Forall => "forall",
                        air::ast::Quant::Exists => "exists",
                    };
                    let binders: Result<Vec<String>, String> = binders
                        .iter()
                        .map(|b| Ok(format!("{}: {}", self.var(&b.name)?, self.typ(&b.a)?)))
                        .collect();
                    Ok((format!("{}|{}| {}", q, binders?.join(", "), self.print(body, 0)?), 0))
                }
                _ => Err(format!("cannot print this binder: {}", variant_name(&bnd.x))),
            },
            ExpX::Ctor(Dt::Tuple(_), _, binders) => {
                let fields: Result<Vec<String>, String> =
                    binders.iter().map(|b| self.print(&b.a, 0)).collect();
                let fields = fields?;
                let comma = if fields.len() == 1 { "," } else { "" };
                Ok((format!("({}{})", fields.join(", "), comma), P_ATOM))
            }
            _ => Err(format!("cannot print this expression: {}", describe_exp(e))),
        }
    }
}

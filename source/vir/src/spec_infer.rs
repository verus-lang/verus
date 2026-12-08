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
    /// Spec functions that the clauses call and that do not exist yet.
    pub helpers: Vec<HelperInfo>,
}

/// A spec function to add to a type, through which the specification of a function reads a
/// field, or builds a value, that is private where the function is visible:
/// `pub closed spec fn name(&self) -> FieldType { self.field }`, or for `field: None`
/// `pub closed spec fn name(field1: Type1, ..) -> Self { Self { field1, .. } }`.
/// For an enum, `variant` is the variant whose field is read or that is built.
#[derive(Clone)]
pub struct HelperInfo {
    /// The type, as a path in source.
    pub typ: String,
    /// Where the type is declared.
    pub span: Span,
    pub variant: Option<String>,
    pub field: Option<String>,
    pub name: String,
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
    let helpers = Helpers::new(ctx);
    for function in krate.functions.iter() {
        let in_module = function.x.owning_module.as_ref() == Some(&ctx.module.x.path);
        let check = match &function.x.exec_proof_check {
            Some(check) if in_module && function.x.mode == crate::ast::Mode::Exec => check,
            _ => continue,
        };
        let outcome = if function.x.has.has_requires || function.x.has.has_ensures {
            Outcome::Skipped
        } else {
            match infer_function(ctx, &helpers, function, check) {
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
        ExpX::Call(CallFun::InternalFun(f), _, _) => format!("call {}", variant_name(f)),
        ExpX::Call(f, _, _) => format!("call {}", variant_name(f)),
        ExpX::Ctor(Dt::Path(path), _, _) => {
            format!("constructor of {}", crate::ast_util::path_as_friendly_rust_name(path))
        }
        ExpX::Const(c) => format!("constant {}", variant_name(c)),
        x => variant_name(x),
    }
}

/// What a spec function is, if its whole body reads one field of its only parameter or
/// builds a struct from its parameters.
#[derive(Clone)]
enum HelperShape {
    Field(crate::ast::FieldOpr),
    /// The struct, and for each parameter the field it initializes.
    Ctor(Dt, Ident, Vec<Ident>),
}

fn helper_shape(ctx: &Ctx, function: &FunctionSst) -> Option<HelperShape> {
    if function.x.mode != crate::ast::Mode::Spec {
        return None;
    }
    let body = &function.x.axioms.spec_axioms.as_ref()?.body_exp;
    let pars = &function.x.pars;
    let par_of = |e: &Exp| match &strip(e).x {
        ExpX::Var(x) => pars.iter().position(|p| p.x.name == *x),
        _ => None,
    };
    // The declared type of a field. The function must have exactly that type where it stands
    // for the field: references and smart pointers do not show in the body.
    let field_typ = |dt: &Dt, variant: &Ident, field: &Ident| -> Option<Typ> {
        let datatype = ctx.datatype_map.get(dt)?;
        let variant = datatype.x.variants.iter().find(|v| v.name == *variant)?;
        Some(variant.fields.iter().find(|f| f.name == *field)?.a.0.clone())
    };
    let same = crate::ast_util::types_equal;
    match &strip(body).x {
        ExpX::UnaryOpr(UnaryOpr::Field(opr), inner)
            if pars.len() == 1 && par_of(inner) == Some(0) =>
        {
            let typ = field_typ(&opr.datatype, &opr.variant, &opr.field)?;
            same(&typ, &function.x.inner_ret.x.typ).then(|| HelperShape::Field(opr.clone()))
        }
        ExpX::Ctor(dt @ Dt::Path(_), variant, binders) if binders.len() == pars.len() => {
            let mut fields: Vec<Option<Ident>> = vec![None; pars.len()];
            for b in binders.iter() {
                let i = par_of(&b.a)?;
                if !same(&field_typ(dt, variant, &b.name)?, &pars[i].x.typ) {
                    return None;
                }
                fields[i] = Some(b.name.clone());
            }
            let fields: Option<Vec<Ident>> = fields.into_iter().collect();
            Some(HelperShape::Ctor(dt.clone(), variant.clone(), fields?))
        }
        _ => None,
    }
}

/// The spec functions of the crate that read a field or build a struct or enum variant.
struct Helpers {
    shapes: HashMap<Fun, HelperShape>,
    /// By datatype, variant and field.
    field: HashMap<(Dt, Ident, Ident), Fun>,
    /// By datatype and variant.
    ctor: HashMap<(Dt, Ident), Fun>,
    /// The names of all functions, to keep new names apart from them.
    names: HashSet<String>,
}

impl Helpers {
    fn new(ctx: &Ctx) -> Helpers {
        let mut helpers = Helpers {
            shapes: HashMap::new(),
            field: HashMap::new(),
            ctor: HashMap::new(),
            names: HashSet::new(),
        };
        let mut funs: Vec<&Fun> = ctx.func_sst_map.keys().collect();
        funs.sort();
        for fun in funs {
            helpers.names.insert(crate::ast_util::fun_as_friendly_rust_name(fun));
            let Some(shape) = helper_shape(ctx, &ctx.func_sst_map[fun]) else {
                continue;
            };
            match &shape {
                HelperShape::Field(opr) => {
                    let key = (opr.datatype.clone(), opr.variant.clone(), opr.field.clone());
                    helpers.field.entry(key).or_insert(fun.clone());
                }
                HelperShape::Ctor(dt, variant, _) => {
                    helpers.ctor.entry((dt.clone(), variant.clone())).or_insert(fun.clone());
                }
            }
            helpers.shapes.insert(fun.clone(), shape);
        }
        helpers
    }
}

fn infer_function(
    ctx: &Ctx,
    helpers: &Helpers,
    function: &FunctionSst,
    check: &FuncCheckSst,
) -> Result<InferredSpec, String> {
    if function.x.has.is_recursive {
        return Err("recursive function".to_string());
    }
    let param_names: HashSet<VarIdent> = function.x.pars.iter().map(|p| p.x.name.clone()).collect();
    let ret = check.post_condition.dest.clone();
    let ret_name = pick_ret_name(function, &param_names);
    let mut engine = Engine {
        ctx,
        span: function.span.clone(),
        printer: Printer {
            ctx,
            ret: ret.clone(),
            ret_name: ret_name.clone(),
            renamed: Default::default(),
            helpers,
            visibility: match ctx.func_map.get(&function.x.name) {
                Some(f) => f.x.visibility.clone(),
                None => crate::ast::Visibility { restricted_to: None },
            },
            needed: Default::default(),
            in_requires: Default::default(),
        },
        ret: ret.as_ref().map(|x| (x.clone(), function.x.inner_ret.x.typ.clone())),
        used_names: param_names
            .iter()
            .map(|p| (*p.0).clone())
            .chain(std::iter::once(ret_name.clone()))
            .collect(),
        fresh: 0,
        steps: 0,
        callees: Vec::new(),
        undetermined_fields: HashMap::new(),
    };
    // A `&mut` parameter starts at `*old(x)` and ends at `*final(x)`.
    let mut state = State::default();
    for par in function.x.pars.iter() {
        if let TypX::MutRef(target) = &*par.x.typ {
            let at_entry = SpannedTyped::new(
                &par.span,
                &par.x.typ,
                ExpX::VarAt(par.x.name.clone(), VarAt::Pre),
            );
            let current = ExpX::Unary(UnaryOp::MutRefCurrent, at_entry.clone());
            let future = ExpX::Unary(
                UnaryOp::MutRefFuture(crate::ast::MutRefFutureSourceName::Final),
                at_entry,
            );
            state.current.insert(par.x.name.clone(), SpannedTyped::new(&par.span, target, current));
            state.future.insert(par.x.name.clone(), SpannedTyped::new(&par.span, target, future));
        }
    }
    let work: VecDeque<Stm> = VecDeque::from(vec![check.body.clone()]);
    let (pre, post) = engine.run(work, state)?;

    let requires = conjuncts(&pre);
    let mut ensures = conjuncts(&post);
    // A postcondition `ret == e` is reported as `returns e`, which must have the return type.
    let mut returns_text: Option<String> = None;
    if let Some(ret) = &ret {
        let definition =
            ensures.iter().enumerate().find_map(|(i, e)| Some((i, as_definition_of(e, ret)?)));
        if let Some((i, value)) = definition {
            let ret_typ = &function.x.inner_ret.x.typ;
            returns_text = Some(match (&strip(&value).x, int_range_of_typ(ret_typ)) {
                // A literal alone has no type; the suffix gives it the return type.
                (ExpX::Const(Constant::Int(i)), Some(range)) => {
                    format!("{}{}", i, int_range_name(&range))
                }
                _ => engine.printer.print_at(&value, ret_typ, &HashMap::new(), 0)?,
            });
            ensures.remove(i);
        }
    }
    let print_all = |es: &Vec<Exp>| -> Result<Vec<String>, String> {
        es.iter().map(|e| engine.printer.print(e, 0)).collect()
    };
    engine.printer.in_requires.set(true);
    let requires_text = print_all(&requires);
    engine.printer.in_requires.set(false);
    let requires_text = requires_text?;
    let ensures_text = print_all(&ensures)?;
    // Verus takes the preconditions of a trait method's implementation from the trait.
    if matches!(&function.x.kind, crate::ast::FunctionKind::TraitMethodImpl { .. })
        && !requires_text.is_empty()
    {
        return Err("trait method implementation needs a precondition".to_string());
    }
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
        helpers: engine.printer.needed.take(),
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
    source_path(ctx, &fun.path)
}

/// A path as written in source (`crate::m::x` for the current crate), if every segment of it
/// can be named in source.
fn source_path(ctx: &Ctx, path: &crate::ast::Path) -> Option<String> {
    use crate::ast::CrateId;
    let krate = if path.krate == ctx.global.crate_name {
        "crate".to_string()
    } else {
        match &path.krate {
            CrateId::Internal => return None,
            CrateId::Core => "core".to_string(),
            CrateId::Alloc => "alloc".to_string(),
            CrateId::Vstd => "vstd".to_string(),
            CrateId::Id(name, _) => (**name).clone(),
        }
    };
    let mut text = krate;
    for segment in path.segments.iter() {
        let name = segment.name()?;
        if !is_source_ident(name) {
            return None;
        }
        text.push_str("::");
        text.push_str(name);
    }
    // Standard library items that are defined in a private module and exported by its parent.
    for (private, public) in [
        ("core::num::nonzero::", "core::num::"),
        ("core::ops::range::", "core::ops::"),
        ("core::mem::maybe_uninit::", "core::mem::"),
        ("core::io::error::", "std::io::"),
        ("core::slice::index::", "core::slice::"),
        ("core::iter::traits::iterator::", "core::iter::"),
        ("core::iter::traits::double_ended::", "core::iter::"),
        ("core::iter::traits::exact_size::", "core::iter::"),
        ("core::iter::traits::collect::", "core::iter::"),
    ] {
        if let Some(rest) = text.strip_prefix(private) {
            text = format!("{}{}", public, rest);
        }
    }
    Some(text)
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
        ExpX::UnaryOpr(
            UnaryOpr::Box(_) | UnaryOpr::Unbox(_) | UnaryOpr::CustomErr(_) | UnaryOpr::ProofNote(_),
            inner,
        ) => strip(inner),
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
            | ExpX::Unary(UnaryOp::MutRefCurrent | UnaryOp::MutRefFuture(_), _)
            | ExpX::Binary(BinaryOp::Index(..), _, _)
    )
}

/// The integer type that `e` has when printed as source: arithmetic is over `int`, while
/// variables, calls, fields and casts keep their declared type. `None` for a literal, which
/// takes whatever type its context needs, and for non-integers.
fn source_int_range(e: &Exp) -> Option<IntRange> {
    let e = strip(e);
    match &e.x {
        ExpX::Const(_) => None,
        ExpX::Unary(UnaryOp::CastToInteger, _) => Some(IntRange::Int),
        ExpX::UnaryOpr(UnaryOpr::IntegerTypeBound(kind), bits) => {
            Printer::integer_type_bound(kind, bits).map(|(_, range)| range)
        }
        ExpX::Binary(BinaryOp::Arith(_), _, _) => Some(IntRange::Int),
        ExpX::Unary(UnaryOp::Clip { range, .. }, _) => Some(*range),
        ExpX::If(_, e1, e2) => match (source_int_range(e1), source_int_range(e2)) {
            (Some(r1), Some(r2)) if r1 != r2 => Some(IntRange::Int),
            (Some(r), _) | (_, Some(r)) => Some(r),
            // Two literals: the first is printed with the expression's type as its suffix.
            (None, None) => int_range_of_typ(&e.typ),
        },
        _ => int_range_of_typ(&e.typ),
    }
}

/// `typ`, or its argument in `typ_args` if it is a type parameter.
fn resolve_typ(typ: &Typ, typ_args: &HashMap<Ident, Typ>) -> Typ {
    match &**typ {
        TypX::TypParam(x) => typ_args.get(x).unwrap_or(typ).clone(),
        _ => typ.clone(),
    }
}

/// How many `&` a type starts with, where a type parameter stands for its argument in
/// `typ_args`.
fn ref_depth(typ: &Typ, typ_args: &HashMap<Ident, Typ>) -> usize {
    match &**typ {
        TypX::Decorate(crate::ast::TypDecoration::Ref, _, inner) => 1 + ref_depth(inner, typ_args),
        TypX::TypParam(x) => typ_args.get(x).map_or(0, |t| ref_depth(t, &HashMap::new())),
        _ => 0,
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

/// What an assumption says about a mutable reference.
enum ReferenceStep {
    /// The reference is new, to a value of this type.
    Borrow(VarIdent, Typ),
    /// The new reference points to this value.
    Points(VarIdent, Exp),
    /// The reference's borrow ends.
    Resolve(VarIdent),
}

/// If `value` is a constructor with the variable `bound` as a field, directly or inside the
/// constructor of a field: the expression that reads that field of `whole`.
fn field_holding(whole: &Exp, value: &Exp, bound: &VarIdent) -> Option<Exp> {
    let ExpX::Ctor(dt @ Dt::Path(_), variant, binders) = &strip(value).x else {
        return None;
    };
    binders.iter().find_map(|b| {
        let opr = crate::ast::FieldOpr {
            datatype: dt.clone(),
            variant: variant.clone(),
            field: b.name.clone(),
            get_variant: false,
            check: crate::ast::VariantCheck::None,
        };
        let read = SpannedTyped::new(
            &whole.span,
            &b.a.typ,
            ExpX::UnaryOpr(UnaryOpr::Field(opr), whole.clone()),
        );
        match &strip(&b.a).x {
            ExpX::Var(x) if x == bound => Some(read),
            _ => field_holding(&read, &b.a, bound),
        }
    })
}

/// A place as the expression that reads it.
fn place_value(place: &Exp) -> Exp {
    crate::sst_visitor::map_exp_visitor(place, &mut |e| match &e.x {
        ExpX::Loc(inner) => inner.clone(),
        ExpX::VarLoc(x) => e.new_x(ExpX::Var(x.clone())),
        _ => e.clone(),
    })
}

#[derive(Clone, Default)]
struct State {
    /// The current value of each assigned local, over the parameters and bound call results.
    store: HashMap<VarIdent, Exp>,
    /// Printed forms of the conditions known to hold on this path.
    facts: HashSet<String>,
    /// Printed forms of expressions known to lie in an integer range on this path.
    ranges: Vec<(String, IntRange)>,
    /// For each mutable reference (a `&mut` parameter, or the temporary of a `&mut` borrow),
    /// the value it points to now.
    current: HashMap<VarIdent, Exp>,
    /// For each mutable reference, the value it will point to when the borrow ends: for a
    /// parameter, the `*final(x)` of the specification; for a borrow, a variable that stands
    /// for it until something determines it.
    future: HashMap<VarIdent, Exp>,
    /// The variables that stand for undetermined final values.
    pending: HashSet<VarIdent>,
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
    /// For the variable that stands for the final value of a borrow: the variables that
    /// stand for fields of that value which a callee left undetermined.
    undetermined_fields: HashMap<VarIdent, Vec<(VarIdent, Typ)>>,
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
                TypX::MutRef(_) => mk_bool(&e.span, true),
                _ => e.clone(),
            },
            ExpX::Unary(UnaryOp::Not, inner)
                if matches!(&inner.x, ExpX::Const(Constant::Bool(_))) =>
            {
                mk_not(inner)
            }
            ExpX::Binary(BinaryOp::And, e1, e2)
                if [e1, e2].iter().any(|x| matches!(&x.x, ExpX::Const(Constant::Bool(_)))) =>
            {
                mk_and(e1, e2)
            }
            // Comparisons that the operands' types or values decide.
            ExpX::Binary(BinaryOp::Inequality(op), e1, e2) => {
                match (op, &strip(e1).x, &strip(e2).x) {
                    (_, ExpX::Const(Constant::Int(i1)), ExpX::Const(Constant::Int(i2))) => {
                        let holds = match op {
                            InequalityOp::Le => i1 <= i2,
                            InequalityOp::Ge => i1 >= i2,
                            InequalityOp::Lt => i1 < i2,
                            InequalityOp::Gt => i1 > i2,
                        };
                        mk_bool(&e.span, holds)
                    }
                    (InequalityOp::Le, ExpX::Const(Constant::Int(i)), _)
                        if *i == BigInt::from(0) && is_nonneg(e2) =>
                    {
                        mk_bool(&e.span, true)
                    }
                    _ => e.clone(),
                }
            }
            // A helper whose body is visible in this module is replaced by the field read or
            // the constructor it stands for.
            ExpX::Call(CallFun::Fun(fun, _), _, args) => {
                match self.printer.helpers.shapes.get(fun) {
                    Some(shape) if self.body_is_visible(fun) => match shape {
                        // A field of a constructor is that field's value.
                        HelperShape::Field(opr) => {
                            self.project(st, e, &args[0], opr).unwrap_or_else(|| {
                                let field = UnaryOpr::Field(opr.clone());
                                e.new_x(ExpX::UnaryOpr(field, args[0].clone()))
                            })
                        }
                        HelperShape::Ctor(dt, variant, fields) => {
                            let binders = fields
                                .iter()
                                .zip(args.iter())
                                .map(|(f, a)| {
                                    Arc::new(air::ast::BinderX { name: f.clone(), a: a.clone() })
                                })
                                .collect();
                            e.new_x(ExpX::Ctor(dt.clone(), variant.clone(), Arc::new(binders)))
                        }
                    },
                    _ => e.clone(),
                }
            }
            // What a mutable reference points to now, and at the end of its borrow.
            ExpX::Unary(UnaryOp::MutRefCurrent, inner) => match &strip(inner).x {
                ExpX::Var(x) => st.current.get(x).cloned().unwrap_or_else(|| e.clone()),
                _ => e.clone(),
            },
            ExpX::Unary(UnaryOp::MutRefFuture(_), inner) => match &strip(inner).x {
                ExpX::Var(x) => st.future.get(x).cloned().unwrap_or_else(|| e.clone()),
                _ => e.clone(),
            },
            // An integer literal is an `int` already.
            ExpX::Unary(UnaryOp::CastToInteger, inner)
                if matches!(&strip(inner).x, ExpX::Const(Constant::Int(_))) =>
            {
                inner.clone()
            }
            ExpX::If(cond, e1, e2) => self.mk_if(st, e, cond, e1, e2),
            ExpX::UnaryOpr(UnaryOpr::IsVariant { datatype, variant }, inner) => {
                // A tuple or struct pattern asks whether the value is its only variant.
                let single = match datatype {
                    Dt::Tuple(_) => true,
                    Dt::Path(_) => {
                        self.ctx.datatype_map.get(datatype).is_some_and(|d| d.x.variants.len() == 1)
                    }
                };
                if single {
                    mk_bool(&e.span, true)
                } else {
                    self.is_variant(st, e, inner, variant).unwrap_or_else(|| e.clone())
                }
            }
            ExpX::UnaryOpr(UnaryOpr::Field(field), inner) => {
                self.project(st, e, inner, field).unwrap_or_else(|| e.clone())
            }
            // Only a value holding a mutable reference has anything to resolve, and those
            // are not supported.
            ExpX::UnaryOpr(UnaryOpr::HasResolved(_), _) => mk_bool(&e.span, true),
            // `let x = v; body` is `body` with `v` for `x`.
            ExpX::Bind(bnd, body) => match &bnd.x {
                BndX::Let(binders) => {
                    let substs: HashMap<VarIdent, Exp> =
                        binders.iter().map(|b| (b.name.clone(), b.a.clone())).collect();
                    // Simplify again: the values can decide conditions in the body.
                    self.simplify(st, &subst_exp(&HashMap::new(), &substs, body))
                }
                _ => e.clone(),
            },
            _ => e.clone(),
        })
    }

    /// `if cond { e1 } else { e2 }`, reduced where `cond` is decided on this path or the
    /// branches are boolean constants. `like` gives the span and type.
    fn mk_if(&self, st: &State, like: &Exp, cond: &Exp, e1: &Exp, e2: &Exp) -> Exp {
        let known = |c: &Exp| self.key(c).is_some_and(|k| st.facts.contains(&k));
        if is_bool_const(cond, true) || known(cond) {
            e1.clone()
        } else if is_bool_const(cond, false) || known(&mk_not(cond)) {
            e2.clone()
        } else if is_bool_const(e1, true) && is_bool_const(e2, false) {
            cond.clone()
        } else if is_bool_const(e1, false) && is_bool_const(e2, true) {
            mk_not(cond)
        } else if is_bool_const(e1, true) && is_bool_const(e2, true) {
            e1.clone()
        } else if is_bool_const(e1, false) && is_bool_const(e2, false) {
            e1.clone()
        } else {
            // Inside each branch the condition is decided.
            let e1 = self.assuming(cond, e1);
            let e2 = self.assuming(&mk_not(cond), e2);
            SpannedTyped::new(&like.span, &like.typ, ExpX::If(cond.clone(), e1, e2))
        }
    }

    /// `e` where `fact` holds: conditionals in `e` on `fact` or its negation are reduced.
    fn assuming(&self, fact: &Exp, e: &Exp) -> Exp {
        let (Some(holds), Some(fails)) = (self.key(fact), self.key(&mk_not(fact))) else {
            return e.clone();
        };
        crate::sst_visitor::map_exp_visitor(e, &mut |e| match &e.x {
            ExpX::If(cond, e1, e2) => match self.key(cond) {
                Some(k) if k == holds => e1.clone(),
                Some(k) if k == fails => e2.clone(),
                _ => e.clone(),
            },
            _ => e.clone(),
        })
    }

    /// `inner is variant`, where constructors inside `inner` decide it.
    fn is_variant(&self, st: &State, like: &Exp, inner: &Exp, variant: &Ident) -> Option<Exp> {
        match &strip(inner).x {
            ExpX::Ctor(_, v, _) => Some(mk_bool(&like.span, v == variant)),
            ExpX::If(cond, e1, e2) => {
                let b1 = self.is_variant(st, like, e1, variant)?;
                let b2 = self.is_variant(st, like, e2, variant)?;
                Some(self.mk_if(st, like, cond, &b1, &b2))
            }
            _ => None,
        }
    }

    /// `inner.field`, where constructors inside `inner` give the field's value.
    fn project(
        &self,
        st: &State,
        like: &Exp,
        inner: &Exp,
        field: &crate::ast::FieldOpr,
    ) -> Option<Exp> {
        match &strip(inner).x {
            ExpX::Ctor(_, v, binders) if *v == field.variant => {
                binders.iter().find(|b| b.name == field.field).map(|b| b.a.clone())
            }
            ExpX::If(cond, e1, e2) => {
                let on = |e: &Exp| {
                    self.project(st, like, e, field).unwrap_or_else(|| {
                        like.new_x(ExpX::UnaryOpr(UnaryOpr::Field(field.clone()), e.clone()))
                    })
                };
                Some(self.mk_if(st, like, cond, &on(e1), &on(e2)))
            }
            _ => None,
        }
    }

    /// Whether the body of the spec function `fun` is visible in the module being analysed.
    fn body_is_visible(&self, fun: &Fun) -> bool {
        use crate::ast::{BodyVisibility, Visibility};
        let here = Visibility { restricted_to: Some(self.ctx.module.x.path.clone()) };
        match self.ctx.func_sst_map.get(fun).map(|f| &f.x.body_visibility) {
            Some(BodyVisibility::Visibility(body)) => here.at_least_as_restrictive_as(body),
            _ => false,
        }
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

    /// A new variable that no parameter or other such variable is named like. It is also
    /// distinct from a variable of that name bound in a callee's specification.
    fn fresh_var(&mut self, span: &Span, typ: &Typ) -> (VarIdent, Exp) {
        let name = loop {
            self.fresh += 1;
            let name = format!("r{}", self.fresh);
            if self.used_names.insert(name.clone()) {
                break name;
            }
        };
        let bound = VarIdent(Arc::new(name), VarIdentDisambiguate::VirTemp(self.fresh));
        // A quantifier cannot bind a slice or a `str`, only a reference to one.
        let unsized_typ = matches!(
            &**typ,
            TypX::Primitive(crate::ast::Primitive::Slice | crate::ast::Primitive::StrSlice, _)
        );
        let typ = if unsized_typ {
            Arc::new(TypX::Decorate(crate::ast::TypDecoration::Ref, None, typ.clone()))
        } else {
            typ.clone()
        };
        let bound_exp = SpannedTyped::new(span, &typ, ExpX::Var(bound.clone()));
        (bound, bound_exp)
    }

    /// `quantify` for `bound`, then for the variables that stand for fields of its value.
    fn quantify_all(
        &mut self,
        span: &Span,
        bound: VarIdent,
        typ: Typ,
        mut pre: Exp,
        mut post: Exp,
    ) -> (Exp, Exp) {
        let mut bounds = vec![(bound, typ)];
        while let Some((bound, typ)) = bounds.pop() {
            (pre, post) = self.quantify(span, &bound, &typ, pre, post);
            bounds.extend(self.undetermined_fields.remove(&bound).unwrap_or_default());
        }
        (pre, post)
    }

    /// Where `bound` is still used, the precondition must hold for every value of it and the
    /// postcondition holds for some value.
    fn quantify(
        &self,
        span: &Span,
        bound: &VarIdent,
        typ: &Typ,
        pre: Exp,
        post: Exp,
    ) -> (Exp, Exp) {
        let uses = |e: &Exp| free_vars_exp(e).contains_key(bound);
        // If the postcondition says that a parameter's `*final(x)` is `bound`, then `bound`
        // is written as that: `exists|b| *final(x) == b && p(b)` is `p(*final(x))`.
        let parts = conjuncts(&post);
        let is_final = |e: &Exp| matches!(&strip(e).x, ExpX::Unary(UnaryOp::MutRefFuture(_), _));
        let named = parts.iter().enumerate().find_map(|(i, part)| match &strip(part).x {
            ExpX::Binary(BinaryOp::Eq, e1, e2) => {
                let is_bound = |e: &Exp| matches!(&strip(e).x, ExpX::Var(x) if x == bound);
                if is_final(e1) && is_bound(e2) {
                    Some((i, e1.clone()))
                } else if is_final(e2) && is_bound(e1) {
                    Some((i, e2.clone()))
                } else {
                    None
                }
            }
            _ => None,
        });
        // Otherwise, if it gives the value of `bound`, that value is written for it. The last
        // such equation is the one from the latest step: for the final value of a reference
        // that a callee returned, what this function did with it, not what the callee said.
        let named = named.or_else(|| {
            parts
                .iter()
                .enumerate()
                .rev()
                .find_map(|(i, part)| Some((i, as_definition_of(part, bound)?)))
        });
        // Otherwise, if it says that `*final(x)` or the result is a struct with `bound` as a
        // field, `bound` is written as that field of it.
        let is_ret = |e: &Exp| match (&strip(e).x, &self.ret) {
            (ExpX::Var(x), Some((ret, _))) => x == ret,
            _ => false,
        };
        let named = named.or_else(|| {
            parts.iter().find_map(|part| match &strip(part).x {
                ExpX::Binary(BinaryOp::Eq, e1, e2) if is_final(e1) || is_ret(e1) => {
                    field_holding(e1, e2, bound).map(|field| (usize::MAX, field))
                }
                _ => None,
            })
        });
        let post = match named {
            Some((i, target)) => {
                let substs: HashMap<VarIdent, Exp> = HashMap::from([(bound.clone(), target)]);
                let mut rest = mk_bool(span, true);
                for (j, part) in parts.iter().enumerate() {
                    if j != i {
                        rest = mk_and(&rest, &subst_exp(&HashMap::new(), &substs, part));
                    }
                }
                rest
            }
            None => post,
        };
        // A precondition that does not depend on `bound` is required whatever is known of it:
        // `forall|b| known(b) ==> needed` becomes `needed`. This is not always the weakest
        // precondition. It is stronger in the corner case where no `b` satisfies `known(b)`,
        // in which the quantified form holds trivially; it is never weaker.
        let pre = match &strip(&pre).x {
            ExpX::Binary(BinaryOp::Implies, _, needed) if !uses(needed) => needed.clone(),
            _ => pre,
        };
        let pre = if uses(&pre) {
            mk_quant(span, air::ast::Quant::Forall, bound, typ, &pre)
        } else {
            pre
        };
        let post = if uses(&post) {
            mk_quant(span, air::ast::Quant::Exists, bound, typ, &post)
        } else {
            post
        };
        (pre, post)
    }

    /// The reference that the variable `x` holds: `x` itself, or the one it was assigned.
    fn reference(st: &State, x: &VarIdent) -> VarIdent {
        let mut x = x.clone();
        while let Some(ExpX::Var(y)) = st.store.get(&x).map(|e| &strip(e).x) {
            x = y.clone();
        }
        x
    }

    /// What the assumption `e` says about a mutable reference, if that is what it is about.
    fn reference_step(&self, st: &State, e: &Exp) -> Option<ReferenceStep> {
        let var = |e: &Exp| match &strip(e).x {
            ExpX::Var(x) => Some(Self::reference(st, x)),
            _ => None,
        };
        match &strip(e).x {
            ExpX::UnaryOpr(UnaryOpr::HasType(typ), inner) => {
                let TypX::MutRef(target) = &**typ else {
                    return None;
                };
                let x = var(inner)?;
                (!st.future.contains_key(&x)).then(|| ReferenceStep::Borrow(x, target.clone()))
            }
            ExpX::Binary(BinaryOp::Eq, e1, e2) => {
                let ExpX::Unary(UnaryOp::MutRefCurrent, inner) = &strip(e1).x else {
                    return None;
                };
                let x = var(inner)?;
                (st.future.contains_key(&x) && !st.current.contains_key(&x))
                    .then(|| ReferenceStep::Points(x, e2.clone()))
            }
            ExpX::UnaryOpr(UnaryOpr::HasResolved(typ), inner) => matches!(&**typ, TypX::MutRef(_))
                .then(|| var(inner))
                .flatten()
                .map(ReferenceStep::Resolve),
            _ => None,
        }
    }

    /// If `e` is `x == Struct { .. }` where the struct's fields read `x` itself only as
    /// `x.field`: the struct, with a new variable for each such `x.field`.
    fn with_undetermined_fields(
        &mut self,
        st: &mut State,
        span: &Span,
        e: &Exp,
        x: &VarIdent,
    ) -> Option<Exp> {
        let ExpX::Binary(BinaryOp::Eq, e1, e2) = &strip(e).x else {
            return None;
        };
        let is_x = |e: &Exp| matches!(&strip(e).x, ExpX::Var(y) if y == x);
        let value = if is_x(e1) {
            e2
        } else if is_x(e2) {
            e1
        } else {
            return None;
        };
        if !matches!(&strip(value).x, ExpX::Ctor(Dt::Path(_), _, _)) {
            return None;
        }
        // field name -> the variable that stands for that field of `x`
        let mut fields: Vec<(Ident, Exp)> = Vec::new();
        let mut created: Vec<(VarIdent, Typ)> = Vec::new();
        let value = crate::sst_visitor::map_exp_visitor(value, &mut |e| match &e.x {
            ExpX::UnaryOpr(UnaryOpr::Field(opr), inner) if is_x(inner) => {
                if let Some((_, var)) = fields.iter().find(|(f, _)| *f == opr.field) {
                    return var.clone();
                }
                let (bound, bound_exp) = self.fresh_var(span, &e.typ);
                created.push((bound, bound_exp.typ.clone()));
                fields.push((opr.field.clone(), bound_exp.clone()));
                bound_exp
            }
            _ => e.clone(),
        });
        if created.is_empty() || free_vars_exp(&value).contains_key(x) {
            return None;
        }
        for (bound, _) in created.iter() {
            st.pending.insert(bound.clone());
        }
        self.undetermined_fields.entry(x.clone()).or_default().extend(created);
        Some(value)
    }

    /// The final value that `x` stood for is `value`.
    fn define(st: &mut State, x: &VarIdent, value: &Exp) {
        let substs: HashMap<VarIdent, Exp> = HashMap::from([(x.clone(), value.clone())]);
        for map in [&mut st.store, &mut st.current, &mut st.future] {
            for e in map.values_mut() {
                *e = subst_exp(&HashMap::new(), &substs, e);
            }
        }
        st.pending.remove(x);
    }

    /// Assign `value` to `place`.
    fn write(&self, st: &mut State, place: &Exp, value: Exp) -> Result<(), String> {
        let unsupported = || Err("assignment through a field, index, or reference".to_string());
        match &place.x {
            ExpX::Loc(inner) => self.write(st, inner, value),
            ExpX::VarLoc(x) => {
                st.store.insert(x.clone(), value);
                Ok(())
            }
            // `*x = value`
            ExpX::Unary(UnaryOp::MutRefCurrent, inner) => match &inner.x {
                ExpX::VarLoc(x) => {
                    st.current.insert(Self::reference(st, x), value);
                    Ok(())
                }
                // A reference that is a field of something.
                _ => Err("mutable reference stored in a value".to_string()),
            },
            // `place.field = value`: the struct, or the enum variant that the place is known to
            // be here, with that field replaced.
            ExpX::UnaryOpr(UnaryOpr::Field(opr), inner) => {
                let variant = self
                    .ctx
                    .datatype_map
                    .get(&opr.datatype)
                    .and_then(|d| d.x.variants.iter().find(|v| v.name == opr.variant));
                let Some(variant) = variant else {
                    return unsupported();
                };
                let old = self.eval(st, &place_value(inner))?;
                let binders = variant
                    .fields
                    .iter()
                    .map(|f| {
                        let a = if f.name == opr.field {
                            value.clone()
                        } else {
                            let field =
                                crate::ast::FieldOpr { field: f.name.clone(), ..opr.clone() };
                            let read = ExpX::UnaryOpr(UnaryOpr::Field(field), old.clone());
                            self.simplify(st, &SpannedTyped::new(&place.span, &f.a.0, read))
                        };
                        Arc::new(air::ast::BinderX { name: f.name.clone(), a })
                    })
                    .collect();
                let x = ExpX::Ctor(opr.datatype.clone(), opr.variant.clone(), Arc::new(binders));
                self.write(st, inner, SpannedTyped::new(&place.span, &old.typ, x))
            }
            ExpX::Binary(BinaryOp::Index(..), _, _) => {
                Err("assignment to an element of an array or slice".to_string())
            }
            _ => unsupported(),
        }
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
                    match self.reference_step(&st, e) {
                        // `&mut place`: a reference whose final value is not known yet.
                        Some(ReferenceStep::Borrow(reference, target)) => {
                            let (bound, bound_exp) = self.fresh_var(&stm.span, &target);
                            let typ = bound_exp.typ.clone();
                            st.future.insert(reference, bound_exp);
                            st.pending.insert(bound.clone());
                            let (pre, post) = self.run(work, st)?;
                            return Ok(self.quantify_all(&stm.span, bound, typ, pre, post));
                        }
                        // The new reference points to the borrowed place's value.
                        Some(ReferenceStep::Points(reference, value)) => {
                            let value = self.eval(&st, &value)?;
                            st.current.insert(reference, value);
                            continue;
                        }
                        // A reference goes out of scope: its final value is its current one.
                        Some(ReferenceStep::Resolve(reference)) => {
                            let now = st.current.get(&reference).cloned();
                            let end = st.future.get(&reference).cloned();
                            let (Some(now), Some(end)) = (now, end) else {
                                continue;
                            };
                            match &end.x {
                                ExpX::Var(x) if st.pending.contains(x) => {
                                    Self::define(&mut st, x, &now);
                                    // Kept for what was computed with the variable so far.
                                    let fact = mk_binary(&stm.span, BinaryOp::Eq, &end, &now);
                                    let (pre, post) = self.run(work, st)?;
                                    return Ok((pre, mk_and(&fact, &post)));
                                }
                                ExpX::Var(_) => continue,
                                // A parameter: this is what the function leaves in it.
                                _ => {
                                    let fact = mk_binary(&stm.span, BinaryOp::Eq, &end, &now);
                                    let (pre, post) = self.run(work, st)?;
                                    return Ok((pre, mk_and(&fact, &post)));
                                }
                            }
                        }
                        None => {}
                    }
                    let e = self.eval(&st, e)?;
                    return self.assumption(work, st, &e);
                }
                StmX::Assign { lhs, rhs } => {
                    let value = self.eval(&st, rhs)?;
                    self.write(&mut st, &lhs.dest, value)?;
                }
                StmX::Return { ret_exp, .. } => {
                    let t = mk_bool(&stm.span, true);
                    let post = match (&self.ret, ret_exp) {
                        // The result is a reference: its current value is known here, and
                        // whatever depends on its final value is stated with `*final(ret)`.
                        (Some((x, typ)), Some(e)) if matches!(&**typ, TypX::MutRef(_)) => {
                            let TypX::MutRef(target) = &**typ else { unreachable!() };
                            let returned = match &strip(&self.eval(&st, e)?).x {
                                ExpX::Var(r) => Self::reference(&st, r),
                                _ => return Err("mutable reference stored in a value".to_string()),
                            };
                            let (Some(now), Some(end)) =
                                (st.current.get(&returned), st.future.get(&returned))
                            else {
                                return Err("mutable reference stored in a value".to_string());
                            };
                            let var = SpannedTyped::new(&stm.span, typ, ExpX::Var(x.clone()));
                            let of = |op: UnaryOp| {
                                SpannedTyped::new(&stm.span, target, ExpX::Unary(op, var.clone()))
                            };
                            let name = crate::ast::MutRefFutureSourceName::Final;
                            mk_and(
                                &mk_binary(
                                    &stm.span,
                                    BinaryOp::Eq,
                                    &of(UnaryOp::MutRefCurrent),
                                    now,
                                ),
                                &mk_binary(
                                    &stm.span,
                                    BinaryOp::Eq,
                                    end,
                                    &of(UnaryOp::MutRefFuture(name)),
                                ),
                            )
                        }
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

    /// If `e` gives the value of the result or of a parameter's `*final(x)`: that target, and
    /// the value.
    fn definition(&self, e: &Exp) -> Option<(Exp, Exp)> {
        let ExpX::Binary(BinaryOp::Eq, e1, e2) = &strip(e).x else {
            return None;
        };
        let is_ret = |e: &Exp| match &strip(e).x {
            ExpX::Var(x) => self.ret.as_ref().is_some_and(|(ret, _)| ret == x),
            _ => false,
        };
        // The result, `*final(x)` of a parameter, or `*ret` of a result that is a reference.
        let is_target = |e: &Exp| match &strip(e).x {
            ExpX::Var(_) => is_ret(e),
            ExpX::Unary(UnaryOp::MutRefFuture(_), inner) => {
                matches!(&strip(inner).x, ExpX::VarAt(..))
            }
            ExpX::Unary(UnaryOp::MutRefCurrent, inner) => is_ret(inner),
            _ => false,
        };
        let (target, value) = if is_target(e1) {
            (e1, e2)
        } else if is_target(e2) {
            (e2, e1)
        } else {
            return None;
        };
        // The result may not appear in its own value.
        match (&strip(target).x, &self.ret) {
            (ExpX::Var(x), _) if free_vars_exp(value).contains_key(x) => None,
            _ => Some((target.clone(), value.clone())),
        }
    }

    /// The postcondition of `if cond { post1 } else { post2 }`. Where both give the value of
    /// the result, or of the same `*final(x)`, the two values are merged into one conditional
    /// value; whatever else they say is merged as a whole.
    fn merge_posts(&self, cond: &Exp, post1: &Exp, post2: &Exp) -> Exp {
        if let (Some(k1), Some(k2)) = (self.key(post1), self.key(post2)) {
            if k1 == k2 {
                return post1.clone();
            }
        }
        let mut rest1 = mk_bool(&post1.span, true);
        let mut rest2 = mk_bool(&post2.span, true);
        let mut values2: Vec<(Option<String>, Exp, Exp)> = Vec::new();
        for conjunct in conjuncts(post2) {
            match self.definition(&conjunct) {
                Some((target, value)) => values2.push((self.key(&target), value, conjunct)),
                None => rest2 = mk_and(&rest2, &conjunct),
            }
        }
        let mut merged = mk_bool(&post1.span, true);
        for conjunct in conjuncts(post1) {
            let found = self.definition(&conjunct).and_then(|(target, value1)| {
                let key = self.key(&target)?;
                let i = values2.iter().position(|(k, _, _)| k.as_ref() == Some(&key))?;
                Some((target, value1, values2.remove(i).1))
            });
            match found {
                Some((target, value1, value2)) => {
                    let same = match (self.key(&value1), self.key(&value2)) {
                        (Some(k1), Some(k2)) => k1 == k2,
                        _ => false,
                    };
                    let value = if same {
                        value1
                    } else if is_bool_const(&value1, true) && is_bool_const(&value2, false) {
                        cond.clone()
                    } else if is_bool_const(&value1, false) && is_bool_const(&value2, true) {
                        mk_not(cond)
                    } else {
                        let x = ExpX::If(cond.clone(), value1.clone(), value2);
                        SpannedTyped::new(&cond.span, &value1.typ, x)
                    };
                    let equation = mk_binary(&post1.span, BinaryOp::Eq, &target, &value);
                    merged = mk_and(&merged, &equation);
                }
                None => rest1 = mk_and(&rest1, &conjunct),
            }
        }
        for (_, _, conjunct) in values2 {
            rest2 = mk_and(&rest2, &conjunct);
        }
        let same_rest = match (self.key(&rest1), self.key(&rest2)) {
            (Some(k1), Some(k2)) => k1 == k2,
            _ => false,
        };
        let rest = if same_rest {
            rest1
        } else {
            SpannedTyped::new(&cond.span, &bool_typ(), ExpX::If(cond.clone(), rest1, rest2))
        };
        mk_and(&merged, &rest)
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

        // A result that is a mutable reference is a new reference, with variables for its
        // current value, which the callee's postcondition may give, and for its final value,
        // which depends on what is done with it here.
        let ret_par = if callee.x.ens_has_return { decl.ens_pars.last().cloned() } else { None };
        let mut reference_result: Vec<(VarIdent, Typ)> = Vec::new();
        let mut result_future: Option<VarIdent> = None;
        if let (Some(dest), Some(ret_par)) = (dest, &ret_par) {
            if let TypX::MutRef(target) = &*dest.dest.typ {
                let reference = Self::dest_var(dest)?;
                let (now, now_exp) = self.fresh_var(span, target);
                let (end, end_exp) = self.fresh_var(span, target);
                reference_result =
                    vec![(now.clone(), now_exp.typ.clone()), (end.clone(), end_exp.typ.clone())];
                st.current.insert(reference.clone(), now_exp);
                st.future.insert(reference.clone(), end_exp);
                st.pending.insert(now.clone());
                st.pending.insert(end.clone());
                let var = SpannedTyped::new(span, &dest.dest.typ, ExpX::Var(reference));
                substs.insert(ret_par.x.name.clone(), var);
                result_future = Some(end);
            }
        }
        let mut enss: Vec<Exp> = Vec::new();
        // The final values that this call determines, kept as equations in the postcondition
        // for what was computed with their variables so far.
        let mut determined = mk_bool(span, true);
        for ens in decl.enss.0.iter().chain(decl.enss.1.iter()).flat_map(|e| conjuncts(e)) {
            // A postcondition `*final(x) == e` gives the final value of a reference passed
            // for `x`, and with it the new value of what was borrowed.
            if !st.pending.is_empty() {
                let instance = instantiate(self, &st, &substs, &ens)?;
                // Not the final value of the result: that is for this function to determine.
                let pending =
                    st.pending.iter().filter(|x| Some(*x) != result_future.as_ref()).find_map(
                        |x| as_definition_of(&instance, x).map(|value| (x.clone(), value)),
                    );
                // `*final(x) == Struct { f: final(x).f, g: e }` gives the final value too,
                // with the field `f` left undetermined.
                let pending = match pending {
                    Some(pending) => Some(pending),
                    None => {
                        let mut names: Vec<VarIdent> = st
                            .pending
                            .iter()
                            .filter(|x| Some(*x) != result_future.as_ref())
                            .cloned()
                            .collect();
                        names.sort();
                        names.into_iter().find_map(|x| {
                            let value =
                                self.with_undetermined_fields(&mut st, span, &instance, &x)?;
                            Some((x, value))
                        })
                    }
                };
                if let Some((x, value)) = pending {
                    let var = SpannedTyped::new(span, &value.typ, ExpX::Var(x.clone()));
                    determined = mk_and(&determined, &mk_binary(span, BinaryOp::Eq, &var, &value));
                    Self::define(&mut st, &x, &value);
                    let x_substs: HashMap<VarIdent, Exp> = HashMap::from([(x, value)]);
                    for arg in substs.values_mut() {
                        *arg = subst_exp(&HashMap::new(), &x_substs, arg);
                    }
                    continue;
                }
            }
            enss.push(ens);
        }
        let is_reference_result = !reference_result.is_empty();
        let dest_var = match dest {
            Some(dest) if !is_reference_result => {
                Some((Self::dest_var(dest)?, dest.dest.typ.clone()))
            }
            _ => None,
        };
        let ret_par = if is_reference_result { None } else { ret_par };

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
                    let (bound, bound_exp) = self.fresh_var(span, &x_typ);
                    let x_typ = bound_exp.typ.clone();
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
        let (mut pre, mut post) = (mk_and(&pre_here, &pre), mk_and(&determined, &post));
        for (bound, typ) in reference_result {
            (pre, post) = self.quantify_all(span, bound, typ, pre, post);
        }
        Ok((pre, post))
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
const P_BIT_OR: u32 = 6;
const P_BIT_XOR: u32 = 7;
const P_BIT_AND: u32 = 8;
const P_SHIFT: u32 = 9;
const P_ADD: u32 = 10;
const P_MUL: u32 = 11;
const P_AS: u32 = 12;
const P_UNARY: u32 = 13;
const P_ATOM: u32 = 14;

struct Printer<'a> {
    ctx: &'a Ctx,
    ret: Option<VarIdent>,
    ret_name: String,
    /// Bound variables that are printed under another name while their binder is printed,
    /// because a different variable of the same name is free in the binder's body.
    renamed: std::cell::RefCell<HashMap<VarIdent, String>>,
    helpers: &'a Helpers,
    /// Where the analysed function is visible. Its specification is read everywhere there.
    visibility: crate::ast::Visibility,
    /// The helpers that the printed clauses call and that do not exist yet.
    needed: std::cell::RefCell<Vec<HelperInfo>>,
    /// Whether a `requires` clause is being printed. There the value a `&mut` parameter has
    /// at entry is `*x`; in an `ensures` clause it is `*old(x)`.
    in_requires: std::cell::Cell<bool>,
}

fn int_range_name(range: &IntRange) -> String {
    crate::ast_util::int_range_to_type_string(range)
}

impl<'a> Printer<'a> {
    fn var(&self, x: &VarIdent) -> Result<String, String> {
        if Some(x) == self.ret.as_ref() {
            return Ok(self.ret_name.clone());
        }
        if let Some(name) = self.renamed.borrow().get(x) {
            return Ok(name.clone());
        }
        if is_source_ident(&x.0) {
            Ok((*x.0).clone())
        } else {
            Err(format!("cannot print internal variable {}", x.0))
        }
    }

    fn typ(&self, typ: &Typ) -> Result<String, String> {
        use crate::ast::{Primitive, TypDecoration};
        let unsupported = || Err(format!("cannot print this type: {}", describe_typ(typ)));
        let args = |typs: &crate::ast::Typs| self.typ_args(typs);
        match &**typ {
            TypX::Bool => Ok("bool".to_string()),
            TypX::Int(range) => Ok(int_range_name(range)),
            TypX::ConstInt(i) => Ok(format!("{}", i)),
            // A type or const parameter of the function, or `Self`.
            TypX::TypParam(x) => Ok((**x).clone()),
            // An associated type: `<T as Trait<..>>::Name`.
            TypX::Projection { trait_typ_args, trait_path, name } => {
                let (Some(trait_name), Some(self_typ)) =
                    (source_path(self.ctx, trait_path), trait_typ_args.first())
                else {
                    return unsupported();
                };
                let trait_args: Result<Vec<String>, String> =
                    trait_typ_args.iter().skip(1).map(|t| self.typ(t)).collect();
                let trait_args = trait_args?;
                let trait_args = if trait_args.is_empty() {
                    String::new()
                } else {
                    format!("<{}>", trait_args.join(", "))
                };
                Ok(format!("<{} as {}{}>::{}", self.typ(self_typ)?, trait_name, trait_args, name))
            }
            TypX::Decorate(decoration, _, inner) => {
                let inner = self.typ(inner)?;
                match decoration {
                    TypDecoration::Ref => Ok(format!("&{}", inner)),
                    TypDecoration::Box => Ok(format!("Box<{}>", inner)),
                    TypDecoration::Rc => Ok(format!("alloc::rc::Rc<{}>", inner)),
                    TypDecoration::Arc => Ok(format!("alloc::sync::Arc<{}>", inner)),
                    _ => unsupported(),
                }
            }
            TypX::Datatype(Dt::Tuple(_), typs, _) => {
                let typs = args(typs)?;
                let comma = if typs.len() == 1 { "," } else { "" };
                Ok(format!("({}{})", typs.join(", "), comma))
            }
            TypX::Datatype(Dt::Path(path), typs, _) => {
                let Some(name) = self.datatype_path(path) else {
                    return unsupported();
                };
                let typs = args(typs)?;
                Ok(if typs.is_empty() { name } else { format!("{}<{}>", name, typs.join(", ")) })
            }
            TypX::Primitive(Primitive::Array, typs) if typs.len() == 2 => {
                Ok(format!("[{}; {}]", self.typ(&typs[0])?, self.typ(&typs[1])?))
            }
            TypX::Primitive(Primitive::Slice, typs) if typs.len() == 1 => {
                Ok(format!("[{}]", self.typ(&typs[0])?))
            }
            TypX::Primitive(Primitive::StrSlice, _) => Ok("str".to_string()),
            TypX::MutRef(inner) => Ok(format!("&mut {}", self.typ(inner)?)),
            _ => unsupported(),
        }
    }

    /// The type arguments of a datatype, without the default allocator.
    fn typ_args(&self, typs: &crate::ast::Typs) -> Result<Vec<String>, String> {
        use crate::ast::Primitive;
        let is_global = |t: &Typ| match &**t {
            TypX::Primitive(Primitive::Global, _) => true,
            TypX::Datatype(Dt::Path(path), _, _) => {
                source_path(self.ctx, path).as_deref() == Some("alloc::alloc::Global")
            }
            _ => false,
        };
        typs.iter().filter(|t| !is_global(t)).map(|t| self.typ(t)).collect()
    }

    /// Print `e` where a value of type `expected` is needed: borrowed where `expected` takes
    /// more references than `e` has, and cast where it is another integer type. A type
    /// parameter in `expected` stands for its argument in `typ_args`.
    fn print_at(
        &self,
        e: &Exp,
        expected: &Typ,
        typ_args: &HashMap<Ident, Typ>,
        prec: u32,
    ) -> Result<String, String> {
        let borrows =
            ref_depth(expected, typ_args).saturating_sub(ref_depth(&e.typ, &HashMap::new()));
        let range = int_range_of_typ(&resolve_typ(expected, typ_args));
        if borrows == 0 {
            return self.print_as(e, range, prec);
        }
        let s = format!("{}{}", "&".repeat(borrows), self.print_as(e, range, P_UNARY)?);
        Ok(if P_UNARY >= prec { s } else { format!("({})", s) })
    }

    /// Whether the specification of the analysed function may not read the fields of `dt` or
    /// construct it: Verus requires them to be visible wherever the function is.
    fn is_private(&self, dt: &Dt) -> Result<bool, String> {
        use crate::ast::DatatypeTransparency;
        let Some(datatype) = self.ctx.datatype_map.get(dt) else {
            return Ok(false);
        };
        match &datatype.x.transparency {
            DatatypeTransparency::Never => {
                Err("cannot refer to the contents of an external_body type".to_string())
            }
            DatatypeTransparency::WhenVisible(fields) => {
                Ok(!self.visibility.at_least_as_restrictive_as(&datatype.x.visibility)
                    || !self.visibility.at_least_as_restrictive_as(fields))
            }
        }
    }

    /// The name of the spec function through which the specification reads `field` of
    /// `variant` of the datatype `path`, or constructs that variant if `field` is `None`. One
    /// that exists and is visible wherever the analysed function is, is used; otherwise a new
    /// one is asked for.
    fn helper(
        &self,
        path: &crate::ast::Path,
        variant: &Ident,
        field: Option<&Ident>,
    ) -> Result<String, String> {
        let dt = Dt::Path(path.clone());
        let existing = match field {
            Some(field) => self.helpers.field.get(&(dt.clone(), variant.clone(), field.clone())),
            None => self.helpers.ctor.get(&(dt.clone(), variant.clone())),
        };
        if let Some(fun) = existing {
            let visible = self
                .ctx
                .func_map
                .get(fun)
                .is_some_and(|f| self.visibility.at_least_as_restrictive_as(&f.x.visibility));
            if let (true, Some(name)) = (visible, fun.path.segments.last().and_then(|s| s.name())) {
                return Ok((**name).clone());
            }
        }
        let typ = crate::ast_util::path_as_friendly_rust_name(path);
        let (Some(typ_path), Some(datatype)) =
            (source_path(self.ctx, path), self.ctx.datatype_map.get(&dt))
        else {
            return Err(format!("cannot name the type {}", typ));
        };
        // A struct's functions are named after the field; an enum's after the variant too.
        let is_enum = datatype.x.variants.len() != 1;
        let base = match (is_enum, field) {
            (false, Some(field)) => format!("spec_{}", field),
            (false, None) => "spec_new".to_string(),
            (true, Some(field)) => format!("spec_{}_{}", variant.to_lowercase(), field),
            (true, None) => format!("spec_{}", variant.to_lowercase()),
        };
        let name = std::iter::once(base.clone())
            .chain((1u64..).map(|n| format!("{}_{}", base, n)))
            .find(|name| !self.helpers.names.contains(&format!("{}::{}", typ, name)))
            .expect("a fresh name");
        let helper = HelperInfo {
            typ: typ_path,
            span: datatype.span.clone(),
            variant: is_enum.then(|| (**variant).clone()),
            field: field.map(|f| (**f).clone()),
            name: name.clone(),
        };
        let mut needed = self.needed.borrow_mut();
        if !needed.iter().any(|h| h.typ == helper.typ && h.name == helper.name) {
            needed.push(helper);
        }
        Ok(name)
    }

    /// A datatype's path as written in source. The standard types that every module has in
    /// scope are written without a path.
    fn datatype_path(&self, path: &crate::ast::Path) -> Option<String> {
        let full = source_path(self.ctx, path)?;
        Some(match full.as_str() {
            "core::option::Option" => "Option".to_string(),
            "core::result::Result" => "Result".to_string(),
            "alloc::vec::Vec" => "Vec".to_string(),
            "alloc::string::String" => "String".to_string(),
            _ => full,
        })
    }

    /// `Type { field: value }`, `Type(value)`, `Enum::Variant(value)` and so on.
    fn ctor(
        &self,
        path: &crate::ast::Path,
        variant: &Ident,
        binders: &crate::ast::Binders<Exp>,
        typ: &Typ,
    ) -> Result<(String, u32), String> {
        use crate::ast::CtorPrintStyle;
        let unsupported = || {
            Err(format!(
                "cannot print this expression: constructor of {}",
                crate::ast_util::path_as_friendly_rust_name(path)
            ))
        };
        let Some(datatype) = self.ctx.datatype_map.get(&Dt::Path(path.clone())) else {
            return unsupported();
        };
        let Some(decl) = datatype.x.variants.iter().find(|v| v.name == *variant) else {
            return unsupported();
        };
        let Some(type_name) = self.datatype_path(path) else {
            return unsupported();
        };
        let is_struct = datatype.x.variants.len() == 1
            && path.segments.last().and_then(|s| s.name()) == Some(variant);
        // The type arguments are always written: the fields do not always determine them,
        // and Verus does not take them from where the value is used.
        let typs = match &*undecorate_typ(typ) {
            TypX::Datatype(_, typs, _) => typs.clone(),
            _ => Arc::new(vec![]),
        };
        let turbofish = match self.typ_args(&typs)? {
            args if args.is_empty() => String::new(),
            args => format!("::<{}>", args.join(", ")),
        };
        let name = match (is_struct, type_name.as_str()) {
            (true, _) => format!("{}{}", &type_name, turbofish),
            // `Some`, `None`, `Ok` and `Err` are in scope everywhere.
            (false, "Option" | "Result") => format!("{}{}", variant, turbofish),
            (false, _) => format!("{}{}::{}", type_name, turbofish, variant),
        };
        let typ_args: HashMap<Ident, Typ> = datatype
            .x
            .typ_params
            .iter()
            .map(|(x, _)| x.clone())
            .zip(typs.iter().cloned())
            .collect();
        // Fields in declaration order, each printed at the field's type.
        let mut fields: Vec<(String, String)> = Vec::new();
        for field in decl.fields.iter() {
            let Some(binder) = binders.iter().find(|b| b.name == field.name) else {
                return unsupported();
            };
            let value = self.print_at(&binder.a, &field.a.0, &typ_args, 0)?;
            fields.push(((*field.name).clone(), value));
        }
        if self.is_private(&Dt::Path(path.clone()))? {
            // `Type::<..>::spec_new(value, ..)`, with the values in the order of its parameters.
            let helper = self.helper(path, variant, None)?;
            let name = format!("{}{}", type_name, turbofish);
            let key = (Dt::Path(path.clone()), variant.clone());
            let order: Vec<String> = match self.helpers.ctor.get(&key) {
                Some(fun) => match self.helpers.shapes.get(fun) {
                    Some(HelperShape::Ctor(_, _, order)) => {
                        order.iter().map(|f| (**f).clone()).collect()
                    }
                    _ => fields.iter().map(|(f, _)| f.clone()).collect(),
                },
                None => fields.iter().map(|(f, _)| f.clone()).collect(),
            };
            let values: Option<Vec<String>> = order
                .iter()
                .map(|f| fields.iter().find(|(name, _)| name == f).map(|(_, v)| v.clone()))
                .collect();
            let Some(values) = values else {
                return unsupported();
            };
            return Ok((format!("{}::{}({})", name, helper, values.join(", ")), P_ATOM));
        }
        Ok(match decl.ctor_style {
            CtorPrintStyle::Const => (name, P_ATOM),
            CtorPrintStyle::Parens | CtorPrintStyle::Tuple => {
                let values: Vec<String> = fields.into_iter().map(|(_, v)| v).collect();
                (format!("{}({})", name, values.join(", ")), P_ATOM)
            }
            CtorPrintStyle::Braces => {
                let fields: Vec<String> =
                    fields.into_iter().map(|(f, v)| format!("{}: {}", f, v)).collect();
                // In parentheses: a struct literal cannot be followed by the `{` of a function
                // body or of an `if`.
                (format!("({} {{ {} }})", name, fields.join(", ")), P_ATOM)
            }
        })
    }

    /// `u8::MAX`, `isize::MIN`, `usize::BITS` and so on, with the type the constant has.
    fn integer_type_bound(
        kind: &crate::ast::IntegerTypeBoundKind,
        bits: &Exp,
    ) -> Option<(String, IntRange)> {
        use crate::ast::IntegerTypeBoundKind::*;
        let width: Option<u32> = match &strip(bits).x {
            ExpX::Const(Constant::Int(i)) => Some(u32::try_from(i).ok()?),
            ExpX::UnaryOpr(UnaryOpr::IntegerTypeBound(ArchWordBits), _) => None,
            _ => return None,
        };
        Some(match (kind, width) {
            (UnsignedMax, Some(n)) => (format!("u{}::MAX", n), IntRange::U(n)),
            (UnsignedMax, None) => ("usize::MAX".to_string(), IntRange::USize),
            (SignedMax, Some(n)) => (format!("i{}::MAX", n), IntRange::I(n)),
            (SignedMax, None) => ("isize::MAX".to_string(), IntRange::ISize),
            (SignedMin, Some(n)) => (format!("i{}::MIN", n), IntRange::I(n)),
            (SignedMin, None) => ("isize::MIN".to_string(), IntRange::ISize),
            (ArchWordBits, _) => ("usize::BITS".to_string(), IntRange::U(32)),
        })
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

    fn call(
        &self,
        fun: &Fun,
        typs: &crate::ast::Typs,
        args: &[Exp],
    ) -> Result<(String, u32), String> {
        use crate::ast::FunctionKind;
        let cannot_print =
            |fun: &Fun| format!("cannot print a call to {}", fun_source_path(self.ctx, fun));
        let Some(name) = fun.path.segments.last().and_then(|s| s.name()) else {
            return Err(cannot_print(fun));
        };
        // In a specification, an exec function with a `returns` clause is written as itself;
        // Verus resolves that to the function standing for the clause.
        let exec_fun = name.strip_prefix(crate::def::AUTOSPEC_FUNC_PREFIX).map(|exec_name| {
            let segment = fun.path.last_segment().map_name(|_| exec_name.to_string());
            Arc::new(crate::ast::FunX { path: fun.path.replace_last(segment) })
        });
        let called = fun;
        let fun = exec_fun.as_ref().unwrap_or(fun);
        let path = crate::ast_util::fun_as_friendly_rust_name(fun);
        let Some(name) = fun.path.segments.last().and_then(|s| s.name()) else {
            return Err(cannot_print(fun));
        };
        // The clause's function has the exec function's parameters, if that one is not known.
        let function = self.ctx.func_map.get(fun).or_else(|| self.ctx.func_map.get(called));
        let params = function.map(|f| f.x.params.clone());
        // A function in an `impl` of another crate cannot be named by path; such a function
        // that appears in a specification is in practice a method, like the `len` of a slice.
        // A function in an `impl` has no path of its own. One with a receiver is called as a
        // method; one without is called through the name of its type, where Verus knows it.
        let through_type = {
            let friendly = crate::ast_util::fun_as_friendly_rust_name(fun);
            let mut segments: Vec<&str> = friendly.split("::").collect();
            let own_crate = fun.path.krate == self.ctx.global.crate_name;
            if own_crate && !segments.is_empty() {
                segments[0] = "crate";
            }
            let nameable = segments.iter().all(|s| is_source_ident(s));
            (fun_source_path_opt(self.ctx, fun).is_none() && nameable).then(|| segments.join("::"))
        };
        let is_method = match &params {
            Some(params) if params.first().is_some_and(|p| p.x.name.0.as_str() == "self") => true,
            _ => {
                through_type.is_none()
                    && fun_source_path_opt(self.ctx, fun).is_none()
                    && !args.is_empty()
            }
        };
        // The trait a trait function belongs to, with its number of type parameters. The
        // call's type arguments are the implementing type, then the trait's, then the
        // function's own.
        let trait_decl = match function.map(|f| &f.x.kind) {
            Some(FunctionKind::TraitMethodDecl { trait_path, .. }) => {
                self.ctx.trait_map.get(trait_path)
            }
            _ => None,
        };
        let mut typ_args: HashMap<Ident, Typ> = HashMap::new();
        if let Some(decl) = trait_decl {
            let names = std::iter::once(crate::def::trait_self_type_param())
                .chain(decl.x.typ_params.iter().map(|(x, _)| x.clone()));
            typ_args.extend(names.zip(typs.iter().cloned()));
        }
        // A generic function's parameters stand for the call's type arguments too.
        if let (None, Some(f)) = (trait_decl, function) {
            typ_args.extend(f.x.typ_params.iter().cloned().zip(typs.iter().cloned()));
        }
        let is_trait_fun = self.trait_fun_path(fun, typs).is_some();
        // A constant is a function with no parameters to Verus, and is written by its path.
        if function.is_some_and(|f| matches!(f.x.item_kind, crate::ast::ItemKind::Const)) {
            return match fun_source_path_opt(self.ctx, fun) {
                Some(source_path) => Ok((source_path, P_ATOM)),
                None => Err(cannot_print(fun)),
            };
        }
        // A function declared with no parameters has a placeholder parameter and argument.
        let no_params = params
            .as_ref()
            .is_some_and(|p| p.iter().all(|p| crate::def::is_dummy_param_name(&p.x.name)));
        let args = if no_params { &[] } else { args };
        // A trait method is called by path, `<T as Trait>::f(receiver, ..)`, so that the trait
        // need not be in scope; `x@` is the exception.
        let method_syntax = is_method && (!is_trait_fun || path == "vstd::view::View::view");
        // Arguments are cast where their printed type differs from the parameter's, and
        // borrowed where the parameter takes more references than they have. Method-call
        // syntax does that for the receiver.
        let print_arg = |i: usize, prec: u32| -> Result<String, String> {
            let param_typ = match &params {
                Some(params) if i < params.len() => Some(&params[i].x.typ),
                _ => None,
            };
            let borrows = match param_typ {
                Some(typ) if !(method_syntax && i == 0) => ref_depth(typ, &typ_args)
                    .saturating_sub(ref_depth(&args[i].typ, &HashMap::new())),
                _ => 0,
            };
            let borrow = borrows > 0;
            let expected = param_typ.and_then(|typ| int_range_of_typ(&resolve_typ(typ, &typ_args)));
            // A literal for a parameter of generic type is given its type as a suffix.
            let declared = param_typ.and_then(|typ| int_range_of_typ(typ));
            let literal = match (&strip(&args[i]).x, declared, int_range_of_typ(&args[i].typ)) {
                (ExpX::Const(Constant::Int(i)), None, Some(range)) => {
                    Some(format!("{}{}", i, int_range_name(&range)))
                }
                _ => None,
            };
            let inner_prec = if borrow { P_UNARY } else { prec };
            let s = match literal {
                Some(literal) => literal,
                None => self.print_as(&args[i], expected, inner_prec)?,
            };
            let s = format!("{}{}", "&".repeat(borrows), s);
            Ok(if borrow && P_UNARY < prec { format!("({})", s) } else { s })
        };
        if method_syntax && args.len() >= 1 {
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
        let printed_args: Result<Vec<String>, String> =
            (0..args.len()).map(|i| print_arg(i, 0)).collect();
        let printed_args = printed_args?.join(", ");
        if let Some(function_path) = self.trait_fun_path(fun, typs) {
            return Ok((format!("{}({})", function_path, printed_args), P_ATOM));
        }
        if let Some(function_path) = through_type {
            return Ok((format!("{}({})", function_path, printed_args), P_ATOM));
        }
        let Some(source_path) = fun_source_path_opt(self.ctx, fun) else {
            return Err(cannot_print(fun));
        };
        Ok((format!("{}({})", source_path, printed_args), P_ATOM))
    }

    /// A trait function as a path: `<T as Trait<..>>::f`, which names the implementation, since
    /// the arguments alone may not determine it. `typs` are the type arguments of the use:
    /// the implementing type, then the trait's, then the function's own. `None` for a
    /// function that does not belong to a trait.
    fn trait_fun_path(&self, fun: &Fun, typs: &crate::ast::Typs) -> Option<String> {
        use crate::ast::FunctionKind;
        let function = self.ctx.func_map.get(fun)?;
        let FunctionKind::TraitMethodDecl { trait_path, .. } = &function.x.kind else {
            return None;
        };
        let trait_name = source_path(self.ctx, trait_path)?;
        let name = fun.path.segments.last().and_then(|s| s.name())?;
        let implementation = (|| {
            let params = self.ctx.trait_map.get(trait_path)?.x.typ_params.len();
            let self_typ = self.typ(typs.first()?).ok()?;
            let trait_args: Option<Vec<String>> =
                typs.iter().skip(1).take(params).map(|t| self.typ(t).ok()).collect();
            let trait_args = trait_args?;
            Some(if trait_args.is_empty() {
                format!("<{} as {}>", self_typ, trait_name)
            } else {
                format!("<{} as {}<{}>>", self_typ, trait_name, trait_args.join(", "))
            })
        })();
        // Where a type cannot be written, the trait alone is named.
        Some(format!("{}::{}", implementation.unwrap_or(trait_name), name))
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

    /// Print `e` as the left operand of `op`. A cast is parenthesized before `<` and `<<`:
    /// `x as T < y` would parse `<` as the start of generic arguments of `T`.
    fn print_left_of(&self, op: &str, e: &Exp, prec: u32) -> Result<String, String> {
        let (s, inner) = self.print_prec(e)?;
        let is_cast = inner == P_AS && (op == "<" || op == "<<");
        Ok(if inner >= prec && !is_cast { s } else { format!("({})", s) })
    }

    /// Print `e` as an operand of `is` or `->`, which do not dereference it: `(*old(x)) is V`.
    fn print_dereferenced(&self, e: &Exp) -> Result<String, String> {
        let (s, inner) = self.print_prec(e)?;
        Ok(if inner >= P_ATOM { s } else { format!("({})", s) })
    }

    /// Print `e`, parenthesized if it binds more loosely than `prec`.
    fn print(&self, e: &Exp, prec: u32) -> Result<String, String> {
        // A method call, field access or index dereferences its receiver: `old(x).f`, not
        // `(*old(x)).f`.
        if prec >= P_ATOM {
            if let ExpX::Unary(op, inner) = &strip(e).x {
                if let ExpX::VarAt(x, VarAt::Pre) = &strip(inner).x {
                    match (op, self.in_requires.get()) {
                        (UnaryOp::MutRefCurrent, true) => return self.var(x),
                        (UnaryOp::MutRefCurrent, false) => {
                            return Ok(format!("old({})", self.var(x)?));
                        }
                        (UnaryOp::MutRefFuture(_), false) => {
                            return Ok(format!("final({})", self.var(x)?));
                        }
                        _ => {}
                    }
                }
                if let ExpX::Var(x) = &strip(inner).x {
                    if Some(x) == self.ret.as_ref() && !self.in_requires.get() {
                        match op {
                            UnaryOp::MutRefCurrent => return self.var(x),
                            UnaryOp::MutRefFuture(_) => {
                                return Ok(format!("final({})", self.var(x)?));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        let (s, inner) = self.print_prec(e)?;
        Ok(if inner >= prec { s } else { format!("({})", s) })
    }

    fn print_prec(&self, e: &Exp) -> Result<(String, u32), String> {
        let e = strip(e);
        let binary = |op: &str, level: u32, left: u32, right: u32, e1: &Exp, e2: &Exp| {
            let s =
                format!("{} {} {}", self.print_left_of(op, e1, left)?, op, self.print(e2, right)?);
            Ok::<(String, u32), String>((s, level))
        };
        match &e.x {
            ExpX::Const(Constant::Bool(b)) => Ok((format!("{}", b), P_ATOM)),
            ExpX::Const(Constant::Int(i)) => {
                Ok((format!("{}", i), if *i < BigInt::from(0) { P_UNARY } else { P_ATOM }))
            }
            ExpX::Const(Constant::ByteStr(bytes)) => {
                let escaped: String = bytes.iter().map(|b| format!("\\x{:02x}", b)).collect();
                Ok((format!("b\"{}\"", escaped), P_ATOM))
            }
            ExpX::ArrayLiteral(elements) => {
                let expected = match &*undecorate_typ(&e.typ) {
                    TypX::Primitive(_, typs) => typs.first().and_then(|t| int_range_of_typ(t)),
                    _ => None,
                };
                let elements: Result<Vec<String>, String> =
                    elements.iter().map(|x| self.print_as(x, expected, 0)).collect();
                Ok((format!("[{}]", elements?.join(", ")), P_ATOM))
            }
            // A reference has a value now and one at the end; which one is meant must be said.
            ExpX::Var(_) if matches!(&*e.typ, TypX::MutRef(_)) => {
                Err("mutable reference stored in a value".to_string())
            }
            ExpX::Var(x) => Ok((self.var(x)?, P_ATOM)),
            // A `&mut` parameter as it is when the function is entered.
            ExpX::VarAt(x, VarAt::Pre) => Ok(if self.in_requires.get() {
                (self.var(x)?, P_ATOM)
            } else {
                (format!("old({})", self.var(x)?), P_ATOM)
            }),
            // A `&mut` parameter, or a result that is a mutable reference.
            ExpX::Unary(UnaryOp::MutRefCurrent, inner) => match &strip(inner).x {
                ExpX::VarAt(..) => Ok((format!("*{}", self.print(inner, P_UNARY)?), P_UNARY)),
                ExpX::Var(x) if Some(x) == self.ret.as_ref() => {
                    Ok((format!("*{}", self.var(x)?), P_UNARY))
                }
                _ => Err("mutable reference stored in a value".to_string()),
            },
            ExpX::Unary(UnaryOp::MutRefFuture(_), inner) => match &strip(inner).x {
                ExpX::VarAt(x, VarAt::Pre) if !self.in_requires.get() => {
                    Ok((format!("*final({})", self.var(x)?), P_UNARY))
                }
                ExpX::Var(x) if Some(x) == self.ret.as_ref() && !self.in_requires.get() => {
                    Ok((format!("*final({})", self.var(x)?), P_UNARY))
                }
                _ => Err("final value of a mutable reference in a precondition".to_string()),
            },
            ExpX::Unary(UnaryOp::Not, inner) => {
                Ok((format!("!{}", self.print(inner, P_UNARY)?), P_UNARY))
            }
            ExpX::Unary(UnaryOp::Clip { range, .. }, inner) => {
                Ok((format!("{} as {}", self.print(inner, P_AS)?, int_range_name(range)), P_AS))
            }
            ExpX::Unary(UnaryOp::Length(_), inner) => {
                Ok((format!("{}@.len()", self.print(inner, P_ATOM)?), P_ATOM))
            }
            ExpX::Unary(UnaryOp::CastToInteger, inner) => {
                Ok((format!("{} as int", self.print(inner, P_AS)?), P_AS))
            }
            // A function used as a value.
            ExpX::ExecFnByName(fun) => {
                let typs = match &*undecorate_typ(&e.typ) {
                    TypX::FnDef(_, typs, _) => typs.clone(),
                    _ => Arc::new(vec![]),
                };
                match self.trait_fun_path(fun, &typs).or_else(|| fun_source_path_opt(self.ctx, fun))
                {
                    Some(path) => Ok((path, P_ATOM)),
                    None => {
                        Err(format!("cannot print the function {}", fun_source_path(self.ctx, fun)))
                    }
                }
            }
            // The precondition or postcondition of a function value, as vstd states the
            // specification of a call through a trait bound.
            ExpX::Call(CallFun::InternalFun(f), _, args)
                if matches!(
                    f,
                    crate::sst::InternalFun::ClosureReq | crate::sst::InternalFun::ClosureEns
                ) =>
            {
                let name = match f {
                    crate::sst::InternalFun::ClosureReq => "call_requires",
                    _ => "call_ensures",
                };
                let args: Result<Vec<String>, String> =
                    args.iter().map(|a| self.print(a, 0)).collect();
                Ok((format!("{}({})", name, args?.join(", ")), P_ATOM))
            }
            ExpX::Unary(UnaryOp::BitNot(_), inner) => {
                let expected = int_range_of_typ(&inner.typ);
                Ok((format!("!{}", self.print_as(inner, expected, P_UNARY)?), P_UNARY))
            }
            ExpX::UnaryOpr(UnaryOpr::IntegerTypeBound(kind), bits) => {
                match Self::integer_type_bound(kind, bits) {
                    Some((s, _)) => Ok((s, P_ATOM)),
                    None => Err(format!("cannot print this expression: {}", describe_exp(e))),
                }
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
                let private =
                    matches!(&field.datatype, Dt::Path(_)) && self.is_private(&field.datatype)?;
                // `->` does not look through a reference as `.` does.
                let inner = if is_enum && !private {
                    self.print_dereferenced(inner)?
                } else {
                    self.print(inner, P_ATOM)?
                };
                Ok(match (&field.datatype, private, is_enum) {
                    (Dt::Path(path), true, _) => {
                        let helper = self.helper(path, &field.variant, Some(&field.field))?;
                        (format!("{}.{}()", inner, helper), P_ATOM)
                    }
                    (_, _, true) => {
                        (format!("{}->{}_{}", inner, field.variant, field.field), P_ATOM)
                    }
                    (_, _, false) => (format!("{}.{}", inner, field.field), P_ATOM),
                })
            }
            ExpX::UnaryOpr(UnaryOpr::IsVariant { variant, .. }, inner) => {
                Ok((format!("{} is {}", self.print_dereferenced(inner)?, variant), P_CMP))
            }
            // A slice or a `str` has no size, so two of them are compared by reference.
            ExpX::Binary(op @ (BinaryOp::Eq | BinaryOp::Ne), e1, e2)
                if matches!(
                    &*undecorate_typ(&e1.typ),
                    TypX::Primitive(
                        crate::ast::Primitive::Slice | crate::ast::Primitive::StrSlice,
                        _
                    )
                ) =>
            {
                let target = undecorate_typ(&e1.typ);
                let reference =
                    Arc::new(TypX::Decorate(crate::ast::TypDecoration::Ref, None, target));
                let op = if matches!(op, BinaryOp::Eq) { "==" } else { "!=" };
                let side = |e: &Exp| self.print_at(e, &reference, &HashMap::new(), P_CMP + 1);
                Ok((format!("{} {} {}", side(e1)?, op, side(e2)?), P_CMP))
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
                BinaryOp::Bitwise(op) => {
                    use crate::ast::BitwiseOp;
                    let (op, level) = match op {
                        BitwiseOp::BitOr => ("|", P_BIT_OR),
                        BitwiseOp::BitXor => ("^", P_BIT_XOR),
                        BitwiseOp::BitAnd => ("&", P_BIT_AND),
                        BitwiseOp::Shr => (">>", P_SHIFT),
                        BitwiseOp::Shl(..) => ("<<", P_SHIFT),
                    };
                    // The operands have the result's fixed-width type, except a shift amount,
                    // which keeps its own.
                    let typ = int_range_of_typ(&e.typ);
                    let right_typ = if level == P_SHIFT { int_range_of_typ(&e2.typ) } else { typ };
                    let left = match (typ, source_int_range(e1)) {
                        (Some(typ), Some(actual)) if typ != actual => {
                            let cast =
                                format!("{} as {}", self.print(e1, P_AS)?, int_range_name(&typ));
                            if op == "<<" { format!("({})", cast) } else { cast }
                        }
                        _ => self.print_left_of(op, e1, level)?,
                    };
                    let right = self.print_as(e2, right_typ, level + 1)?;
                    Ok((format!("{} {} {}", left, op, right), level))
                }
                BinaryOp::Index(..) => {
                    let index = self.print_as(e2, Some(IntRange::Int), 0)?;
                    Ok((format!("{}[{}]", self.print(e1, P_ATOM)?, index), P_ATOM))
                }
                _ => Err(format!("cannot print this operator: {}", variant_name(op))),
            },
            ExpX::If(cond, e1, e2) => {
                // Both branches must print with the same type.
                let expected = source_int_range(e);
                let first = match (&strip(e1).x, &strip(e2).x, expected) {
                    // Between two literals, a suffix on the first gives the type.
                    (ExpX::Const(Constant::Int(i)), ExpX::Const(Constant::Int(_)), Some(range)) => {
                        format!("{}{}", i, int_range_name(&range))
                    }
                    _ => self.print_as(e1, expected, 0)?,
                };
                let s = format!(
                    "if {} {{ {} }} else {{ {} }}",
                    self.print(cond, 0)?,
                    first,
                    self.print_as(e2, expected, 0)?
                );
                // Parenthesized everywhere except as a whole clause.
                Ok((s, 0))
            }
            ExpX::Call(CallFun::Fun(fun, _), typs, args) => self.call(fun, typs, args),
            ExpX::Bind(bnd, body) => match &bnd.x {
                BndX::Quant(quant, binders, _, _) => {
                    let q = match quant.quant {
                        air::ast::Quant::Forall => "forall",
                        air::ast::Quant::Exists => "exists",
                    };
                    // Variables are told apart by more than their names, so a variable free
                    // in the body can have a bound variable's name; rename the bound one.
                    // A free variable that has no name is reported where it is printed.
                    let free: HashSet<String> =
                        free_vars_exp(e).keys().filter_map(|x| self.var(x).ok()).collect();
                    let mut added: Vec<VarIdent> = Vec::new();
                    for b in binders.iter() {
                        let name = self.var(&b.name)?;
                        if free.contains(&name) {
                            let fresh = (1u64..)
                                .map(|n| format!("{}_{}", name, n))
                                .find(|fresh| !free.contains(fresh))
                                .expect("a fresh name");
                            self.renamed.borrow_mut().insert(b.name.clone(), fresh);
                            added.push(b.name.clone());
                        }
                    }
                    let printed: Result<String, String> = (|| {
                        let binders: Result<Vec<String>, String> = binders
                            .iter()
                            .map(|b| Ok(format!("{}: {}", self.var(&b.name)?, self.typ(&b.a)?)))
                            .collect();
                        Ok(format!("{}|{}| {}", q, binders?.join(", "), self.print(body, 0)?))
                    })();
                    for x in added {
                        self.renamed.borrow_mut().remove(&x);
                    }
                    Ok((printed?, 0))
                }
                _ => Err(format!("cannot print this binder: {}", variant_name(&bnd.x))),
            },
            ExpX::Ctor(Dt::Tuple(_), _, binders) => {
                // Each element is printed at its type in the tuple's type.
                let typs = match &*undecorate_typ(&e.typ) {
                    TypX::Datatype(_, typs, _) if typs.len() == binders.len() => Some(typs.clone()),
                    _ => None,
                };
                let fields: Result<Vec<String>, String> = binders
                    .iter()
                    .enumerate()
                    .map(|(i, b)| match &typs {
                        Some(typs) => self.print_at(&b.a, &typs[i], &HashMap::new(), 0),
                        None => self.print(&b.a, 0),
                    })
                    .collect();
                let fields = fields?;
                let comma = if fields.len() == 1 { "," } else { "" };
                Ok((format!("({}{})", fields.join(", "), comma), P_ATOM))
            }
            ExpX::Ctor(Dt::Path(path), variant, binders) => {
                self.ctor(path, variant, binders, &e.typ)
            }
            // A const generic parameter used as a value.
            ExpX::NullaryOpr(crate::ast::NullaryOpr::ConstGeneric(typ)) => {
                Ok((self.typ(typ)?, P_ATOM))
            }
            _ => Err(format!("cannot print this expression: {}", describe_exp(e))),
        }
    }
}

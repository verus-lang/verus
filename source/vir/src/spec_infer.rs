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
use crate::sst_util::{free_vars_exp, subst_exp, subst_typ};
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
    /// For an implementation of a trait method: the spec function of the trait that the
    /// trait's method requires, which this implementation's `requires` are the body of.
    /// The trait gives the preconditions of its implementations' methods.
    pub requires_fn: Option<String>,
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
    /// For a field that is a mutable reference, the function gives what the field points
    /// to: `Some(false)` for now (`*self.field`), `Some(true)` for when its borrow ends
    /// (`*final(self.field)`, which makes the function `#[verifier::prophetic]`).
    pub reference: Option<bool>,
    /// Where the function's body is visible. `None`: only in the type's module (`closed`),
    /// because that is where the type's fields are visible. Otherwise the scope in which
    /// they all are, as written in `open(..)`: `crate`, or `in crate::m`. Empty for
    /// everywhere (`open`).
    pub open: Option<String>,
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
    /// For an implementation of a trait method: the spec function through which the trait
    /// leaves the method's precondition to its implementations, whatever the outcome.
    pub trait_requires_fn: Option<String>,
    /// Every function the body calls, whatever the outcome.
    pub all_callees: Vec<CalleeInfo>,
}

/// How the crate's source names things, as far as the Rust compiler knows it and the
/// expressions that the analysis works on do not say.
#[derive(Clone, Debug)]
pub struct SourceNames {
    /// Whether the standard prelude is in scope, with `Vec`, `Box` and `String`. It is not in
    /// a `no_std` crate.
    pub std_prelude: bool,
    /// The name under which the crate's source reaches the `alloc` library: `alloc` if the
    /// crate declares it, otherwise `std`.
    pub alloc: String,
    /// For a type of the crate, the paths that name it, shortest first, each with the module
    /// inside which that path can be used (`None`: anywhere in the crate). A type that a
    /// private module declares and another module exports has more than one.
    pub paths: HashMap<crate::ast::Path, Vec<(String, Option<crate::ast::Path>)>>,
}

impl Default for SourceNames {
    fn default() -> Self {
        SourceNames { std_prelude: true, alloc: "alloc".to_string(), paths: HashMap::new() }
    }
}

/// Infer a specification for each exec function of the current module that has a body and no
/// specification, and report the result per function.
pub fn infer_krate(ctx: &Ctx, krate: &KrateSst, names: &SourceNames) -> Vec<FunctionReport> {
    let mut reports: Vec<FunctionReport> = Vec::new();
    let helpers = Helpers::new(ctx);
    for function in krate.functions.iter() {
        let in_module = function.x.owning_module.as_ref() == Some(&ctx.module.x.path);
        let check = match &function.x.exec_proof_check {
            Some(check) if in_module && function.x.mode == crate::ast::Mode::Exec => check,
            _ => continue,
        };
        let outcome = if has_requires(ctx, &helpers, function) || function.x.has.has_ensures {
            Outcome::Skipped
        } else {
            match infer_function(ctx, &helpers, names, function, check) {
                Ok(spec) => Outcome::Inferred(spec),
                Err(reason) => Outcome::Unsupported(reason),
            }
        };
        reports.push(FunctionReport {
            name: fun_source_path(ctx, &function.x.name),
            span: function.span.clone(),
            outcome,
            trait_requires_fn: requires_fn_of_impl(ctx, function)
                .and_then(|f| f.path.segments.last()?.name().map(|name| (**name).clone())),
            all_callees: callees_of_body(ctx, &helpers, &check.body),
        });
    }
    reports
}

/// The spec function `m_requires` of a trait that is the precondition of the trait's method
/// `method`, named `m`: each implementation of the trait says in it what its `m` requires.
fn requires_fn(method: &FunctionSst) -> Option<Fun> {
    let name = method.x.name.path.segments.last()?.name()?;
    method.x.decl.reqs.iter().find_map(|req| match &strip(req).x {
        ExpX::Call(CallFun::Fun(fun, _), _, _) => {
            let (own, of_method) = (&fun.path.segments, &method.x.name.path.segments);
            let is_named = own.last()?.is_name(&format!("{}_requires", name));
            let same_trait = own.len() == of_method.len()
                && own.iter().zip(of_method.iter()).rev().skip(1).all(|(a, b)| a == b);
            (is_named && same_trait && fun.path.krate == method.x.name.path.krate)
                .then(|| fun.clone())
        }
        _ => None,
    })
}

/// For an implementation `function` of a trait method: the spec function of the trait that
/// is the precondition of that method.
fn requires_fn_of_impl(ctx: &Ctx, function: &FunctionSst) -> Option<Fun> {
    match &function.x.kind {
        crate::ast::FunctionKind::TraitMethodImpl { method, .. } => {
            ctx.func_sst_map.get(method).and_then(requires_fn)
        }
        _ => None,
    }
}

/// Whether `function` has a precondition other than the one that each implementation of a
/// trait gives for its own method.
fn has_own_requires(function: &FunctionSst) -> bool {
    function.x.decl.reqs.len() > if requires_fn(function).is_some() { 1 } else { 0 }
}

/// Whether `function` has a precondition: a `requires` of its own, or for an implementation
/// of a trait method, the precondition it gives in the trait's spec function for it. One
/// that is `false` stands for a precondition that is not known, and does not count.
fn has_requires(ctx: &Ctx, helpers: &Helpers, function: &FunctionSst) -> bool {
    let gives_requires = || {
        let given = requires_fn_of_impl(ctx, function)
            .and_then(|f| helpers.requires_of(ctx, &f, &function.x.name));
        given.is_some_and(|body| !is_bool_const(&body, true) && !is_bool_const(&body, false))
    };
    has_own_requires(function) || gives_requires()
}

fn callee_info(ctx: &Ctx, helpers: &Helpers, callee: &Fun) -> CalleeInfo {
    let has = |fun: &Fun| match ctx.func_sst_map.get(fun) {
        Some(f) => (has_requires(ctx, helpers, f), f.x.has.has_ensures),
        None => (false, false),
    };
    let (mut has_requires, mut has_ensures) = has(callee);
    // An implementation of a trait method has the specification of the trait's method too.
    // One in this crate can still get a specification of its own.
    if let Some(crate::ast::FunctionKind::TraitMethodImpl { method, .. }) =
        ctx.func_sst_map.get(callee).map(|f| &f.x.kind)
    {
        if callee.path.krate != ctx.global.crate_name {
            let (method_requires, method_ensures) = has(method);
            has_requires |= method_requires;
            has_ensures |= method_ensures;
        }
    }
    CalleeInfo { name: fun_source_path(ctx, callee), has_requires, has_ensures }
}

/// The implementation that a call to the trait method `fun` is known to run, if it has a
/// declaration of its own: one that takes the trait's default body does not.
fn implementation<'a>(
    ctx: &'a Ctx,
    fun: &Fun,
    resolved: &Option<(Fun, crate::ast::Typs)>,
) -> Option<(&'a FunctionSst, crate::ast::Typs)> {
    let (resolved, typs) = resolved.as_ref().filter(|(f, _)| f != fun)?;
    let function = ctx.func_sst_map.get(resolved)?;
    let inherits = matches!(
        &function.x.kind,
        crate::ast::FunctionKind::TraitMethodImpl { inherit_body_from: Some(_), .. }
    );
    (!inherits).then(|| (function, typs.clone()))
}

/// Whether a call to `fun` with the type arguments `typs` is a call to a trait method that
/// says nothing about its result, on a type parameter or an associated type, for which the
/// implementation that runs is not known. Such a call is specified by `call_ensures`, which
/// stands for the postcondition of whichever implementation runs, so the caller's
/// specification does not wait for the callee's.
fn is_abstract_call(
    ctx: &Ctx,
    fun: &Fun,
    typs: &crate::ast::Typs,
    resolved: &Option<(Fun, crate::ast::Typs)>,
) -> bool {
    let is_open = |t: &Typ| matches!(&**t, TypX::TypParam(_) | TypX::Projection { .. });
    resolved.is_none()
        && typs.first().is_some_and(is_open)
        && ctx.func_sst_map.get(fun).is_some_and(|f| {
            matches!(&f.x.kind, crate::ast::FunctionKind::TraitMethodDecl { .. })
                && f.x.decl.enss.0.is_empty()
        })
}

/// Whether the trait method `fun` has a body in the trait, in this crate. What that body
/// requires becomes a precondition of the method, so a caller's specification waits for it
/// even where the call is specified by `call_ensures`.
fn has_default_body(ctx: &Ctx, fun: &Fun) -> bool {
    fun.path.krate == ctx.global.crate_name
        && ctx.func_sst_map.get(fun).is_some_and(|f| {
            matches!(&f.x.kind, crate::ast::FunctionKind::TraitMethodDecl { .. })
                && f.x.has.has_body
        })
}

/// The functions called by statements of `body`, in order of first appearance, apart from
/// those whose calls are specified by `call_ensures` alone.
fn callees_of_body(ctx: &Ctx, helpers: &Helpers, body: &Stm) -> Vec<CalleeInfo> {
    let mut seen: HashSet<Fun> = HashSet::new();
    let mut callees: Vec<CalleeInfo> = Vec::new();
    let _ = crate::sst_visitor::stm_visitor_dfs::<(), _>(body, &mut |stm| {
        if let StmX::Call { fun: CallTarget::Fun(fun), resolved_method, typ_args, .. } = &stm.x {
            // A call to a trait method is a call to the implementation that runs, if known.
            let known = !is_abstract_call(ctx, fun, typ_args, resolved_method)
                || has_default_body(ctx, fun);
            let fun = implementation(ctx, fun, resolved_method).map_or(fun, |(f, _)| &f.x.name);
            if known && seen.insert(fun.clone()) {
                callees.push(callee_info(ctx, helpers, fun));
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
    /// What a field that is a mutable reference points to, now or at the end of its borrow:
    /// the field, its type, and which of the two.
    Reference(crate::ast::FieldOpr, Typ, UnaryOp),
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
        ExpX::Unary(op @ (UnaryOp::MutRefCurrent | UnaryOp::MutRefFuture(_)), inner)
            if pars.len() == 1 =>
        {
            let ExpX::UnaryOpr(UnaryOpr::Field(opr), of) = &strip(inner).x else {
                return None;
            };
            let typ = field_typ(&opr.datatype, &opr.variant, &opr.field)?;
            let TypX::MutRef(target) = &*typ else {
                return None;
            };
            (par_of(of) == Some(0) && same(target, &function.x.inner_ret.x.typ))
                .then(|| HelperShape::Reference(opr.clone(), typ.clone(), *op))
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
    /// For a field that is a mutable reference: by datatype, variant, field, and whether the
    /// function gives the final value.
    reference: HashMap<(Dt, Ident, Ident, bool), Fun>,
    /// By datatype and variant.
    ctor: HashMap<(Dt, Ident), Fun>,
    /// The names of all functions, to keep new names apart from them.
    names: HashSet<String>,
    /// For each trait function, the functions that implement it, in a fixed order.
    impls: HashMap<Fun, Vec<Fun>>,
    /// For each node of the crate's call graph, the nodes with an edge to it.
    callers: std::cell::OnceCell<HashMap<crate::recursion::Node, Vec<crate::recursion::Node>>>,
}

impl Helpers {
    fn new(ctx: &Ctx) -> Helpers {
        let mut helpers = Helpers {
            shapes: HashMap::new(),
            field: HashMap::new(),
            reference: HashMap::new(),
            ctor: HashMap::new(),
            names: HashSet::new(),
            impls: HashMap::new(),
            callers: Default::default(),
        };
        let mut funs: Vec<&Fun> = ctx.func_sst_map.keys().collect();
        funs.sort();
        for fun in funs {
            helpers.names.insert(crate::ast_util::fun_as_friendly_rust_name(fun));
            if let crate::ast::FunctionKind::TraitMethodImpl { method, .. } =
                &ctx.func_sst_map[fun].x.kind
            {
                helpers.impls.entry(method.clone()).or_default().push(fun.clone());
            }
            let Some(shape) = helper_shape(ctx, &ctx.func_sst_map[fun]) else {
                continue;
            };
            // Of several functions for the same field, the most visible one is kept.
            let keep = |known: &mut Fun| {
                let visibility = |f: &Fun| ctx.func_map.get(f).map(|f| f.x.visibility.clone());
                if let (Some(old), Some(new)) = (visibility(known), visibility(fun)) {
                    if !new.at_least_as_restrictive_as(&old) {
                        *known = fun.clone();
                    }
                }
            };
            match &shape {
                HelperShape::Field(opr) => {
                    let key = (opr.datatype.clone(), opr.variant.clone(), opr.field.clone());
                    helpers.field.entry(key).and_modify(keep).or_insert(fun.clone());
                }
                HelperShape::Reference(opr, _, op) => {
                    let of_final = matches!(op, UnaryOp::MutRefFuture(_));
                    let key =
                        (opr.datatype.clone(), opr.variant.clone(), opr.field.clone(), of_final);
                    helpers.reference.entry(key).and_modify(keep).or_insert(fun.clone());
                }
                HelperShape::Ctor(dt, variant, _) => {
                    let key = (dt.clone(), variant.clone());
                    helpers.ctor.entry(key).and_modify(keep).or_insert(fun.clone());
                }
            }
            helpers.shapes.insert(fun.clone(), shape);
        }
        helpers
    }

    /// The body that the implementation with the method `of` gives for the trait's spec
    /// function `requires_fn`, if it gives one itself.
    fn requires_of(&self, ctx: &Ctx, requires_fn: &Fun, of: &Fun) -> Option<Exp> {
        let block = |f: &Fun| f.path.pop_segment();
        let own = self.impls.get(requires_fn)?.iter().find(|f| block(f) == block(of))?;
        let function = ctx.func_sst_map.get(own)?;
        let inherits = matches!(
            &function.x.kind,
            crate::ast::FunctionKind::TraitMethodImpl { inherit_body_from: Some(_), .. }
        );
        if inherits {
            return None;
        }
        Some(function.x.axioms.spec_axioms.as_ref()?.body_exp.clone())
    }
}

fn infer_function(
    ctx: &Ctx,
    helpers: &Helpers,
    names: &SourceNames,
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
            fun: function.x.name.clone(),
            ret: ret.clone(),
            ret_name: ret_name.clone(),
            renamed: Default::default(),
            helpers,
            names,
            module: function.x.owning_module.clone(),
            visibility: match ctx.func_map.get(&function.x.name) {
                Some(f) => f.x.visibility.clone(),
                None => crate::ast::Visibility { restricted_to: None },
            },
            needed: Default::default(),
            in_requires: Default::default(),
            references: Default::default(),
            dereferenced_self: Default::default(),
        },
        ret: ret.as_ref().map(|x| (x.clone(), function.x.inner_ret.x.typ.clone())),
        params: param_names.clone(),
        var_typs: HashMap::new(),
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
            let current = mk_unary(&par.span, target, UnaryOp::MutRefCurrent, &at_entry);
            let future = mk_unary(&par.span, target, FINAL, &at_entry);
            let reference = mk_ref(&par.span, &par.x.typ, &current, &future);
            state.store.insert(par.x.name.clone(), reference);
        }
    }
    let work: VecDeque<Stm> = VecDeque::from(vec![check.body.clone()]);
    let (pre, post) = engine.run(work, state)?;

    let requires = conjuncts(&pre);
    let mut ensures = conjuncts(&post);
    // A constant states its value as `ensures NAME == e`, and the body of a method in a
    // trait as `default_ensures`: neither has a `returns` clause.
    let is_const = matches!(function.x.item_kind, crate::ast::ItemKind::Const);
    let is_default = matches!(function.x.kind, crate::ast::FunctionKind::TraitMethodDecl { .. });
    // A postcondition `ret == e` is reported as `returns e`, which must have the return type.
    let mut returns_text: Option<String> = None;
    if let (Some(ret), false) = (&ret, is_const || is_default) {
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
    // Verus takes the preconditions of a trait method's implementation from the trait,
    // which can leave them to a spec function that the implementation gives the body of.
    // That function takes `self` by reference.
    let requires_fn = requires_fn_of_impl(ctx, function);
    let by_value = |p: &crate::sst::Par| {
        *p.x.name.0 == "self"
            && !matches!(&*p.x.typ, TypX::Decorate(crate::ast::TypDecoration::Ref, ..))
            && !matches!(&*p.x.typ, TypX::MutRef(_))
    };
    let self_by_value = function.x.pars.iter().find(|p| by_value(p)).map(|p| p.x.name.clone());
    engine.printer.in_requires.set(true);
    engine.printer.dereferenced_self.replace(self_by_value.filter(|_| requires_fn.is_some()));
    let requires_text = print_all(&requires);
    engine.printer.in_requires.set(false);
    engine.printer.dereferenced_self.take();
    let requires_text = requires_text?;
    let ensures_text = print_all(&ensures)?;
    // A body in a trait states what it requires on the trait's method, as any function does.
    if matches!(&function.x.kind, crate::ast::FunctionKind::TraitMethodImpl { .. })
        && !requires_text.is_empty()
        && requires_fn.is_none()
    {
        return Err("trait method implementation needs a precondition".to_string());
    }
    if is_const && !requires_text.is_empty() {
        return Err("constant needs a precondition".to_string());
    }
    let requires_fn = requires_fn
        .and_then(|f| f.path.segments.last()?.name().map(|name| (**name).clone()))
        .filter(|_| !requires_text.is_empty());
    let mentions_ret = match &ret {
        Some(ret) => ensures.iter().any(|e| free_vars_exp(e).contains_key(ret)),
        None => false,
    };

    let mut callees: Vec<CalleeInfo> = Vec::new();
    let mut seen: HashSet<Fun> = HashSet::new();
    for callee in engine.callees.iter() {
        if seen.insert(callee.clone()) {
            callees.push(callee_info(ctx, helpers, callee));
        }
    }

    Ok(InferredSpec {
        requires: requires_text,
        requires_fn,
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
    // The specification of a constant names its value as the constant.
    if matches!(function.x.item_kind, crate::ast::ItemKind::Const) {
        if let Some(name) = function.x.name.path.segments.last().and_then(|s| s.name()) {
            return (**name).clone();
        }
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

fn mk_or(e1: &Exp, e2: &Exp) -> Exp {
    if is_bool_const(e1, false) || is_bool_const(e2, true) {
        e2.clone()
    } else if is_bool_const(e2, false) || is_bool_const(e1, true) {
        e1.clone()
    } else {
        mk_binary(&e1.span, BinaryOp::Or, e1, e2)
    }
}

fn mk_implies(e1: &Exp, e2: &Exp) -> Exp {
    if is_bool_const(e1, true) || is_bool_const(e2, true) {
        e2.clone()
    } else if is_bool_const(e1, false) {
        mk_bool(&e1.span, true)
    } else if is_bool_const(e2, false) {
        mk_not(e1)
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
    // `forall|x| a && b(x)` is `a && forall|x| b(x)`, where Verus sees `a` without having to
    // choose a value for `x`. Likewise for `exists`, but there what uses another variable
    // of the analysis stays inside: that variable is quantified next, and the two
    // quantifiers are then written as one.
    let stays = |c: &Exp| {
        let vars = free_vars_exp(c);
        vars.contains_key(x)
            || (matches!(quant, air::ast::Quant::Exists) && vars.keys().any(|y| fresh_index(y) > 0))
    };
    let (with, without): (Vec<Exp>, Vec<Exp>) = conjuncts(body).into_iter().partition(stays);
    if !without.is_empty() && !with.is_empty() {
        let all = |es: &[Exp]| es.iter().fold(mk_bool(span, true), |acc, e| mk_and(&acc, e));
        return mk_and(&all(&without), &mk_quant(span, quant, x, typ, &all(&with)));
    }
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

/// The references and smart pointers (`&`, `Box`, `Rc`, `Arc`) that a type starts with, from
/// the outside in, where a type parameter stands for its argument in `typ_args`. Verus sees
/// through them, so expressions do not say where one is added or removed; source must.
fn pointers(typ: &Typ, typ_args: &HashMap<Ident, Typ>) -> Vec<crate::ast::TypDecoration> {
    use crate::ast::TypDecoration::{Arc, Box, Rc, Ref};
    match &**typ {
        TypX::Decorate(d @ (Ref | Box | Rc | Arc), _, inner) => {
            let mut all = vec![*d];
            all.extend(pointers(inner, typ_args));
            all
        }
        TypX::TypParam(x) => typ_args.get(x).map_or(vec![], |t| pointers(t, &HashMap::new())),
        _ => vec![],
    }
}

/// The smart pointers among the pointers that a type starts with.
fn owners(typ: &Typ) -> Vec<crate::ast::TypDecoration> {
    let is_owner = |d: &crate::ast::TypDecoration| *d != crate::ast::TypDecoration::Ref;
    pointers(typ, &HashMap::new()).into_iter().filter(is_owner).collect()
}

/// What to do to a value whose type starts with the pointers `have` where one that starts
/// with `want` is needed: how many times to dereference it, and the pointers to put it
/// behind then, from the inside out.
fn repoint(
    have: &[crate::ast::TypDecoration],
    want: &[crate::ast::TypDecoration],
) -> (usize, Vec<crate::ast::TypDecoration>) {
    let shared = have.iter().rev().zip(want.iter().rev()).take_while(|(h, w)| h == w).count();
    (have.len() - shared, want[..want.len() - shared].iter().rev().copied().collect())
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

/// Whether `typ` has no type parameter or associated type in it.
fn is_concrete(typ: &Typ) -> bool {
    match &**typ {
        TypX::TypParam(_) | TypX::Projection { .. } => false,
        TypX::Decorate(_, arg, inner) => {
            arg.as_ref().is_none_or(|a| is_concrete(&a.allocator_typ)) && is_concrete(inner)
        }
        TypX::Primitive(_, args) | TypX::Datatype(_, args, _) => args.iter().all(is_concrete),
        TypX::MutRef(inner) => is_concrete(inner),
        _ => true,
    }
}

/// Whether the type `typ` is `pattern` for some types in place of the parameters `params` of
/// `pattern`; those types are added to `found`.
fn match_typ(pattern: &Typ, typ: &Typ, params: &[Ident], found: &mut HashMap<Ident, Typ>) -> bool {
    let all = |ps: &crate::ast::Typs, ts: &crate::ast::Typs, found: &mut HashMap<Ident, Typ>| {
        ps.len() == ts.len()
            && ps.iter().zip(ts.iter()).all(|(p, t)| match_typ(p, t, params, found))
    };
    match (&**pattern, &**typ) {
        (TypX::TypParam(x), _) if params.contains(x) => match found.get(x) {
            Some(known) => crate::ast_util::types_equal(known, typ),
            None => {
                found.insert(x.clone(), typ.clone());
                true
            }
        },
        (TypX::Decorate(d1, a1, p), TypX::Decorate(d2, a2, t)) => {
            let allocators = match (a1, a2) {
                (Some(a1), Some(a2)) => {
                    match_typ(&a1.allocator_typ, &a2.allocator_typ, params, found)
                }
                (None, None) => true,
                _ => false,
            };
            d1 == d2 && allocators && match_typ(p, t, params, found)
        }
        (TypX::Primitive(p1, ps), TypX::Primitive(p2, ts)) => p1 == p2 && all(ps, ts, found),
        (TypX::Datatype(d1, ps, _), TypX::Datatype(d2, ts, _)) => d1 == d2 && all(ps, ts, found),
        (TypX::MutRef(p), TypX::MutRef(t)) => match_typ(p, t, params, found),
        _ => crate::ast_util::types_equal(pattern, typ),
    }
}

/// Whether some type that `typ` can stand for, with any types for its type parameters and
/// associated types, is `pattern` for some types in place of the parameters `params`; the
/// parts of `typ` that the parameters are matched with so far are in `found`.
fn may_match(pattern: &Typ, typ: &Typ, params: &[Ident], found: &mut HashMap<Ident, Typ>) -> bool {
    let all = |ps: &crate::ast::Typs, ts: &crate::ast::Typs, found: &mut HashMap<Ident, Typ>| {
        ps.len() == ts.len()
            && ps.iter().zip(ts.iter()).all(|(p, t)| may_match(p, t, params, found))
    };
    match (&**pattern, &**typ) {
        (TypX::TypParam(x), _) if params.contains(x) => match found.get(x) {
            // Two types that have no type parameters in them are the same type or not.
            Some(known) if is_concrete(known) && is_concrete(typ) => {
                crate::ast_util::types_equal(known, typ)
            }
            Some(_) => true,
            None => {
                found.insert(x.clone(), typ.clone());
                true
            }
        },
        (_, TypX::TypParam(_) | TypX::Projection { .. }) | (TypX::Projection { .. }, _) => true,
        (TypX::Decorate(d1, _, p), TypX::Decorate(d2, _, t)) => {
            d1 == d2 && may_match(p, t, params, found)
        }
        (TypX::Primitive(p1, ps), TypX::Primitive(p2, ts)) => p1 == p2 && all(ps, ts, found),
        (TypX::Datatype(d1, ps, _), TypX::Datatype(d2, ts, _)) => d1 == d2 && all(ps, ts, found),
        (TypX::MutRef(p), TypX::MutRef(t)) => may_match(p, t, params, found),
        _ => crate::ast_util::types_equal(pattern, typ),
    }
}

// ---------------------------------------------------------------------------
// Symbolic execution
// ---------------------------------------------------------------------------

/// The variant name that marks a mutable reference written as its two values.
const REFERENCE: &str = "%reference";

/// Why a value that holds a mutable reference cannot be followed.
const OPAQUE_REFERENCE: &str = "mutable reference in a collection or type parameter";

/// The preconditions and the postconditions of `function` for the types `typ_substs` of its
/// type parameters and the values `substs` of its parameters. A parameter that `substs` does
/// not give stays a variable.
fn spec_of(
    function: &FunctionSst,
    typ_substs: &HashMap<Ident, Typ>,
    substs: &HashMap<VarIdent, Exp>,
    with_default_ensures: bool,
) -> (Vec<Exp>, Vec<Exp>) {
    let decl = &function.x.decl;
    let instance = |e: &Exp| {
        // In a specification, `old(x)` of a parameter is the argument's value.
        let e = crate::sst_visitor::map_exp_visitor(e, &mut |e| match &e.x {
            ExpX::VarAt(x, VarAt::Pre) => e.new_x(ExpX::Var(x.clone())),
            _ => e.clone(),
        });
        subst_exp(typ_substs, substs, &e)
    };
    let default_enss = if with_default_ensures { decl.enss.1.iter() } else { [].iter() };
    (
        decl.reqs.iter().map(instance).collect(),
        decl.enss.0.iter().chain(default_enss).map(instance).collect(),
    )
}

/// A mutable reference, of type `typ`, as the value it points to now and the value it points
/// to when its borrow ends.
fn mk_ref(span: &Span, typ: &Typ, current: &Exp, future: &Exp) -> Exp {
    let binder = |i: usize, a: &Exp| {
        Arc::new(air::ast::BinderX { name: crate::def::positional_field_ident(i), a: a.clone() })
    };
    let binders = Arc::new(vec![binder(0, current), binder(1, future)]);
    SpannedTyped::new(span, typ, ExpX::Ctor(Dt::Tuple(2), Arc::new(REFERENCE.to_string()), binders))
}

/// Whether `e1` and `e2` are constructors of different variants of a type.
fn different_variants(e1: &Exp, e2: &Exp) -> bool {
    match (&strip(e1).x, &strip(e2).x) {
        (ExpX::Ctor(_, v1, _), ExpX::Ctor(_, v2, _)) => v1 != v2,
        _ => false,
    }
}

/// Conditions that hold wherever `fact` does, as its form shows: added to `out`.
fn consequences(fact: &Exp, out: &mut Vec<Exp>) {
    let mut both = |e1: Exp, e2: Exp| {
        for e in [e1, e2] {
            consequences(&e, out);
            out.push(e);
        }
    };
    match &strip(fact).x {
        ExpX::Binary(BinaryOp::And, e1, e2) => both(e1.clone(), e2.clone()),
        ExpX::If(cond, e1, e2) if is_bool_const(e2, false) => both(cond.clone(), e1.clone()),
        ExpX::If(cond, e1, e2) if is_bool_const(e1, false) => both(mk_not(cond), e2.clone()),
        ExpX::Unary(UnaryOp::Not, inner) => match &strip(inner).x {
            ExpX::Binary(BinaryOp::Implies, e1, e2) => both(e1.clone(), mk_not(e2)),
            ExpX::Binary(BinaryOp::Or, e1, e2) => both(mk_not(e1), mk_not(e2)),
            ExpX::If(cond, e1, e2) if is_bool_const(e2, true) => both(cond.clone(), mk_not(e1)),
            ExpX::If(cond, e1, e2) if is_bool_const(e1, true) => both(mk_not(cond), mk_not(e2)),
            _ => {}
        },
        _ => {}
    }
}

/// The two values of a mutable reference built by `mk_ref`.
fn as_ref(e: &Exp) -> Option<(Exp, Exp)> {
    match &strip(e).x {
        ExpX::Ctor(Dt::Tuple(2), variant, binders) if **variant == REFERENCE => {
            Some((binders[0].a.clone(), binders[1].a.clone()))
        }
        _ => None,
    }
}

fn mk_unary(span: &Span, typ: &Typ, op: UnaryOp, e: &Exp) -> Exp {
    SpannedTyped::new(span, typ, ExpX::Unary(op, e.clone()))
}

const FINAL: UnaryOp = UnaryOp::MutRefFuture(crate::ast::MutRefFutureSourceName::Final);

/// The type a mutable reference points to.
fn target_typ(typ: &Typ) -> Option<Typ> {
    match &**typ {
        TypX::MutRef(target) => Some(target.clone()),
        _ => None,
    }
}

/// The number that tells apart the variables made by `Engine::fresh_var`: later ones are
/// larger.
fn fresh_index(x: &VarIdent) -> u64 {
    match &x.1 {
        VarIdentDisambiguate::VirTemp(n) => *n,
        _ => 0,
    }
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
    /// A mutable reference is the pair of the value it points to now and the value it points
    /// to when its borrow ends (`mk_ref`); for a `&mut` parameter `x` those start as `*old(x)`
    /// and `*final(x)`.
    store: HashMap<VarIdent, Exp>,
    /// Printed forms of the conditions known to hold on this path.
    facts: HashSet<String>,
    /// Printed forms of expressions known to lie in an integer range on this path.
    ranges: Vec<(String, IntRange)>,
    /// The variables that stand for values not determined yet: the final value of a borrow,
    /// or part of a callee's result that holds a mutable reference.
    pending: HashSet<VarIdent>,
}

struct Engine<'a> {
    ctx: &'a Ctx,
    span: Span,
    printer: Printer<'a>,
    ret: Option<(VarIdent, Typ)>,
    params: HashSet<VarIdent>,
    /// The types of the variables made by `fresh_var`.
    var_typs: HashMap<VarIdent, Typ>,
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
            ExpX::Binary(BinaryOp::Or, e1, e2)
                if [e1, e2].iter().any(|x| matches!(&x.x, ExpX::Const(Constant::Bool(_)))) =>
            {
                mk_or(e1, e2)
            }
            // `b == true` is `b`, and `b == false` is `!b`.
            ExpX::Binary(BinaryOp::Eq, e1, e2)
                if [e1, e2].iter().any(|x| matches!(&x.x, ExpX::Const(Constant::Bool(_)))) =>
            {
                let (constant, other) =
                    if matches!(&e1.x, ExpX::Const(_)) { (e1, e2) } else { (e2, e1) };
                if is_bool_const(constant, true) { other.clone() } else { mk_not(other) }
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
            ExpX::Call(CallFun::Fun(fun, _), typs, _)
                if self.constant_of(st, fun, typs).is_some() =>
            {
                self.constant_of(st, fun, typs).expect("a constant")
            }
            ExpX::Call(CallFun::Fun(fun, _), typs, args)
                if self.precondition_of(st, fun, typs, args).is_some() =>
            {
                self.precondition_of(st, fun, typs, args).expect("a precondition")
            }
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
                        // What a field that is a mutable reference points to.
                        HelperShape::Reference(opr, typ, op) => {
                            let field = UnaryOpr::Field(opr.clone());
                            let read = SpannedTyped::new(
                                &e.span,
                                typ,
                                ExpX::UnaryOpr(field, args[0].clone()),
                            );
                            let read = self.project(st, &read, &args[0], opr).unwrap_or(read);
                            self.deref(st, &e.new_x(ExpX::Unary(*op, read.clone())), op, &read)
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
            ExpX::Unary(op @ (UnaryOp::MutRefCurrent | UnaryOp::MutRefFuture(_)), inner) => {
                self.deref(st, e, op, inner)
            }
            // The conclusion is read where the condition holds.
            ExpX::Binary(BinaryOp::Implies, e1, e2) => mk_implies(e1, &self.assuming(e1, e2)),
            // Two mutable references are equal if they point to the same values, now and at
            // the end.
            ExpX::Binary(BinaryOp::Eq, e1, e2)
                if matches!(&*e1.typ, TypX::MutRef(_))
                    && (as_ref(e1).is_some() || as_ref(e2).is_some()) =>
            {
                let target = target_typ(&e1.typ).expect("a reference type");
                let both = |op: UnaryOp| {
                    let of = |e: &Exp| {
                        let like = mk_unary(&e.span, &target, op, e);
                        self.deref(st, &like, &op, e)
                    };
                    self.simplify(st, &mk_binary(&e.span, BinaryOp::Eq, &of(e1), &of(e2)))
                };
                mk_and(&both(UnaryOp::MutRefCurrent), &both(FINAL))
            }
            // Both sides are the same expression.
            ExpX::Binary(BinaryOp::Eq, e1, e2) if matches!((self.key(e1), self.key(e2)), (Some(k1), Some(k2)) if k1 == k2) => {
                mk_bool(&e.span, true)
            }
            // Values of different variants are different.
            ExpX::Binary(BinaryOp::Eq, e1, e2) if different_variants(e1, e2) => {
                mk_bool(&e.span, false)
            }
            // Two integer literals are equal or they are not.
            ExpX::Binary(op @ (BinaryOp::Eq | BinaryOp::Ne), e1, e2) => {
                match (&strip(e1).x, &strip(e2).x) {
                    (ExpX::Const(Constant::Int(i1)), ExpX::Const(Constant::Int(i2))) => {
                        mk_bool(&e.span, (i1 == i2) == matches!(op, BinaryOp::Eq))
                    }
                    _ => e.clone(),
                }
            }
            // Arithmetic on two natural-number literals.
            ExpX::Binary(BinaryOp::Arith(op), e1, e2) => match (&strip(e1).x, &strip(e2).x) {
                (ExpX::Const(Constant::Int(i1)), ExpX::Const(Constant::Int(i2)))
                    if *i1 >= BigInt::from(0) && *i2 >= BigInt::from(0) =>
                {
                    let zero = *i2 == BigInt::from(0);
                    let value = match op {
                        ArithOp::Add => Some(i1 + i2),
                        ArithOp::Mul => Some(i1 * i2),
                        ArithOp::Sub if i1 >= i2 => Some(i1 - i2),
                        ArithOp::EuclideanDiv if !zero => Some(i1 / i2),
                        ArithOp::EuclideanMod if !zero => Some(i1 % i2),
                        _ => None,
                    };
                    match value {
                        Some(value) => e.new_x(ExpX::Const(Constant::Int(value))),
                        None => e.clone(),
                    }
                }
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
            // That borrows have ended is acted on where it is assumed as a statement; anywhere
            // else it says nothing that a specification can use.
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

    fn is_single_variant(&self, dt: &Dt) -> bool {
        match dt {
            Dt::Tuple(_) => true,
            Dt::Path(_) => self.ctx.datatype_map.get(dt).is_some_and(|d| d.x.variants.len() == 1),
        }
    }

    /// If each field of a constructor of `variant`, of type `typ`, is that same field read
    /// from one value of that type: that value, which is then of that variant.
    fn built_from_fields_of(
        &self,
        typ: &Typ,
        variant: &Ident,
        binders: &crate::ast::Binders<Exp>,
    ) -> Option<Exp> {
        if **variant == REFERENCE || binders.is_empty() {
            return None;
        }
        let mut whole: Option<(Exp, String)> = None;
        for b in binders.iter() {
            let ExpX::UnaryOpr(UnaryOpr::Field(opr), inner) = &strip(&b.a).x else {
                return None;
            };
            if opr.variant != *variant || opr.field != b.name {
                return None;
            }
            // Not `(&x.0, &x.1)` for a pair `x`, which is a pair of another type.
            if !crate::ast_util::types_equal(&inner.typ, typ) {
                return None;
            }
            let key = self.key(inner)?;
            match &whole {
                Some((_, k)) if *k != key => return None,
                Some(_) => {}
                None => whole = Some((inner.clone(), key)),
            }
        }
        whole.map(|(e, _)| e)
    }

    /// `e` with what says less than it seems to written as that: a struct built from all the
    /// fields of one value is that value, and `x == Variant(x.field, ..)` says only that `x`
    /// is of that variant.
    fn plainly(&self, e: &Exp) -> Exp {
        let plain = crate::sst_visitor::map_exp_visitor(e, &mut |e| match &e.x {
            ExpX::Ctor(dt, variant, binders) if self.is_single_variant(dt) => {
                self.built_from_fields_of(&e.typ, variant, binders).unwrap_or_else(|| e.clone())
            }
            ExpX::Binary(BinaryOp::Eq, e1, e2) => {
                let of_own_fields = [(e1, e2), (e2, e1)].into_iter().find_map(|(x, value)| {
                    let ExpX::Ctor(dt, variant, binders) = &strip(value).x else {
                        return None;
                    };
                    let whole = self.built_from_fields_of(&value.typ, variant, binders)?;
                    if self.key(&whole)? != self.key(x)? {
                        return None;
                    }
                    let is = UnaryOpr::IsVariant { datatype: dt.clone(), variant: variant.clone() };
                    Some(e.new_x(ExpX::UnaryOpr(is, x.clone())))
                });
                of_own_fields.unwrap_or_else(|| e.clone())
            }
            _ => e.clone(),
        });
        self.simplify(&State::default(), &plain)
    }

    /// The function that implements the trait function `method` for the type arguments
    /// `typs` of a call to it (the implementing type first), with the types that the
    /// implementation's own type parameters stand for. Only if no other implementation can
    /// be the one for these types, whatever their type parameters stand for; the
    /// implementation that a call is `known` to run needs no such check.
    fn resolve_impl(
        &self,
        method: &Fun,
        typs: &crate::ast::Typs,
        known: Option<&Fun>,
    ) -> Option<(FunctionSst, HashMap<Ident, Typ>)> {
        // A type parameter can stand for a type whose implementation is not known here.
        let is_open = |t: &Typ| matches!(&**t, TypX::TypParam(_) | TypX::Projection { .. });
        if known.is_none() && typs.first().is_some_and(is_open) {
            return None;
        }
        let mut resolved = None;
        for fun in self.printer.helpers.impls.get(method)?.iter() {
            if known.is_some_and(|k| k != fun) {
                continue;
            }
            let function = self.ctx.func_sst_map.get(fun)?;
            let crate::ast::FunctionKind::TraitMethodImpl { trait_typ_args, .. } = &function.x.kind
            else {
                continue;
            };
            // The type parameters of the method itself come last, on both sides.
            let params = &function.x.typ_params;
            let Some(own) =
                typs.len().checked_sub(trait_typ_args.len()).filter(|n| *n <= params.len())
            else {
                continue;
            };
            let (of_impl, of_method) = params.split_at(params.len() - own);
            let pairs = || trait_typ_args.iter().zip(typs.iter());
            let mut some = HashMap::new();
            if known.is_none() && !pairs().all(|(p, t)| may_match(p, t, of_impl, &mut some)) {
                continue;
            }
            if resolved.is_some() {
                return None;
            }
            let mut found: HashMap<Ident, Typ> = of_method
                .iter()
                .cloned()
                .zip(typs[trait_typ_args.len()..].iter().cloned())
                .collect();
            let fits = pairs().all(|(p, t)| match_typ(p, t, of_impl, &mut found))
                && params.iter().all(|x| found.contains_key(x));
            if !fits {
                return None;
            }
            resolved = Some((function.clone(), found));
        }
        resolved
    }

    /// `e` with `call_requires(f, args)` and `call_ensures(f, args, result)` of a named
    /// function `f` replaced by that function's specification. The function's precondition
    /// implies `call_requires`, and `call_ensures` implies its postcondition, so each is
    /// replaced only where that keeps `e` sufficient as an obligation (`goal`) or true as
    /// an assumption. `positive` says whether `e` is under an even number of negations.
    fn unfold(&mut self, e: &Exp, goal: bool, positive: bool, depth: usize) -> Exp {
        let same = |this: &mut Self, e: &Exp| this.unfold(e, goal, positive, depth);
        let opposite = |this: &mut Self, e: &Exp| this.unfold(e, goal, !positive, depth);
        match &e.x {
            ExpX::Binary(op @ (BinaryOp::And | BinaryOp::Or), e1, e2) => {
                let (e1, e2) = (same(self, e1), same(self, e2));
                e.new_x(ExpX::Binary(*op, e1, e2))
            }
            ExpX::Binary(BinaryOp::Implies, e1, e2) => {
                let (e1, e2) = (opposite(self, e1), same(self, e2));
                e.new_x(ExpX::Binary(BinaryOp::Implies, e1, e2))
            }
            ExpX::Unary(UnaryOp::Not, e1) => {
                let e1 = opposite(self, e1);
                e.new_x(ExpX::Unary(UnaryOp::Not, e1))
            }
            ExpX::If(cond, e1, e2) => {
                let (e1, e2) = (same(self, e1), same(self, e2));
                e.new_x(ExpX::If(cond.clone(), e1, e2))
            }
            ExpX::Bind(bnd, body) if matches!(&bnd.x, BndX::Quant(..)) => {
                let body = same(self, body);
                e.new_x(ExpX::Bind(bnd.clone(), body))
            }
            ExpX::Call(CallFun::InternalFun(f), _, args) if depth < 8 => {
                let is_requires = match f {
                    crate::sst::InternalFun::ClosureReq => true,
                    crate::sst::InternalFun::ClosureEns => false,
                    _ => return e.clone(),
                };
                // A precondition can stand for `call_requires` where it has to be shown,
                // and a postcondition for `call_ensures` where it is known.
                if is_requires != (goal == positive) {
                    return e.clone();
                }
                match self.spec_of_function_value(&e.span, is_requires, args) {
                    Some(spec) => self.unfold(&spec, goal, positive, depth + 1),
                    // Nothing is known about a function that Verus has no declaration of.
                    None if !is_requires && self.is_undeclared(&args[0].typ) => {
                        mk_bool(&e.span, true)
                    }
                    None => e.clone(),
                }
            }
            _ => e.clone(),
        }
    }

    /// Adds the conjuncts of `e` to `out`, with a new variable, added to `bound`, for each
    /// variable of an `exists` that is one of them.
    fn open_exists(
        &mut self,
        span: &Span,
        e: &Exp,
        bound: &mut Vec<(VarIdent, Typ)>,
        out: &mut Vec<Exp>,
    ) {
        for part in conjuncts(e) {
            let (binders, body) = match &strip(&part).x {
                ExpX::Bind(bnd, body) => match &bnd.x {
                    BndX::Quant(quant, binders, _, _) if quant.quant == air::ast::Quant::Exists => {
                        (binders.clone(), body.clone())
                    }
                    _ => {
                        out.push(part);
                        continue;
                    }
                },
                _ => {
                    out.push(part);
                    continue;
                }
            };
            let mut substs: HashMap<VarIdent, Exp> = HashMap::new();
            for binder in binders.iter() {
                let (x, x_exp) = self.fresh_var(span, &binder.a);
                if matches!(&*binder.a, TypX::MutRef(_)) {
                    self.printer.references.borrow_mut().insert(x.clone());
                }
                bound.push((x, binder.a.clone()));
                substs.insert(binder.name.clone(), x_exp);
            }
            let body = subst_exp(&HashMap::new(), &substs, &body);
            self.open_exists(span, &body, bound, out);
        }
    }

    /// `call_ensures(f, (parameters), result)` for the function `callee` with the type
    /// arguments `typs`, in terms of its parameters `ret_par` for the result.
    /// No two mutable references are known to be the same one, so a mutable reference among
    /// these is a new variable, added to `bound`, for a reference that points to the same
    /// values now and in the end.
    fn call_ensures(
        &mut self,
        span: &Span,
        callee: &FunctionSst,
        (typs, typ_substs): (&crate::ast::Typs, &HashMap<Ident, Typ>),
        ret_par: &Option<crate::sst::Par>,
        bound: &mut Vec<(VarIdent, Typ)>,
    ) -> Vec<Exp> {
        let mut facts: Vec<Exp> = Vec::new();
        let mut value = |this: &mut Self, par: &crate::sst::Par| -> Exp {
            let typ = subst_typ(typ_substs, &par.x.typ);
            let var = SpannedTyped::new(span, &typ, ExpX::Var(par.x.name.clone()));
            let TypX::MutRef(target) = &*typ else {
                return var;
            };
            let (reference, reference_exp) = this.fresh_var(span, &typ);
            this.printer.references.borrow_mut().insert(reference.clone());
            bound.push((reference, typ.clone()));
            for op in [UnaryOp::MutRefCurrent, FINAL] {
                let of = |e: &Exp| mk_unary(span, target, op, e);
                facts.push(mk_binary(span, BinaryOp::Eq, &of(&reference_exp), &of(&var)));
            }
            reference_exp
        };
        let pars = callee.x.decl.req_inv_pars.iter();
        let args: Vec<Exp> = pars
            .filter(|p| !crate::def::is_dummy_param_name(&p.x.name))
            .map(|p| value(self, p))
            .collect();
        let binders = args.iter().enumerate().map(|(i, a)| {
            let name = crate::def::positional_field_ident(i);
            Arc::new(air::ast::BinderX { name, a: a.clone() })
        });
        let tuple = ExpX::Ctor(
            Dt::Tuple(args.len()),
            crate::def::prefix_tuple_variant(args.len()),
            Arc::new(binders.collect()),
        );
        let arg_typs = Arc::new(args.iter().map(|a| a.typ.clone()).collect::<Vec<_>>());
        let tuple = SpannedTyped::new(span, &crate::ast_util::mk_tuple_typ(&arg_typs), tuple);
        let function_typ = Arc::new(TypX::FnDef(callee.x.name.clone(), typs.clone(), None));
        let function =
            SpannedTyped::new(span, &function_typ, ExpX::ExecFnByName(callee.x.name.clone()));
        let result = match ret_par {
            Some(ret_par) => value(self, ret_par),
            None => SpannedTyped::new(
                span,
                &crate::ast_util::unit_typ(),
                ExpX::Ctor(Dt::Tuple(0), crate::def::prefix_tuple_variant(0), Arc::new(vec![])),
            ),
        };
        let call_typs = Arc::new(vec![function_typ, tuple.typ.clone(), result.typ.clone()]);
        let call_fun = CallFun::InternalFun(crate::sst::InternalFun::ClosureEns);
        let call = ExpX::Call(call_fun, call_typs, Arc::new(vec![function, tuple, result]));
        facts.insert(0, SpannedTyped::new(span, &bool_typ(), call));
        facts
    }

    /// Whether `typ` is the type of a trait method for types that have an implementation of
    /// the trait, where Verus has no declaration of that implementation's method.
    fn is_undeclared(&self, typ: &Typ) -> bool {
        let TypX::FnDef(fun, typs, None) = &*undecorate_typ(typ) else {
            return false;
        };
        let is_method =
            self.ctx.func_sst_map.get(fun).is_some_and(|f| {
                matches!(&f.x.kind, crate::ast::FunctionKind::TraitMethodDecl { .. })
            });
        let is_open = |t: &Typ| matches!(&**t, TypX::TypParam(_) | TypX::Projection { .. });
        let impls = self.printer.helpers.impls.get(fun).map(|impls| impls.iter());
        let may_be_declared = impls.into_iter().flatten().any(|f| {
            match self.ctx.func_sst_map.get(f).map(|f| (&f.x.kind, &f.x.typ_params)) {
                Some((
                    crate::ast::FunctionKind::TraitMethodImpl { trait_typ_args, .. },
                    params,
                )) => {
                    let mut found = HashMap::new();
                    let mut pairs = trait_typ_args.iter().zip(typs.iter());
                    pairs.all(|(p, t)| may_match(p, t, params, &mut found))
                }
                _ => false,
            }
        });
        is_method && !typs.first().is_some_and(is_open) && !may_be_declared
    }

    /// The precondition of the function that `args[0]` names, for the tuple of arguments
    /// `args[1]`; or its postcondition, for the result `args[2]` too.
    fn spec_of_function_value(
        &mut self,
        span: &Span,
        is_requires: bool,
        args: &crate::sst::Exps,
    ) -> Option<Exp> {
        let TypX::FnDef(fun, typs, resolved) = &*undecorate_typ(&args[0].typ) else {
            return None;
        };
        let function = self.ctx.func_sst_map.get(fun)?.clone();
        let typ_substs: HashMap<Ident, Typ> = match function.x.typ_params.len() == typs.len() {
            true => function.x.typ_params.iter().cloned().zip(typs.iter().cloned()).collect(),
            false => return None,
        };
        // A trait method stands for its implementation for these types, which has the
        // trait's specification and its own.
        let mut specs = vec![(function.clone(), typ_substs)];
        if matches!(&function.x.kind, crate::ast::FunctionKind::TraitMethodDecl { .. }) {
            let implementation = self.resolve_impl(fun, typs, resolved.as_ref())?;
            // One that takes the trait's default body has no specification of its own.
            let inherits = matches!(
                &implementation.0.x.kind,
                crate::ast::FunctionKind::TraitMethodImpl { inherit_body_from: Some(_), .. }
            );
            if !inherits {
                specs.push(implementation);
            }
        }
        let mut spec = mk_bool(span, true);
        for (function, typ_substs) in specs.iter() {
            let decl = &function.x.decl;
            let pars: Vec<_> = decl
                .req_inv_pars
                .iter()
                .filter(|p| !crate::def::is_dummy_param_name(&p.x.name))
                .collect();
            if function.x.mode != crate::ast::Mode::Exec {
                return None;
            }
            let mut substs: HashMap<VarIdent, Exp> = HashMap::new();
            for (i, par) in pars.iter().enumerate() {
                let value = match &strip(&args[1]).x {
                    ExpX::Ctor(Dt::Tuple(n), _, binders) if *n == pars.len() => {
                        binders[i].a.clone()
                    }
                    _ => {
                        let field = crate::ast_util::mk_tuple_field_opr(pars.len(), i);
                        let typ = subst_typ(typ_substs, &par.x.typ);
                        let read = ExpX::UnaryOpr(UnaryOpr::Field(field), args[1].clone());
                        SpannedTyped::new(span, &typ, read)
                    }
                };
                substs.insert(par.x.name.clone(), value);
            }
            if let (false, true, Some(ret)) =
                (is_requires, function.x.ens_has_return, decl.ens_pars.last())
            {
                substs.insert(ret.x.name.clone(), args[2].clone());
            }
            let (reqs, enss) = spec_of(function, typ_substs, &substs, false);
            for e in if is_requires { reqs } else { enss } {
                spec = mk_and(&spec, &e);
            }
        }
        // The specification is that of the function that runs.
        self.callees.push(specs.last().expect("a function").0.x.name.clone());
        Some(spec)
    }

    /// The constant that a call to the trait function `fun` with no arguments is for the
    /// types `typs`, where its implementation for those types says so in a body that is
    /// visible here: `<u8 as PartialEqSpec<u8>>::obeys_eq_spec()` is `true`.
    fn constant_of(&self, st: &State, fun: &Fun, typs: &crate::ast::Typs) -> Option<Exp> {
        let (function, typ_substs) = self.resolve_impl(fun, typs, None)?;
        if !function.x.pars.iter().all(|p| crate::def::is_dummy_param_name(&p.x.name))
            || !self.body_is_visible(&function.x.name)
        {
            return None;
        }
        let body = &function.x.axioms.spec_axioms.as_ref()?.body_exp;
        // An implementation that says `false` for a precondition does not know it.
        if self.is_precondition_fn(fun) && is_bool_const(body, false) {
            return None;
        }
        // The body can call the same function for the types' parts, which are smaller.
        let value = self.simplify(st, &subst_exp(&typ_substs, &HashMap::new(), body));
        matches!(&strip(&value).x, ExpX::Const(Constant::Bool(_))).then_some(value)
    }

    /// Whether `fun` is the spec function `m_requires` of a trait, which gives the
    /// precondition of the trait's method `m`.
    fn is_precondition_fn(&self, fun: &Fun) -> bool {
        let named = fun
            .path
            .segments
            .last()
            .and_then(|s| s.name())
            .is_some_and(|name| name.ends_with("_requires"));
        named
            && self.ctx.func_sst_map.get(fun).is_some_and(|decl| {
                matches!(&decl.x.kind, crate::ast::FunctionKind::TraitMethodDecl { .. })
                    && decl.x.mode == crate::ast::Mode::Spec
            })
    }

    /// What a call to `fun` is, where `fun` is the spec function `m_requires` of a trait that
    /// gives the precondition of the trait's method `m`, and the types `typs` have a known
    /// implementation: the body that implementation gives, or else the trait's own. An
    /// implementation that says `false` does not know its precondition, and the call stays.
    fn precondition_of(
        &self,
        st: &State,
        fun: &Fun,
        typs: &crate::ast::Typs,
        args: &crate::sst::Exps,
    ) -> Option<Exp> {
        use crate::ast::FunctionKind;
        if !self.is_precondition_fn(fun) {
            return None;
        }
        let decl = self.ctx.func_sst_map.get(fun)?;
        let (function, typ_substs) = self.resolve_impl(fun, typs, None)?;
        let inherits = matches!(
            &function.x.kind,
            FunctionKind::TraitMethodImpl { inherit_body_from: Some(_), .. }
        );
        let (function, typ_substs) = if inherits && decl.x.typ_params.len() == typs.len() {
            (decl.clone(), decl.x.typ_params.iter().cloned().zip(typs.iter().cloned()).collect())
        } else {
            (function, typ_substs)
        };
        let pars: Vec<_> = function
            .x
            .pars
            .iter()
            .filter(|p| !crate::def::is_dummy_param_name(&p.x.name))
            .collect();
        if pars.len() != args.len() || !self.body_is_visible(&function.x.name) {
            return None;
        }
        let body = &function.x.axioms.spec_axioms.as_ref()?.body_exp;
        if is_bool_const(body, false) {
            return None;
        }
        let substs: HashMap<VarIdent, Exp> =
            pars.iter().map(|p| p.x.name.clone()).zip(args.iter().cloned()).collect();
        Some(self.simplify(st, &subst_exp(&typ_substs, &substs, body)))
    }

    /// What the mutable reference `inner` points to, now or at the end of its borrow as `op`
    /// says, where `inner` gives it. `like` is the expression `op(inner)`.
    fn deref(&self, st: &State, like: &Exp, op: &UnaryOp, inner: &Exp) -> Exp {
        if let Some((current, future)) = as_ref(inner) {
            return if matches!(op, UnaryOp::MutRefCurrent) { current } else { future };
        }
        match &strip(inner).x {
            ExpX::If(cond, e1, e2) => {
                let on = |e: &Exp| self.deref(st, &like.new_x(ExpX::Unary(*op, e.clone())), op, e);
                self.mk_if(st, like, cond, &on(e1), &on(e2))
            }
            _ => like.clone(),
        }
    }

    /// `if cond { e1 } else { e2 }`, reduced where `cond` is decided on this path or the
    /// branches are boolean constants. `like` gives the span and type.
    fn mk_if(&self, st: &State, like: &Exp, cond: &Exp, e1: &Exp, e2: &Exp) -> Exp {
        let known = |c: &Exp| self.key(c).is_some_and(|k| st.facts.contains(&k));
        let same_variable = match (&strip(e1).x, &strip(e2).x) {
            (ExpX::Var(x1), ExpX::Var(x2)) => x1 == x2,
            _ => false,
        };
        if is_bool_const(cond, true) || known(cond) || same_variable {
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
        } else if is_bool_const(e2, false) {
            // A condition that holds only in one branch holds with that branch's condition.
            mk_and(cond, &self.assuming(cond, e1))
        } else if is_bool_const(e1, false) {
            let not_cond = mk_not(cond);
            mk_and(&not_cond, &self.assuming(&not_cond, e2))
        } else {
            // Inside each branch the condition is decided.
            let e1 = self.assuming(cond, e1);
            let e2 = self.assuming(&mk_not(cond), e2);
            if is_bool_const(&e1, true) && is_bool_const(&e2, true) {
                return e1;
            }
            SpannedTyped::new(&like.span, &like.typ, ExpX::If(cond.clone(), e1, e2))
        }
    }

    /// `e` where `fact` holds: conditionals in `e` on `fact` or its negation are reduced, and
    /// so are occurrences of `fact` itself. Likewise for the conditions that `fact` is made
    /// of: both `a` and `b` hold where `a && b` does.
    fn assuming(&self, fact: &Exp, e: &Exp) -> Exp {
        let mut parts = Vec::new();
        consequences(fact, &mut parts);
        parts.iter().fold(self.assuming_one(fact, e), |e, part| self.assuming_one(part, &e))
    }

    fn assuming_one(&self, fact: &Exp, e: &Exp) -> Exp {
        let (Some(holds), Some(fails)) = (self.key(fact), self.key(&mk_not(fact))) else {
            return e.clone();
        };
        // Inside a quantifier a variable of `fact` could be a different, bound one.
        let mut binds = false;
        let free = free_vars_exp(fact);
        crate::sst_visitor::map_exp_visitor(e, &mut |e| {
            if let ExpX::Bind(bnd, _) = &e.x {
                if let BndX::Quant(_, binders, _, _) = &bnd.x {
                    binds |= binders.iter().any(|b| free.keys().any(|x| x.0 == b.name.0));
                }
            }
            e.clone()
        });
        if binds {
            return e.clone();
        }
        crate::sst_visitor::map_exp_visitor(e, &mut |e| match &e.x {
            ExpX::Unary(UnaryOp::Not, inner)
                if matches!(&inner.x, ExpX::Const(Constant::Bool(_))) =>
            {
                mk_not(inner)
            }
            ExpX::If(cond, e1, _) if is_bool_const(cond, true) => e1.clone(),
            ExpX::If(cond, _, e2) if is_bool_const(cond, false) => e2.clone(),
            ExpX::If(cond, e1, e2) => match self.key(cond) {
                Some(k) if k == holds => e1.clone(),
                Some(k) if k == fails => e2.clone(),
                _ => e.clone(),
            },
            ExpX::Binary(BinaryOp::And | BinaryOp::Or | BinaryOp::Implies, e1, e2)
                if [e1, e2].iter().any(|x| matches!(&x.x, ExpX::Const(Constant::Bool(_)))) =>
            {
                match &e.x {
                    ExpX::Binary(BinaryOp::And, _, _) => mk_and(e1, e2),
                    ExpX::Binary(BinaryOp::Implies, _, _) => mk_implies(e1, e2),
                    _ => e.clone(),
                }
            }
            ExpX::Const(_) | ExpX::Binary(BinaryOp::And | BinaryOp::Or | BinaryOp::Implies, ..) => {
                e.clone()
            }
            ExpX::Binary(BinaryOp::Eq, e1, e2) if matches!((self.key(e1), self.key(e2)), (Some(k1), Some(k2)) if k1 == k2) => {
                mk_bool(&e.span, true)
            }
            _ if matches!(&*e.typ, TypX::Bool) => match self.key(e) {
                Some(k) if k == holds => mk_bool(&e.span, true),
                Some(k) if k == fails => mk_bool(&e.span, false),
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
        // Nothing runs after an obligation that cannot hold.
        if is_bool_const(e, false) {
            return Ok((e.clone(), mk_bool(&e.span, true)));
        }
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
        self.var_typs.insert(bound.clone(), typ);
        (bound, bound_exp)
    }

    /// Where a variable of `bounds`, or one that stands for a field of its value, is still
    /// used, the precondition must hold for every value of it and the postcondition holds
    /// for some value. A variable that the postcondition determines is first written as its
    /// value in all of it.
    fn quantify_each(
        &mut self,
        span: &Span,
        bounds: Vec<(VarIdent, Typ)>,
        mut pre: Exp,
        mut post: Exp,
    ) -> (Exp, Exp) {
        let mut all: Vec<(VarIdent, Typ)> = Vec::new();
        let mut todo = bounds;
        while let Some((bound, typ)) = todo.pop() {
            todo.extend(self.undetermined_fields.remove(&bound).unwrap_or_default());
            all.push((bound, typ));
        }
        // A reference that is only read for what it points to, now and in the end, is those
        // two values. Any two values are those of some reference, and the precondition is
        // then asked for at least as many cases, and the postcondition says no more.
        for (bound, typ) in std::mem::take(&mut all) {
            let target = match &*typ {
                TypX::MutRef(target) if self.printer.references.borrow().contains(&bound) => {
                    target.clone()
                }
                _ => {
                    all.push((bound, typ));
                    continue;
                }
            };
            let values = [self.fresh_var(span, &target), self.fresh_var(span, &target)];
            let read = |e: &Exp| {
                crate::sst_visitor::map_exp_visitor(e, &mut |e| match &e.x {
                    ExpX::Unary(op, of) if matches!(&of.x, ExpX::Var(x) if *x == bound) => match op
                    {
                        UnaryOp::MutRefCurrent => values[0].1.clone(),
                        UnaryOp::MutRefFuture(_) => values[1].1.clone(),
                        _ => e.clone(),
                    },
                    _ => e.clone(),
                })
            };
            let (new_pre, new_post) = (read(&pre), read(&post));
            let uses = |e: &Exp| free_vars_exp(e).contains_key(&bound);
            if uses(&new_pre) || uses(&new_post) {
                all.push((bound, typ));
            } else {
                (pre, post) = (new_pre, new_post);
                all.extend(values.into_iter().map(|(x, x_exp)| (x, x_exp.typ.clone())));
            }
        }
        // Later variables first, as their values can be in terms of earlier ones.
        all.sort_by_key(|(x, _)| std::cmp::Reverse(fresh_index(x)));
        for _ in 0..all.len() {
            for (bound, _) in all.iter() {
                (pre, post) = self.determine(span, bound, pre, post);
            }
        }
        // A boolean that the postcondition determines in some cases is true or false in
        // the others.
        for (bound, typ) in all.iter() {
            if matches!(&**typ, TypX::Bool) {
                if let Some(without) = self.without_boolean(span, bound, &pre, &post) {
                    (pre, post) = without;
                }
            }
        }
        // Another variable that the postcondition determines in some cases is written as
        // its value in those, and as a new variable in the others.
        let nothing_known = State::default();
        let mut i = 0;
        while i < all.len() && i < 64 {
            let bound = all[i].0.clone();
            i += 1;
            if !free_vars_exp(&post).contains_key(&bound) {
                continue;
            }
            let parts = conjuncts(&post);
            let mut created = Vec::new();
            let value = parts.iter().find_map(|part| {
                let (value, whole) = self.definition_in(span, part, &bound, &mut created, false)?;
                (!whole).then_some(value)
            });
            let Some(value) = value else {
                continue;
            };
            let substs: HashMap<VarIdent, Exp> = HashMap::from([(bound, value)]);
            post = parts.iter().fold(mk_bool(span, true), |acc, part| {
                let part = subst_exp(&HashMap::new(), &substs, part);
                mk_and(&acc, &self.simplify(&nothing_known, &part))
            });
            all.extend(created);
        }
        for (bound, typ) in all.iter() {
            (pre, post) = self.quantify(span, bound, typ, pre, post);
        }
        (pre, post)
    }

    /// Where `bound` is still used, the precondition must hold for every value of it and the
    /// postcondition holds for some value.
    fn quantify(
        &mut self,
        span: &Span,
        bound: &VarIdent,
        typ: &Typ,
        pre: Exp,
        post: Exp,
    ) -> (Exp, Exp) {
        let (pre, _) = self.forall(span, bound, typ, pre, 0);
        // The postcondition is read where the precondition holds.
        let required: Vec<Exp> =
            conjuncts(&pre).into_iter().filter(|c| !matches!(&c.x, ExpX::Bind(..))).collect();
        let used = free_vars_exp(&post).contains_key(bound);
        let (post, quantifiers) = self.exists(span, bound, typ, post, &required, 0);
        (pre, if used && quantifiers == 0 { self.plainly(&post) } else { post })
    }

    /// Whether `e` says what the boolean variable `x` is, in all cases or in some: `x == v`,
    /// `x`, `!x`, or one of those under a condition or in a branch.
    fn determines(e: &Exp, x: &VarIdent) -> bool {
        let is_x = |e: &Exp| matches!(&strip(e).x, ExpX::Var(y) if y == x);
        let uses = |e: &Exp| free_vars_exp(e).contains_key(x);
        match &strip(e).x {
            ExpX::Binary(BinaryOp::Eq, _, _) => as_definition_of(e, x).is_some(),
            ExpX::Var(_) => is_x(e),
            ExpX::Unary(UnaryOp::Not, inner) => is_x(inner),
            ExpX::Binary(BinaryOp::And, e1, e2) => {
                Self::determines(e1, x) || Self::determines(e2, x)
            }
            ExpX::If(cond, e1, e2) => {
                !uses(cond) && (Self::determines(e1, x) || Self::determines(e2, x))
            }
            ExpX::Binary(BinaryOp::Implies, cond, e1) => !uses(cond) && Self::determines(e1, x),
            _ => false,
        }
    }

    /// The precondition and postcondition without the boolean variable `bound`, where the
    /// postcondition says what `bound` is in some cases only: `c ==> bound == v`. A boolean
    /// is true or false, so the precondition for every value of it is the precondition for
    /// both, and the postcondition for some value of it is the postcondition for one of
    /// the two. Neither is weakened or strengthened by this. `None` where it does not apply.
    fn without_boolean(
        &self,
        span: &Span,
        bound: &VarIdent,
        pre: &Exp,
        post: &Exp,
    ) -> Option<(Exp, Exp)> {
        let parts = conjuncts(post);
        if !parts.iter().any(|part| Self::determines(part, bound)) {
            return None;
        }
        let nothing_known = State::default();
        let with = |e: &Exp, value: &Exp| {
            let substs: HashMap<VarIdent, Exp> = HashMap::from([(bound.clone(), value.clone())]);
            self.simplify(&nothing_known, &subst_exp(&HashMap::new(), &substs, e))
        };
        let (yes, no) = (mk_bool(span, true), mk_bool(span, false));
        let all = |parts: &[&Exp]| parts.iter().fold(yes.clone(), |acc, part| mk_and(&acc, part));
        let is_bound = |e: &Exp| matches!(&strip(e).x, ExpX::Var(x) if x == bound);
        let is_ret = |e: &Exp| match (&strip(e).x, &self.ret) {
            (ExpX::Var(x), Some((ret, _))) => x == ret,
            _ => false,
        };
        // If the function returns `bound`, it is written as the result.
        let returned = parts.iter().position(|part| match &strip(part).x {
            ExpX::Binary(BinaryOp::Eq, e1, e2) => {
                (is_ret(e1) && is_bound(e2)) || (is_ret(e2) && is_bound(e1))
            }
            _ => false,
        });
        // The case in which `bound` is known, if a whole conjunct is `c ==> bound == v`.
        let conditional = parts.iter().enumerate().find_map(|(i, part)| match &strip(part).x {
            ExpX::Binary(BinaryOp::Implies, cond, e)
                if !free_vars_exp(cond).contains_key(bound) =>
            {
                let value = match &strip(e).x {
                    ExpX::Var(_) if is_bound(e) => yes.clone(),
                    ExpX::Unary(UnaryOp::Not, inner) if is_bound(inner) => no.clone(),
                    _ => as_definition_of(e, bound)?,
                };
                Some((i, cond.clone(), value))
            }
            _ => None,
        });
        let either = |e: &Exp| mk_or(&with(e, &yes), &with(e, &no));
        let new_post = if let Some(i) = returned {
            let (ret, typ) = self.ret.as_ref().expect("a result");
            let result = SpannedTyped::new(span, typ, ExpX::Var(ret.clone()));
            let rest: Vec<&Exp> =
                parts.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, p)| p).collect();
            with(&all(&rest), &result)
        } else if let Some((i, cond, value)) = conditional {
            let rest: Vec<&Exp> =
                parts.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, p)| p).collect();
            let rest = all(&rest);
            self.mk_if(&nothing_known, &yes, &cond, &with(&rest, &value), &either(&rest))
        } else {
            either(post)
        };
        let new_pre = mk_and(&with(pre, &yes), &with(pre, &no));
        // Not where the two cases make the clauses much longer.
        let size = |e: &Exp| self.key(e).map_or(usize::MAX, |k| k.len());
        let fits = |new: &Exp, old: &Exp| size(new) <= size(old).saturating_mul(4);
        (fits(&new_pre, pre) && fits(&new_post, post)).then_some((new_pre, new_post))
    }

    /// Give back the names of the variables made by `fresh_var` after the `mark`-th one,
    /// which are not used after all.
    fn forget_fresh(&mut self, mark: u64) {
        let unused: Vec<VarIdent> =
            self.var_typs.keys().filter(|x| fresh_index(x) > mark).cloned().collect();
        for x in unused {
            self.used_names.remove(&*x.0);
            self.var_typs.remove(&x);
        }
        self.fresh = mark;
    }

    /// If `e` uses the variable `bound` only as its view, `bound@`: a new variable of the
    /// view's type, and `e` with that variable for the view.
    fn with_view_variable(
        &mut self,
        span: &Span,
        e: &Exp,
        bound: &VarIdent,
    ) -> Option<(VarIdent, Typ, Exp)> {
        let is_view = |e: &Exp| match &e.x {
            ExpX::Call(CallFun::Fun(fun, _), _, args) if args.len() == 1 => {
                matches!(&strip(&args[0]).x, ExpX::Var(x) if x == bound)
                    && crate::ast_util::fun_as_friendly_rust_name(fun) == "vstd::view::View::view"
            }
            _ => false,
        };
        let mut view_typ: Option<Typ> = None;
        crate::sst_visitor::map_exp_visitor(e, &mut |e| {
            if is_view(e) {
                view_typ = Some(e.typ.clone());
            }
            e.clone()
        });
        let (view, view_exp) = self.fresh_var(span, &view_typ?);
        let viewed = crate::sst_visitor::map_exp_visitor(e, &mut |e| {
            if is_view(e) { view_exp.clone() } else { e.clone() }
        });
        (!free_vars_exp(&viewed).contains_key(bound)).then(|| (view, view_exp.typ.clone(), viewed))
    }

    /// For an enum type with few variants whose fields can be read here: each variant as a
    /// value with new variables for its fields.
    fn variant_values(
        &mut self,
        span: &Span,
        typ: &Typ,
    ) -> Option<Vec<(Exp, Vec<(VarIdent, Typ)>)>> {
        if !matches!(&**typ, TypX::Datatype(Dt::Path(_), _, _)) {
            return None;
        }
        let variants = self.variants_of(typ)?;
        let fields: usize = variants.iter().map(|(_, _, fields)| fields.len()).sum();
        if variants.len() < 2 || variants.len() > 4 || fields > 4 {
            return None;
        }
        let mut values = Vec::new();
        for (dt, variant, fields) in variants {
            let mut vars = Vec::new();
            let mut binders = Vec::new();
            for (name, field_typ) in fields {
                let (x, a) = self.fresh_var(span, &field_typ);
                vars.push((x, a.typ.clone()));
                binders.push(Arc::new(air::ast::BinderX { name, a }));
            }
            let ctor = ExpX::Ctor(dt, variant, Arc::new(binders));
            values.push((SpannedTyped::new(span, typ, ctor), vars));
        }
        Some(values)
    }

    /// Whether `e` asks which variant the variable `bound` is, or reads a field of it.
    fn inspects(e: &Exp, bound: &VarIdent) -> bool {
        let mut found = false;
        crate::sst_visitor::map_exp_visitor(e, &mut |e| {
            if let ExpX::UnaryOpr(UnaryOpr::IsVariant { .. } | UnaryOpr::Field(_), inner) = &e.x {
                found |= matches!(&strip(inner).x, ExpX::Var(x) if x == bound);
            }
            e.clone()
        });
        found
    }

    /// Whether `e` reads a field of a constructor of another variant, which says nothing.
    fn reads_other_variant(e: &Exp) -> bool {
        let mut found = false;
        crate::sst_visitor::map_exp_visitor(e, &mut |e| {
            if let ExpX::UnaryOpr(UnaryOpr::Field(opr), inner) = &e.x {
                found |= matches!(&strip(inner).x, ExpX::Ctor(_, v, _) if *v != opr.variant);
            }
            e.clone()
        });
        found
    }

    fn size(&self, e: &Exp) -> usize {
        self.key(e).map_or(usize::MAX, |k| k.len())
    }

    /// `pre` for every value of `bound`, of type `typ`, and how many quantifiers that took.
    /// The quantifier is avoided where `pre` can be written without `bound`; the result is
    /// then equivalent, or stronger where that is said below.
    fn forall(
        &mut self,
        span: &Span,
        bound: &VarIdent,
        typ: &Typ,
        pre: Exp,
        depth: usize,
    ) -> (Exp, usize) {
        let uses = |e: &Exp| free_vars_exp(e).contains_key(bound);
        if !uses(&pre) {
            return (pre, 0);
        }
        // A conjunction holds for every value if each conjunct does.
        let mark = self.fresh;
        let mut without = mk_bool(span, true);
        let mut all_written = depth < 8;
        for clause in conjuncts(&pre) {
            if !all_written {
                break;
            }
            let clause = if uses(&clause) {
                self.forall_clause(span, bound, typ, &clause, depth)
            } else {
                Some(clause)
            };
            match clause {
                Some(clause) => without = mk_and(&without, &clause),
                None => all_written = false,
            }
        }
        if all_written {
            return (without, 0);
        }
        self.forget_fresh(mark);
        (mk_quant(span, air::ast::Quant::Forall, bound, typ, &pre), 1)
    }

    /// The clause `h1 ==> .. ==> needed` of a precondition for every value of `bound`,
    /// written without `bound`; `None` if that needs a quantifier.
    fn forall_clause(
        &mut self,
        span: &Span,
        bound: &VarIdent,
        typ: &Typ,
        clause: &Exp,
        depth: usize,
    ) -> Option<Exp> {
        let uses = |e: &Exp| free_vars_exp(e).contains_key(bound);
        let nothing_known = State::default();
        let mut known: Vec<Exp> = Vec::new();
        let mut needed = clause;
        while let ExpX::Binary(BinaryOp::Implies, h, n) = &strip(needed).x {
            known.extend(conjuncts(h));
            needed = n;
        }
        let mark = self.fresh;
        let with = |this: &Self, value: Exp| {
            let substs: HashMap<VarIdent, Exp> = HashMap::from([(bound.clone(), value)]);
            this.simplify(&nothing_known, &subst_exp(&HashMap::new(), &substs, clause))
        };
        // What is known gives the value of `bound`, in every case: it is written as that
        // value. The last such equation is the one from the latest step: for the final value
        // of a reference that a callee returned, what this function did with it.
        for h in known.iter().rev() {
            let mut created = Vec::new();
            let value = self.definition_in(span, h, bound, &mut created, false);
            if let (Some((value, _)), true) = (value, created.is_empty()) {
                return Some(with(self, value));
            }
            self.forget_fresh(mark);
        }
        // What is known gives the value of `bound` but for some of its fields: those are new
        // variables.
        for h in known.iter() {
            let Some((value, created)) = self.with_field_variables(span, h, bound) else {
                continue;
            };
            let mut written = with(self, value);
            let mut quantifiers = 0;
            for (x, x_typ) in created.iter() {
                let (reduced, n) = self.forall(span, x, x_typ, written, depth + 1);
                written = reduced;
                quantifiers += n;
            }
            if quantifiers == 0 {
                return Some(written);
            }
            self.forget_fresh(mark);
        }
        // What is needed does not depend on `bound`: it is needed whatever is known of
        // `bound`. This is stronger in the corner case where no value of `bound` is as known.
        // Not where what is known of `bound` also says something of another variable that
        // what is needed depends on: that would be lost, and that variable left with any
        // value.
        let needed_vars = free_vars_exp(needed);
        let only_of_bound = |h: &Exp| {
            !uses(h)
                || free_vars_exp(h)
                    .keys()
                    .all(|x| x == bound || self.params.contains(x) || !needed_vars.contains_key(x))
        };
        if !uses(needed) && known.iter().all(only_of_bound) {
            fn without(e: &Exp, bound: &VarIdent) -> Exp {
                match &strip(e).x {
                    ExpX::Binary(BinaryOp::Implies, h, n) => {
                        let kept = conjuncts(h)
                            .iter()
                            .filter(|c| !free_vars_exp(c).contains_key(bound))
                            .fold(mk_bool(&e.span, true), |acc, c| mk_and(&acc, c));
                        mk_implies(&kept, &without(n, bound))
                    }
                    _ => e.clone(),
                }
            }
            return Some(without(clause, bound));
        }
        // `bound` is used only as its view: the clause for every view is at least as strong.
        if let Some((view, view_typ, viewed)) = self.with_view_variable(span, clause, bound) {
            if let (written, 0) = self.forall(span, &view, &view_typ, viewed, depth + 1) {
                return Some(written);
            }
        }
        self.forget_fresh(mark);
        // An enum is one of its variants: the clause for each variant, for all its fields.
        if Self::inspects(clause, bound) {
            if let Some(values) = self.variant_values(span, typ) {
                let mut all = mk_bool(span, true);
                let mut written = true;
                for (value, vars) in values {
                    let substs: HashMap<VarIdent, Exp> = HashMap::from([(bound.clone(), value)]);
                    let case = subst_exp(&HashMap::new(), &substs, clause);
                    let mut case = self.simplify(&nothing_known, &case);
                    for (x, x_typ) in vars.iter() {
                        let (reduced, quantifiers) = self.forall(span, x, x_typ, case, depth + 1);
                        case = reduced;
                        written &= quantifiers == 0;
                    }
                    written &= !Self::reads_other_variant(&case);
                    all = mk_and(&all, &case);
                }
                if written && self.size(&all) <= self.size(clause).saturating_mul(2) {
                    return Some(all);
                }
            }
        }
        self.forget_fresh(mark);
        None
    }

    /// `post` for some value of `bound`, of type `typ`, and how many quantifiers that took.
    /// The quantifier is avoided where `post` can be written without `bound`; the result is
    /// then equivalent, or weaker where that is said below. `required` are conditions that
    /// the precondition makes hold wherever this postcondition is read.
    fn exists(
        &mut self,
        span: &Span,
        bound: &VarIdent,
        typ: &Typ,
        post: Exp,
        required: &[Exp],
        depth: usize,
    ) -> (Exp, usize) {
        let uses = |e: &Exp| free_vars_exp(e).contains_key(bound);
        if !uses(&post) {
            return (post, 0);
        }
        let quantified =
            |post: &Exp| (mk_quant(span, air::ast::Quant::Exists, bound, typ, post), 1);
        if depth >= 8 {
            return quantified(&post);
        }
        let nothing_known = State::default();
        let parts = conjuncts(&post);
        // `post` gives the value of `bound`, or says that the result is `bound`.
        let value = self.named(&parts, bound).or_else(|| {
            parts.iter().enumerate().rev().find_map(|(i, p)| Some((i, as_definition_of(p, bound)?)))
        });
        if let Some((i, value)) = value {
            return (self.with_value(span, &parts, i, bound, value), 0);
        }
        // `post` says that a value without `bound` in it, such as the result or a final
        // value, holds `bound` in a field: `bound` is written as that field.
        let mark = self.fresh;
        let mut in_some_cases = false;
        for part in parts.iter() {
            let mut created = Vec::new();
            let value = self.definition_in(span, part, bound, &mut created, true);
            if let (Some((value, _)), true) = (&value, created.is_empty()) {
                return (self.with_value(span, &parts, usize::MAX, bound, value.clone()), 0);
            }
            in_some_cases |= value.is_some();
            self.forget_fresh(mark);
        }
        // `post` gives the value of `bound` but for some of its fields: those are new
        // variables.
        for part in parts.iter() {
            let Some((value, created)) = self.with_field_variables(span, part, bound) else {
                continue;
            };
            let mut written = self.with_value(span, &parts, usize::MAX, bound, value);
            let mut quantifiers = 0;
            for (x, x_typ) in created.iter() {
                let (reduced, n) = self.exists(span, x, x_typ, written, required, depth + 1);
                written = reduced;
                quantifiers += n;
            }
            if quantifiers == 0 {
                return (written, 0);
            }
            self.forget_fresh(mark);
        }
        // What `post` says of `bound` relates it to the function's inputs only: leaving that
        // out is weaker, and loses nothing about the result or a final value.
        let about_inputs = |e: &Exp| {
            let mut later = false;
            crate::sst_visitor::map_exp_visitor(e, &mut |e| {
                later |= matches!(&e.x, ExpX::Unary(UnaryOp::MutRefFuture(_), _));
                e.clone()
            });
            !later && free_vars_exp(e).keys().all(|x| x == bound || self.params.contains(x))
        };
        if parts.iter().all(|p| !uses(p) || about_inputs(p)) {
            let rest = parts
                .iter()
                .filter(|p| !uses(p))
                .fold(mk_bool(span, true), |acc, p| mk_and(&acc, p));
            return (rest, 0);
        }
        // `bound` is used only as its view: `post` for some view is at most as strong.
        if let Some((view, view_typ, viewed)) = self.with_view_variable(span, &post, bound) {
            if let (written, 0) = self.exists(span, &view, &view_typ, viewed, required, depth + 1) {
                return (written, 0);
            }
        }
        self.forget_fresh(mark);
        // An enum is one of its variants: `post` for one of the variants, for some fields.
        let values =
            if Self::inspects(&post, bound) { self.variant_values(span, typ) } else { None };
        if let Some(values) = values {
            let mut cases: Vec<Exp> = Vec::new();
            let mut written = true;
            for (value, vars) in values {
                let substs: HashMap<VarIdent, Exp> = HashMap::from([(bound.clone(), value)]);
                let mut case = parts.iter().fold(mk_bool(span, true), |acc, part| {
                    let part = subst_exp(&HashMap::new(), &substs, part);
                    mk_and(&acc, &self.simplify(&nothing_known, &part))
                });
                for fact in required.iter() {
                    case = self.assuming(fact, &case);
                }
                for (x, x_typ) in vars.iter() {
                    let (reduced, n) = self.exists(span, x, x_typ, case, required, depth + 1);
                    case = reduced;
                    written &= n == 0;
                }
                for fact in required.iter() {
                    case = self.assuming(fact, &case);
                }
                written &= !Self::reads_other_variant(&case);
                if !is_bool_const(&case, false) {
                    cases.push(case);
                }
            }
            let either = self.one_of(span, cases);
            if written && self.size(&either) <= self.size(&post).saturating_mul(2) {
                return (either, 0);
            }
        }
        self.forget_fresh(mark);
        // `post` gives the value of `bound`, or a field that holds it, in some cases. In the
        // other cases `bound` is a new variable.
        if in_some_cases {
            let mut created = Vec::new();
            let value = parts
                .iter()
                .find_map(|part| self.definition_in(span, part, bound, &mut created, true))
                .expect("a value in some cases");
            let mut written = self.with_value(span, &parts, usize::MAX, bound, value.0);
            let mut quantifiers = 0;
            for (x, x_typ) in created {
                let (reduced, n) = self.exists(span, &x, &x_typ, written, required, depth + 1);
                written = reduced;
                quantifiers += n;
            }
            if quantifiers == 0 {
                return (written, 0);
            }
            self.forget_fresh(mark);
        }
        quantified(&post)
    }

    /// That one of `cases` holds. Two cases that differ on a condition are written as a
    /// conditional on it.
    fn one_of(&self, span: &Span, cases: Vec<Exp>) -> Exp {
        if let [case1, case2] = &cases[..] {
            let (parts1, parts2) = (conjuncts(case1), conjuncts(case2));
            let all = |parts: &[Exp], except: usize| {
                parts
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != except)
                    .fold(mk_bool(span, true), |acc, (_, p)| mk_and(&acc, p))
            };
            for (i, c1) in parts1.iter().enumerate() {
                let Some(not_c1) = self.key(&mk_not(c1)) else {
                    continue;
                };
                let Some(j) = parts2.iter().position(|c2| self.key(c2).as_ref() == Some(&not_c1))
                else {
                    continue;
                };
                let (rest1, rest2) = (all(&parts1, i), all(&parts2, j));
                // The condition is the one that is not a negation.
                return if matches!(&strip(c1).x, ExpX::Unary(UnaryOp::Not, _)) {
                    self.merge_posts(&parts2[j], &rest2, &rest1)
                } else {
                    self.merge_posts(c1, &rest1, &rest2)
                };
            }
        }
        cases.iter().fold(mk_bool(span, false), |acc, case| mk_or(&acc, case))
    }

    fn is_ret(&self, e: &Exp) -> bool {
        match (&strip(e).x, &self.ret) {
            (ExpX::Var(x), Some((ret, _))) => x == ret,
            _ => false,
        }
    }

    /// If one of the conjuncts `parts` of the postcondition says that the result, or a
    /// parameter's `*final(x)`, is `bound`: its index, and the result or `*final(x)`.
    /// `bound` is then written as that: `exists|b| ret == b && p(b)` is `p(ret)`.
    fn named(&self, parts: &[Exp], bound: &VarIdent) -> Option<(usize, Exp)> {
        let is_bound = |e: &Exp| matches!(&strip(e).x, ExpX::Var(x) if x == bound);
        let is_name = |e: &Exp| {
            matches!(&strip(e).x, ExpX::Unary(UnaryOp::MutRefFuture(_), _)) || self.is_ret(e)
        };
        parts.iter().enumerate().find_map(|(i, part)| match &strip(part).x {
            ExpX::Binary(BinaryOp::Eq, e1, e2) if is_name(e1) && is_bound(e2) => {
                Some((i, e1.clone()))
            }
            ExpX::Binary(BinaryOp::Eq, e1, e2) if is_name(e2) && is_bound(e1) => {
                Some((i, e2.clone()))
            }
            _ => None,
        })
    }

    /// `parts` without the conjunct at `i`, with `value` written for `bound`.
    fn with_value(
        &self,
        span: &Span,
        parts: &[Exp],
        i: usize,
        bound: &VarIdent,
        value: Exp,
    ) -> Exp {
        let substs: HashMap<VarIdent, Exp> = HashMap::from([(bound.clone(), value)]);
        let mut rest = mk_bool(span, true);
        // Simplified again: the value can decide conditions.
        let nothing_known = State::default();
        for (j, part) in parts.iter().enumerate() {
            if j != i {
                let part = subst_exp(&HashMap::new(), &substs, part);
                rest = mk_and(&rest, &self.simplify(&nothing_known, &part));
            }
        }
        rest
    }

    /// Where the postcondition gives the value of `bound`, `bound` is written as that value
    /// in the rest of it; a precondition that does not depend on `bound` loses its guard.
    fn determine(&self, span: &Span, bound: &VarIdent, pre: Exp, post: Exp) -> (Exp, Exp) {
        let uses = |e: &Exp| free_vars_exp(e).contains_key(bound);
        let parts = conjuncts(&post);
        let is_final = |e: &Exp| matches!(&strip(e).x, ExpX::Unary(UnaryOp::MutRefFuture(_), _));
        let named = self.named(&parts, bound);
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
        let is_ret = |e: &Exp| self.is_ret(e);
        let named = named.or_else(|| {
            parts.iter().find_map(|part| match &strip(part).x {
                ExpX::Binary(BinaryOp::Eq, e1, e2) if is_final(e1) || is_ret(e1) => {
                    field_holding(e1, e2, bound).map(|field| (usize::MAX, field))
                }
                _ => None,
            })
        });
        // Otherwise, the value can be given under a quantifier, in terms of its variables:
        // `exists|b| exists|y| b == v(y) && p(b, y)` is `exists|y| p(v(y), y)`.
        let inside = || {
            let mut using = parts.iter().enumerate().filter(|(_, part)| uses(part));
            let (i, part) = using.next().filter(|_| using.next().is_none())?;
            let ExpX::Bind(bnd, body) = &strip(part).x else {
                return None;
            };
            let is_exists =
                matches!(&bnd.x, BndX::Quant(quant, ..) if quant.quant == air::ast::Quant::Exists);
            let (_, new_body) = self.determine(span, bound, mk_bool(span, true), body.clone());
            let changed = is_exists && !free_vars_exp(&new_body).contains_key(bound);
            let part = part.new_x(ExpX::Bind(bnd.clone(), new_body));
            changed.then(|| {
                let mut parts = parts.clone();
                parts[i] = part;
                parts.iter().fold(mk_bool(span, true), |acc, part| mk_and(&acc, part))
            })
        };
        let post = match named {
            Some((i, target)) => self.with_value(span, &parts, i, bound, target),
            None => inside().unwrap_or(post),
        };
        // A precondition that does not depend on `bound` is required whatever is known of it:
        // `forall|b| known(b) ==> needed` becomes `needed`. This is not always the weakest
        // precondition. It is stronger in the corner case where no `b` satisfies `known(b)`,
        // in which the quantified form holds trivially; it is never weaker.
        let pre = match &strip(&pre).x {
            ExpX::Binary(BinaryOp::Implies, _, needed) if !uses(needed) => needed.clone(),
            _ => pre,
        };
        (pre, post)
    }

    /// Whether a value of type `typ` can hold a mutable reference that the analysis can
    /// reach: the type is one, or is a struct, enum or tuple with one in a field.
    fn holds_reference(&self, typ: &Typ) -> bool {
        fn go(this: &Engine, typ: &Typ, seen: &mut Vec<Dt>) -> bool {
            match &**typ {
                TypX::MutRef(_) => true,
                TypX::Decorate(_, _, inner) => go(this, inner, seen),
                TypX::Primitive(_, args) => args.iter().any(|a| go(this, a, seen)),
                TypX::Datatype(dt, args, _) => {
                    if args.iter().any(|a| go(this, a, seen)) {
                        return true;
                    }
                    let Some(datatype) = this.transparent(dt) else {
                        return false;
                    };
                    if seen.contains(dt) {
                        return false;
                    }
                    seen.push(dt.clone());
                    let found = datatype
                        .x
                        .variants
                        .iter()
                        .any(|v| v.fields.iter().any(|f| go(this, &f.a.0, seen)));
                    seen.pop();
                    found
                }
                _ => false,
            }
        }
        go(self, typ, &mut Vec::new())
    }

    /// The declaration of `dt`, if its fields can be read in the module being analysed.
    fn transparent(&self, dt: &Dt) -> Option<&crate::ast::Datatype> {
        let datatype = self.ctx.datatype_map.get(dt)?;
        let module = &self.ctx.module.x.path;
        crate::ast_util::is_transparent_to(&datatype.x.transparency, module).then_some(datatype)
    }

    /// The fields of each variant of the type `typ`, with their types: for a struct, enum or
    /// tuple whose fields can be read here.
    fn variants_of(&self, typ: &Typ) -> Option<Vec<(Dt, Ident, Vec<(Ident, Typ)>)>> {
        let TypX::Datatype(dt, args, _) = &**typ else {
            return None;
        };
        match dt {
            Dt::Tuple(n) => {
                let fields = args
                    .iter()
                    .enumerate()
                    .map(|(i, t)| (crate::def::positional_field_ident(i), t.clone()))
                    .collect();
                Some(vec![(dt.clone(), crate::def::prefix_tuple_variant(*n), fields)])
            }
            Dt::Path(_) => {
                let datatype = self.transparent(dt)?;
                let field_typ = |t: &Typ| {
                    crate::sst_util::subst_typ_for_datatype(&datatype.x.typ_params, args, t)
                };
                Some(
                    datatype
                        .x
                        .variants
                        .iter()
                        .map(|v| {
                            let fields = v
                                .fields
                                .iter()
                                .map(|f| (f.name.clone(), field_typ(&f.a.0)))
                                .collect();
                            (dt.clone(), v.name.clone(), fields)
                        })
                        .collect(),
                )
            }
        }
    }

    fn field_of(
        &self,
        st: &State,
        e: &Exp,
        dt: &Dt,
        variant: &Ident,
        field: &Ident,
        typ: &Typ,
    ) -> Exp {
        let opr = crate::ast::FieldOpr {
            datatype: dt.clone(),
            variant: variant.clone(),
            field: field.clone(),
            get_variant: false,
            check: crate::ast::VariantCheck::None,
        };
        let read = SpannedTyped::new(&e.span, typ, ExpX::UnaryOpr(UnaryOpr::Field(opr), e.clone()));
        self.simplify(st, &read)
    }

    fn deref_of(&self, st: &State, e: &Exp, op: UnaryOp) -> Exp {
        let typ = target_typ(&e.typ).unwrap_or_else(|| e.typ.clone());
        self.simplify(st, &mk_unary(&e.span, &typ, op, e))
    }

    /// An undetermined value of type `typ`. Where the type holds a mutable reference, the
    /// value is spelled out down to the reference, with a variable for each part, so that
    /// what is learned about a part determines that part: a reference is its two values, a
    /// struct is its fields, and an enum is one of its variants as new boolean variables
    /// say. The variables are added to `out`, with whether they stand for a final value.
    fn undetermined(
        &mut self,
        span: &Span,
        typ: &Typ,
        future: bool,
        depth: usize,
        out: &mut Vec<(VarIdent, Typ, bool)>,
    ) -> Result<Exp, String> {
        if !self.holds_reference(typ) {
            let (bound, bound_exp) = self.fresh_var(span, typ);
            out.push((bound, bound_exp.typ.clone(), future));
            return Ok(bound_exp);
        }
        if depth > 4 {
            return Err(OPAQUE_REFERENCE.to_string());
        }
        match &**typ {
            TypX::MutRef(target) => {
                let current = self.undetermined(span, target, future, depth + 1, out)?;
                let end = self.undetermined(span, target, true, depth + 1, out)?;
                Ok(mk_ref(span, typ, &current, &end))
            }
            TypX::Decorate(_, _, inner) => {
                let value = self.undetermined(span, inner, future, depth + 1, out)?;
                Ok(SpannedTyped::new(span, typ, value.x.clone()))
            }
            _ => {
                let Some(variants) = self.variants_of(typ) else {
                    return Err(OPAQUE_REFERENCE.to_string());
                };
                let mut value: Option<Exp> = None;
                for (dt, variant, fields) in variants.into_iter().rev() {
                    let mut binders = Vec::new();
                    for (name, field_typ) in fields {
                        let a = self.undetermined(span, &field_typ, future, depth + 1, out)?;
                        binders.push(Arc::new(air::ast::BinderX { name, a }));
                    }
                    let ctor =
                        SpannedTyped::new(span, typ, ExpX::Ctor(dt, variant, Arc::new(binders)));
                    value = Some(match value {
                        None => ctor,
                        Some(rest) => {
                            let (bound, cond) = self.fresh_var(span, &bool_typ());
                            out.push((bound, bool_typ(), future));
                            SpannedTyped::new(span, typ, ExpX::If(cond, ctor, rest))
                        }
                    });
                }
                value.ok_or_else(|| OPAQUE_REFERENCE.to_string())
            }
        }
    }

    /// What it means that the borrows of the mutable references in `value`, of type `typ`,
    /// have ended: each such reference's final value is its current one. Adds to `out`, for
    /// each reference, the condition under which `value` holds it, its final value and its
    /// current value.
    fn resolutions(
        &self,
        st: &State,
        typ: &Typ,
        value: &Exp,
        cond: &Exp,
        out: &mut Vec<(Exp, Exp, Exp)>,
    ) -> Result<(), String> {
        if !self.holds_reference(typ) {
            return Ok(());
        }
        match &**typ {
            TypX::MutRef(_) => {
                let current = self.deref_of(st, value, UnaryOp::MutRefCurrent);
                let future = self.deref_of(st, value, FINAL);
                out.push((cond.clone(), future, current));
                Ok(())
            }
            TypX::Decorate(crate::ast::TypDecoration::Box, _, inner) => {
                self.resolutions(st, inner, value, cond, out)
            }
            // What is behind a shared reference is not this value's to end.
            TypX::Decorate(..) => Ok(()),
            _ => {
                let Some(variants) = self.variants_of(typ) else {
                    return Err(OPAQUE_REFERENCE.to_string());
                };
                let single = variants.len() == 1;
                for (dt, variant, fields) in variants {
                    let cond = if single {
                        cond.clone()
                    } else {
                        let is =
                            UnaryOpr::IsVariant { datatype: dt.clone(), variant: variant.clone() };
                        let is = SpannedTyped::new(
                            &value.span,
                            &bool_typ(),
                            ExpX::UnaryOpr(is, value.clone()),
                        );
                        let is = self.simplify(st, &is);
                        let known = |e: &Exp| self.key(e).is_some_and(|k| st.facts.contains(&k));
                        if is_bool_const(&is, false) || known(&mk_not(&is)) {
                            continue;
                        }
                        if known(&is) { cond.clone() } else { mk_and(cond, &is) }
                    };
                    for (name, field_typ) in fields {
                        let field = self.field_of(st, value, &dt, &variant, &name, &field_typ);
                        self.resolutions(st, &field_typ, &field, &cond, out)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// `target == value` as conditions that can be written. A value that holds a mutable
    /// reference is not one expression in source, so the equation is stated part by part:
    /// what the reference points to now, what it points to at the end, and each field.
    fn split_eq(&self, st: &State, target: &Exp, value: &Exp) -> Vec<Exp> {
        let whole = || {
            // The final value of a part of the result is what the caller leaves there, so
            // it reads as the right-hand side: `*final(x) == *final(ret)`.
            let of_result = match (&strip(target).x, &self.ret) {
                (ExpX::Unary(UnaryOp::MutRefFuture(_), inner), Some((ret, _))) => {
                    free_vars_exp(inner).contains_key(ret)
                }
                _ => false,
            };
            if of_result {
                vec![mk_binary(&value.span, BinaryOp::Eq, value, target)]
            } else {
                vec![mk_binary(&value.span, BinaryOp::Eq, target, value)]
            }
        };
        if !self.holds_reference(&value.typ) {
            return whole();
        }
        if let Some((current, future)) = as_ref(value) {
            let mut parts =
                self.split_eq(st, &self.deref_of(st, target, UnaryOp::MutRefCurrent), &current);
            parts.extend(self.split_eq(st, &self.deref_of(st, target, FINAL), &future));
            return parts;
        }
        match &strip(value).x {
            ExpX::Ctor(dt, variant, binders) => {
                let mut parts = Vec::new();
                let single = match dt {
                    Dt::Tuple(_) => true,
                    Dt::Path(_) => {
                        self.ctx.datatype_map.get(dt).is_some_and(|d| d.x.variants.len() == 1)
                    }
                };
                if !single {
                    let is = UnaryOpr::IsVariant { datatype: dt.clone(), variant: variant.clone() };
                    parts.push(SpannedTyped::new(
                        &value.span,
                        &bool_typ(),
                        ExpX::UnaryOpr(is, target.clone()),
                    ));
                }
                for b in binders.iter() {
                    let field = self.field_of(st, target, dt, variant, &b.name, &b.a.typ);
                    parts.extend(self.split_eq(st, &field, &b.a));
                }
                parts
            }
            ExpX::If(cond, e1, e2) => {
                let all = |parts: Vec<Exp>| {
                    parts.iter().fold(mk_bool(&value.span, true), |acc, part| mk_and(&acc, part))
                };
                let e1 = all(self.split_eq(st, target, e1));
                let e2 = all(self.split_eq(st, target, e2));
                let like = mk_bool(&value.span, true);
                vec![self.mk_if(st, &like, cond, &e1, &e2)]
            }
            _ => whole(),
        }
    }

    /// If the assumption `e` is that the variable `x` is a mutable reference, and `x` is
    /// new: `x` and its type. This is how a `&mut` borrow starts.
    fn new_reference(&self, st: &State, e: &Exp) -> Option<(VarIdent, Typ)> {
        let ExpX::UnaryOpr(UnaryOpr::HasType(typ), inner) = &strip(e).x else {
            return None;
        };
        let (TypX::MutRef(_), ExpX::Var(x)) = (&**typ, &strip(inner).x) else {
            return None;
        };
        (!st.store.contains_key(x) && !self.params.contains(x)).then(|| (x.clone(), typ.clone()))
    }

    /// If the assumption `e` says what a new reference points to: the reference and the
    /// value.
    fn points_to(st: &State, e: &Exp) -> Option<(VarIdent, Exp)> {
        let ExpX::Binary(BinaryOp::Eq, e1, e2) = &strip(e).x else {
            return None;
        };
        let ExpX::Unary(UnaryOp::MutRefCurrent, inner) = &strip(e1).x else {
            return None;
        };
        let ExpX::Var(x) = &strip(inner).x else {
            return None;
        };
        // A new reference points to itself until this assumption.
        let (current, _) = as_ref(st.store.get(x)?)?;
        match &strip(&current).x {
            ExpX::Unary(UnaryOp::MutRefCurrent, of) => {
                matches!(&strip(of).x, ExpX::Var(y) if y == x).then(|| (x.clone(), e2.clone()))
            }
            _ => None,
        }
    }

    /// If the assumption `e` is that the borrows in a value have ended: the condition under
    /// which that is said, the value's type and the value.
    fn resolved(e: &Exp) -> Option<(Option<Exp>, Typ, Exp)> {
        match &strip(e).x {
            ExpX::UnaryOpr(UnaryOpr::HasResolved(typ), inner) => {
                Some((None, typ.clone(), inner.clone()))
            }
            ExpX::Binary(BinaryOp::Implies, cond, e) => match &strip(e).x {
                ExpX::UnaryOpr(UnaryOpr::HasResolved(typ), inner) => {
                    Some((Some(cond.clone()), typ.clone(), inner.clone()))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// If `e` determines the variable `x`, wholly or in some cases: its value. A case that
    /// `e` leaves open is a new variable in the value. Also whether `e` says nothing else.
    /// With `held`, `e` also determines `x` where it says that a value without `x` in it is a
    /// struct or enum variant with `x` in a field: `x` is then that field of the value.
    fn definition_in(
        &mut self,
        span: &Span,
        e: &Exp,
        x: &VarIdent,
        created: &mut Vec<(VarIdent, Typ)>,
        held: bool,
    ) -> Option<(Exp, bool)> {
        let is_x = |e: &Exp| matches!(&strip(e).x, ExpX::Var(y) if y == x);
        let uses = |e: &Exp| free_vars_exp(e).contains_key(x);
        match &strip(e).x {
            ExpX::Binary(BinaryOp::Eq, _, _) => {
                if let Some(value) = as_definition_of(e, x) {
                    return Some((value, true));
                }
                let ExpX::Binary(BinaryOp::Eq, e1, e2) = &strip(e).x else {
                    return None;
                };
                let (target, value) = if !uses(e1) { (e1, e2) } else { (e2, e1) };
                if !held || uses(target) {
                    return None;
                }
                self.held_in(span, target, value, x, created).map(|value| (value, false))
            }
            ExpX::Var(_) if is_x(e) => Some((mk_bool(span, true), true)),
            ExpX::Unary(UnaryOp::Not, inner) if is_x(inner) => Some((mk_bool(span, false), true)),
            ExpX::Binary(BinaryOp::And, e1, e2) => {
                let found = match self.definition_in(span, e1, x, created, held) {
                    Some(found) => Some(found),
                    None => self.definition_in(span, e2, x, created, held),
                };
                found.map(|(value, _)| (value, false))
            }
            ExpX::If(cond, e1, e2) if !uses(cond) => {
                let value1 = self.definition_in(span, e1, x, created, held).map(|(value, _)| value);
                let value2 = self.definition_in(span, e2, x, created, held).map(|(value, _)| value);
                Some((self.either_value(span, cond, value1, value2, created)?, false))
            }
            ExpX::Binary(BinaryOp::Implies, cond, e1) if !uses(cond) => {
                let (value, _) = self.definition_in(span, e1, x, created, held)?;
                let (bound, other) = self.fresh_var(span, &value.typ);
                created.push((bound, other.typ.clone()));
                let x = ExpX::If(cond.clone(), value.clone(), other);
                Some((SpannedTyped::new(span, &value.typ, x), false))
            }
            _ => None,
        }
    }

    /// The value that is `value1` where `cond` holds and `value2` where it does not. One that
    /// is not known is a new variable, added to `created`. `None` if neither is known.
    fn either_value(
        &mut self,
        span: &Span,
        cond: &Exp,
        value1: Option<Exp>,
        value2: Option<Exp>,
        created: &mut Vec<(VarIdent, Typ)>,
    ) -> Option<Exp> {
        let (value1, value2) = match (value1, value2) {
            (None, None) => return None,
            (Some(value1), Some(value2)) => {
                if matches!((self.key(&value1), self.key(&value2)), (Some(k1), Some(k2)) if k1 == k2)
                {
                    return Some(value1);
                }
                (value1, value2)
            }
            (Some(value), None) => {
                let (bound, other) = self.fresh_var(span, &value.typ);
                created.push((bound, other.typ.clone()));
                (value, other)
            }
            (None, Some(value)) => {
                let (bound, other) = self.fresh_var(span, &value.typ);
                created.push((bound, other.typ.clone()));
                (other, value)
            }
        };
        let x = ExpX::If(cond.clone(), value1.clone(), value2);
        Some(SpannedTyped::new(span, &value1.typ, x))
    }

    /// If `value`, which `target` is equal to, is the variable `x` or a constructor with `x`
    /// in a field, in all cases or in some: `x` as `target` or that field of it.
    fn held_in(
        &mut self,
        span: &Span,
        target: &Exp,
        value: &Exp,
        x: &VarIdent,
        created: &mut Vec<(VarIdent, Typ)>,
    ) -> Option<Exp> {
        match &strip(value).x {
            ExpX::Var(y) if y == x => Some(target.clone()),
            ExpX::Ctor(dt, variant, binders) if **variant != REFERENCE => {
                binders.iter().filter(|b| free_vars_exp(&b.a).contains_key(x)).find_map(|b| {
                    let opr = crate::ast::FieldOpr {
                        datatype: dt.clone(),
                        variant: variant.clone(),
                        field: b.name.clone(),
                        get_variant: false,
                        check: crate::ast::VariantCheck::None,
                    };
                    let read = ExpX::UnaryOpr(UnaryOpr::Field(opr), target.clone());
                    let read = SpannedTyped::new(&target.span, &b.a.typ, read);
                    self.held_in(span, &read, &b.a, x, created)
                })
            }
            ExpX::If(cond, e1, e2) if !free_vars_exp(cond).contains_key(x) => {
                let value1 = self.held_in(span, target, e1, x, created);
                let value2 = self.held_in(span, target, e2, x, created);
                self.either_value(span, cond, value1, value2, created)
            }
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
        let (value, created) = self.with_field_variables(span, e, x)?;
        for (bound, _) in created.iter() {
            st.pending.insert(bound.clone());
        }
        self.undetermined_fields.entry(x.clone()).or_default().extend(created);
        Some(value)
    }

    /// If `e` is `x == value` where `value` reads `x` itself only as a field `x.field`, or as
    /// an element `x[i]` of a sequence: `value` with a new variable for each such field or
    /// element, and those variables.
    fn with_field_variables(
        &mut self,
        span: &Span,
        e: &Exp,
        x: &VarIdent,
    ) -> Option<(Exp, Vec<(VarIdent, Typ)>)> {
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
        let mark = self.fresh;
        // field name, or printed index -> the variable that stands for that part of `x`
        let mut parts: Vec<(String, Exp)> = Vec::new();
        let mut created: Vec<(VarIdent, Typ)> = Vec::new();
        let value = crate::sst_visitor::map_exp_visitor(value, &mut |e| {
            let part = match &e.x {
                ExpX::UnaryOpr(UnaryOpr::Field(opr), inner) if is_x(inner) => {
                    Some(format!(".{}", opr.field))
                }
                ExpX::Call(CallFun::Fun(fun, _), _, args)
                    if args.len() == 2
                        && is_x(&args[0])
                        && crate::ast_util::fun_as_friendly_rust_name(fun)
                            == "vstd::seq::Seq::index" =>
                {
                    self.key(&args[1]).map(|index| format!("[{}]", index))
                }
                _ => None,
            };
            let Some(part) = part else {
                return e.clone();
            };
            if let Some((_, var)) = parts.iter().find(|(p, _)| *p == part) {
                return var.clone();
            }
            let (bound, bound_exp) = self.fresh_var(span, &e.typ);
            created.push((bound, bound_exp.typ.clone()));
            parts.push((part, bound_exp.clone()));
            bound_exp
        });
        if created.is_empty() || free_vars_exp(&value).contains_key(x) {
            self.forget_fresh(mark);
            return None;
        }
        Some((value, created))
    }

    /// The final value that `x` stood for is `value`.
    fn define(st: &mut State, x: &VarIdent, value: &Exp) {
        let substs: HashMap<VarIdent, Exp> = HashMap::from([(x.clone(), value.clone())]);
        for e in st.store.values_mut() {
            *e = subst_exp(&HashMap::new(), &substs, e);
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
            // `*place = value`: the reference in `place` now points to `value`.
            ExpX::Unary(UnaryOp::MutRefCurrent, inner) => {
                let old = self.eval(st, &place_value(inner))?;
                let future = self.deref_of(st, &old, FINAL);
                self.write(st, inner, mk_ref(&place.span, &old.typ, &value, &future))
            }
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
            // `place[index] = value`: the array or slice with that element replaced, which
            // vstd has a function for.
            ExpX::Binary(BinaryOp::Index(..), inner, index) => {
                use crate::ast::{Primitive, TypDecoration};
                let old = self.eval(st, &place_value(inner))?;
                let index = self.eval(st, &place_value(index))?;
                let container = undecorate_typ(&old.typ);
                let (fun, typs, typ) = match &*container {
                    TypX::Primitive(Primitive::Array, typs) => {
                        (crate::def::fn_array_update(), typs, container.clone())
                    }
                    // The function takes a slice by reference and gives one back.
                    TypX::Primitive(Primitive::Slice, typs) => (
                        crate::def::fn_slice_update(),
                        typs,
                        Arc::new(TypX::Decorate(TypDecoration::Ref, None, container.clone())),
                    ),
                    _ => return unsupported(),
                };
                let args = Arc::new(vec![old, index, value]);
                let updated = ExpX::Call(CallFun::Fun(fun, None), typs.clone(), args);
                self.write(st, inner, SpannedTyped::new(&place.span, &typ, updated))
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
                    // `&mut place`: a reference whose final value is not known yet.
                    if let Some((reference, typ)) = self.new_reference(&st, e) {
                        let target = target_typ(&typ).expect("a reference type");
                        let mut created = Vec::new();
                        let future =
                            self.undetermined(&stm.span, &target, true, 0, &mut created)?;
                        let var = SpannedTyped::new(&stm.span, &typ, ExpX::Var(reference.clone()));
                        let itself = mk_unary(&stm.span, &target, UnaryOp::MutRefCurrent, &var);
                        st.store.insert(reference, mk_ref(&stm.span, &typ, &itself, &future));
                        st.pending.extend(created.iter().map(|(x, _, _)| x.clone()));
                        let (pre, post) = self.run(work, st)?;
                        let created = created.into_iter().map(|(x, typ, _)| (x, typ)).collect();
                        return Ok(self.quantify_each(&stm.span, created, pre, post));
                    }
                    // The new reference points to the borrowed place's value.
                    if let Some((reference, value)) = Self::points_to(&st, e) {
                        let value = self.eval(&st, &value)?;
                        let (_, future) = as_ref(&st.store[&reference]).expect("a reference");
                        let typ = st.store[&reference].typ.clone();
                        st.store.insert(reference, mk_ref(&stm.span, &typ, &value, &future));
                        continue;
                    }
                    // Borrows end: the final value of each reference is its current one.
                    if let Some((cond, typ, value)) = Self::resolved(e) {
                        let known = |e: &Exp| self.key(e).is_some_and(|k| st.facts.contains(&k));
                        let cond = match cond {
                            Some(cond) => self.eval(&st, &cond)?,
                            None => mk_bool(&stm.span, true),
                        };
                        // Said of a variant that the value is known not to be here.
                        if is_bool_const(&cond, false) || known(&mk_not(&cond)) {
                            continue;
                        }
                        let cond = if known(&cond) { mk_bool(&stm.span, true) } else { cond };
                        let value = self.eval(&st, &value)?;
                        let mut ended = Vec::new();
                        self.resolutions(&st, &typ, &value, &cond, &mut ended)?;
                        let mut post_here = mk_bool(&stm.span, true);
                        let mut pre_here = mk_bool(&stm.span, true);
                        let mut defined: HashMap<VarIdent, Exp> = HashMap::new();
                        for (cond, future, current) in ended {
                            let now = |e: &Exp| subst_exp(&HashMap::new(), &defined, e);
                            let (cond, future, current) = (now(&cond), now(&future), now(&current));
                            let same = match (self.key(&future), self.key(&current)) {
                                (Some(k1), Some(k2)) => k1 == k2,
                                _ => false,
                            };
                            if same {
                                continue;
                            }
                            match &strip(&future).x {
                                ExpX::Var(x)
                                    if st.pending.contains(x) && is_bool_const(&cond, true) =>
                                {
                                    Self::define(&mut st, x, &current);
                                    defined.insert(x.clone(), current.clone());
                                    // Kept for what was computed with the variable so far.
                                    let fact =
                                        mk_binary(&stm.span, BinaryOp::Eq, &future, &current);
                                    post_here = mk_and(&post_here, &fact);
                                    pre_here = mk_and(&pre_here, &fact);
                                }
                                ExpX::Var(x) if !st.pending.contains(x) => {}
                                // A parameter's, or one known only in some cases: this is
                                // what the function leaves there.
                                _ => {
                                    for part in self.split_eq(&st, &future, &current) {
                                        post_here = mk_and(&post_here, &mk_implies(&cond, &part));
                                    }
                                }
                            }
                        }
                        let (pre, post) = self.run(work, st)?;
                        return Ok((mk_implies(&pre_here, &pre), mk_and(&post_here, &post)));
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
                        // A result that holds a mutable reference is given part by part;
                        // what depends on a reference's final value is stated with
                        // `*final(ret)`.
                        (Some((x, typ)), Some(e)) => {
                            let value = self.eval(&st, e)?;
                            let var = SpannedTyped::new(&stm.span, typ, ExpX::Var(x.clone()));
                            self.split_eq(&st, &var, &value)
                                .iter()
                                .fold(t.clone(), |acc, part| mk_and(&acc, part))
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
                    // A branch that the precondition excludes says nothing of the result.
                    let post = if is_bool_const(&pre2, false) {
                        post1
                    } else if is_bool_const(&pre1, false) {
                        post2
                    } else {
                        self.merge_posts(&cond, &post1, &post2)
                    };
                    return Ok((pre, post));
                }
                StmX::Call {
                    fun: CallTarget::Fun(fun),
                    resolved_method,
                    is_trait_default,
                    typ_args,
                    args,
                    split: None,
                    dest,
                    body: None,
                    ..
                } => {
                    let default = *is_trait_default == Some(true);
                    return self.call(
                        work,
                        st,
                        &stm.span,
                        fun,
                        resolved_method,
                        default,
                        typ_args,
                        args,
                        dest,
                    );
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
        // The result or a part of it, or a final value: `ret`, `*ret`, `ret.field`,
        // `*final(x)`, `*final(x.field)`.
        let is_target = |e: &Exp| {
            let mut e = strip(e);
            let mut is_final = false;
            loop {
                match &e.x {
                    ExpX::Unary(UnaryOp::MutRefFuture(_), inner) => {
                        is_final = true;
                        e = strip(inner);
                    }
                    ExpX::Unary(UnaryOp::MutRefCurrent, inner)
                    | ExpX::UnaryOpr(UnaryOpr::Field(_), inner) => e = strip(inner),
                    ExpX::VarAt(..) => return is_final,
                    ExpX::Var(x) => return is_ret(e) || (is_final && self.params.contains(x)),
                    _ => return false,
                }
            }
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
        } else if is_bool_const(&rest2, true) {
            mk_implies(cond, &rest1)
        } else if is_bool_const(&rest1, true) {
            mk_implies(&mk_not(cond), &rest2)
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
        resolved: &Option<(Fun, crate::ast::Typs)>,
        is_trait_default: bool,
        typ_args: &crate::ast::Typs,
        args: &crate::sst::Exps,
        dest: &Option<Dest>,
    ) -> Result<(Exp, Exp), String> {
        let Some(callee) = self.ctx.func_sst_map.get(fun) else {
            return Err("call to a function with no declaration".to_string());
        };
        let callee = callee.clone();
        let decl = &callee.x.decl;
        if decl.req_inv_pars.len() != args.len() || callee.x.typ_params.len() != typ_args.len() {
            return Err("unsupported form of call".to_string());
        }
        let ret_par = if callee.x.ens_has_return { decl.ens_pars.last().cloned() } else { None };

        // The callee's specification for the type arguments of this call, in terms of the
        // callee's parameters.
        let typ_substs: HashMap<Ident, Typ> =
            callee.x.typ_params.iter().cloned().zip(typ_args.iter().cloned()).collect();
        // A trait method's `default_ensures` hold only where the call is known to run the
        // trait's own body.
        let (mut reqs, mut all_enss) =
            spec_of(&callee, &typ_substs, &HashMap::new(), is_trait_default);
        // A call to a trait method that runs a known implementation also has the
        // specification of that implementation.
        let implementation = implementation(self.ctx, fun, resolved)
            .map(|(f, typs)| (f.clone(), typs))
            .filter(|(f, typs)| {
                f.x.typ_params.len() == typs.len()
                    && f.x.decl.req_inv_pars.len() == args.len()
                    && f.x.ens_has_return == callee.x.ens_has_return
            });
        match &implementation {
            Some((function, typs)) => {
                let typ_substs: HashMap<Ident, Typ> =
                    function.x.typ_params.iter().cloned().zip(typs.iter().cloned()).collect();
                let own = function.x.decl.req_inv_pars.iter().zip(decl.req_inv_pars.iter());
                let own_ret = match (function.x.decl.ens_pars.last(), &ret_par) {
                    (Some(own), Some(ret_par)) if function.x.ens_has_return => Some((own, ret_par)),
                    _ => None,
                };
                let renamed: HashMap<VarIdent, Exp> = own
                    .chain(own_ret)
                    .map(|(own, par)| {
                        let typ = subst_typ(&typ_substs, &own.x.typ);
                        let var = SpannedTyped::new(span, &typ, ExpX::Var(par.x.name.clone()));
                        (own.x.name.clone(), var)
                    })
                    .collect();
                let (own_reqs, own_enss) = spec_of(function, &typ_substs, &renamed, false);
                reqs.extend(own_reqs);
                all_enss.extend(own_enss);
                self.callees.push(function.x.name.clone());
            }
            None if is_abstract_call(self.ctx, fun, typ_args, resolved)
                && !has_default_body(self.ctx, fun) => {}
            None => self.callees.push(fun.clone()),
        }
        // What is asked of, or known about, a call to a named function is that function's
        // specification.
        let reqs: Vec<Exp> = reqs.iter().map(|e| self.unfold(e, true, true, 0)).collect();
        let all_enss: Vec<Exp> =
            all_enss.iter().flat_map(|e| conjuncts(&self.unfold(e, false, true, 0))).collect();
        let mut reference_result: Vec<(VarIdent, Typ)> = Vec::new();
        // What a postcondition says exists is a new variable here.
        let mut opened: Vec<Exp> = Vec::new();
        for ens in all_enss {
            self.open_exists(span, &ens, &mut reference_result, &mut opened);
        }
        let mut all_enss = opened;
        if is_abstract_call(self.ctx, fun, typ_args, resolved) {
            let typs = (typ_args, &typ_substs);
            all_enss.extend(self.call_ensures(
                span,
                &callee,
                typs,
                &ret_par,
                &mut reference_result,
            ));
        }

        let typ_substs: HashMap<Ident, Typ> = HashMap::new();
        let mut substs: HashMap<VarIdent, Exp> = HashMap::new();
        for (par, arg) in decl.req_inv_pars.iter().zip(args.iter()) {
            substs.insert(par.x.name.clone(), self.eval(&st, arg)?);
        }
        let instantiate = |this: &Self,
                           st: &State,
                           substs: &HashMap<VarIdent, Exp>,
                           e: &Exp|
         -> Result<Exp, String> {
            this.check_supported_exp(e)?;
            let e = subst_exp(&typ_substs, substs, e);
            // Report failures at the call site, not inside the callee's declaration.
            let e = SpannedTyped::new(span, &e.typ, e.x.clone());
            Ok(this.simplify(st, &e))
        };

        // The callee's preconditions are obligations here.
        let mut pre_here = mk_bool(span, true);
        for req in reqs.iter() {
            let req = instantiate(self, &st, &substs, req)?;
            // Nothing runs after a call that cannot be made.
            if is_bool_const(&req, false) {
                return Ok((req, mk_bool(span, true)));
            }
            for conjunct in conjuncts(&req) {
                if self.learn(&mut st, &conjunct) {
                    pre_here = mk_and(&pre_here, &conjunct);
                }
            }
        }

        // A result that holds a mutable reference is spelled out down to the reference, with
        // variables for what the callee's postcondition may give, and for the reference's
        // final value, which depends on what is done with it here.
        let mut result_futures: HashSet<VarIdent> = HashSet::new();
        let mut is_reference_result = false;
        if let (Some(dest), Some(ret_par)) = (dest, &ret_par) {
            if self.holds_reference(&dest.dest.typ) {
                let x = Self::dest_var(dest)?;
                let mut created = Vec::new();
                let value = self.undetermined(span, &dest.dest.typ, false, 0, &mut created)?;
                for (bound, typ, future) in created {
                    st.pending.insert(bound.clone());
                    if future {
                        result_futures.insert(bound.clone());
                    }
                    reference_result.push((bound, typ));
                }
                st.store.insert(x, value.clone());
                substs.insert(ret_par.x.name.clone(), value);
                is_reference_result = true;
            }
        }
        // Any other result is the value that the callee's postcondition gives for it (the
        // one-point rule), or else some value satisfying the postcondition.
        let mut result_bound: Option<(VarIdent, Typ)> = None;
        let mut assumed = mk_bool(span, true);
        match (dest, &ret_par) {
            _ if is_reference_result => {}
            (Some(dest), Some(ret_par)) => {
                let (x, x_typ) = (Self::dest_var(dest)?, dest.dest.typ.clone());
                let ret_name = &ret_par.x.name;
                let definition = all_enss.iter().find_map(|e| as_definition_of(e, ret_name));
                if let Some(definition) = definition {
                    let value = instantiate(self, &st, &substs, &definition)?;
                    substs.insert(ret_name.clone(), value.clone());
                    st.store.insert(x, value.clone());
                    if let Some(range) = int_range_of_typ(&x_typ) {
                        // The result also has the destination's type.
                        if !self.in_range(&st, &value, &range) {
                            let has_type = UnaryOpr::HasType(Arc::new(TypX::Int(range)));
                            let e = ExpX::UnaryOpr(has_type, value.clone());
                            assumed = SpannedTyped::new(span, &bool_typ(), e);
                        }
                    }
                } else {
                    let (bound, bound_exp) = self.fresh_var(span, &x_typ);
                    substs.insert(ret_name.clone(), bound_exp.clone());
                    result_bound = Some((bound, bound_exp.typ.clone()));
                    st.store.insert(x, bound_exp);
                }
            }
            (None, None) => {}
            _ => return Err("unsupported form of call".to_string()),
        }
        let mut enss: Vec<Exp> = Vec::new();
        // The values that this call determines, kept as equations in the postcondition for
        // what was computed with their variables so far.
        let mut determined = mk_bool(span, true);
        for ens in all_enss {
            // A postcondition `*final(x) == e` gives the final value of a reference passed
            // for `x`, and with it the new value of what was borrowed.
            let mut consumed = false;
            for _ in 0..16 {
                if st.pending.is_empty() {
                    break;
                }
                let instance = instantiate(self, &st, &substs, &ens)?;
                // Not the final value of a reference in the result: that is for this
                // function to determine. Later variables first: of two that are equal, the
                // later one is written as the earlier.
                let mut names: Vec<VarIdent> =
                    st.pending.iter().filter(|x| !result_futures.contains(*x)).cloned().collect();
                names.sort_by_key(|x| std::cmp::Reverse(fresh_index(x)));
                let mut created = Vec::new();
                let mut pending = names.iter().find_map(|x| {
                    let (value, whole) =
                        self.definition_in(span, &instance, x, &mut created, false)?;
                    Some((x.clone(), value, whole))
                });
                // `*final(x) == Struct { f: final(x).f, g: e }` gives the final value too,
                // with the field `f` left undetermined.
                if pending.is_none() {
                    pending = names.into_iter().find_map(|x| {
                        let value = self.with_undetermined_fields(&mut st, span, &instance, &x)?;
                        Some((x, value, true))
                    });
                }
                let Some((x, value, whole)) = pending else {
                    break;
                };
                for (bound, typ) in created {
                    st.pending.insert(bound.clone());
                    reference_result.push((bound, typ));
                }
                let typ = self.var_typs.get(&x).unwrap_or(&value.typ).clone();
                let var = SpannedTyped::new(span, &typ, ExpX::Var(x.clone()));
                determined = mk_and(&determined, &mk_binary(span, BinaryOp::Eq, &var, &value));
                Self::define(&mut st, &x, &value);
                let x_substs: HashMap<VarIdent, Exp> = HashMap::from([(x, value)]);
                for arg in substs.values_mut() {
                    *arg = subst_exp(&HashMap::new(), &x_substs, arg);
                }
                if whole {
                    consumed = true;
                    break;
                }
            }
            if !consumed {
                enss.push(ens);
            }
        }
        for ens in enss.iter() {
            assumed = mk_and(&assumed, &instantiate(self, &st, &substs, ens)?);
        }
        let (pre, post) = match result_bound {
            None => self.assumption(std::mem::take(&mut work), st, &assumed)?,
            // For these arguments the postcondition does give the result as one value.
            Some((bound, typ))
                if conjuncts(&assumed).iter().any(|c| as_definition_of(c, &bound).is_some()) =>
            {
                let value = conjuncts(&assumed)
                    .iter()
                    .find_map(|c| as_definition_of(c, &bound))
                    .expect("a definition");
                Self::define(&mut st, &bound, &value);
                let x_substs: HashMap<VarIdent, Exp> = HashMap::from([(bound, value.clone())]);
                let mut assumed =
                    self.simplify(&st, &subst_exp(&HashMap::new(), &x_substs, &assumed));
                if let Some(range) = int_range_of_typ(&typ) {
                    if !self.in_range(&st, &value, &range) {
                        let has_type = UnaryOpr::HasType(Arc::new(TypX::Int(range)));
                        let e = ExpX::UnaryOpr(has_type, value.clone());
                        assumed = mk_and(&SpannedTyped::new(span, &bool_typ(), e), &assumed);
                    }
                }
                self.assumption(std::mem::take(&mut work), st, &assumed)?
            }
            Some((bound, typ)) => {
                for conjunct in conjuncts(&assumed) {
                    self.learn(&mut st, &conjunct);
                }
                let (pre, post) = self.run(work, st)?;
                let pre = mk_implies(&assumed, &pre);
                // The determined values can be given in terms of the result.
                let post = mk_and(&determined, &mk_and(&assumed, &post));
                determined = mk_bool(span, true);
                // A boolean result that the postcondition gives in some cases only.
                let without = match &*typ {
                    TypX::Bool => self.without_boolean(span, &bound, &pre, &post),
                    _ => None,
                };
                let (pre, post) = without.unwrap_or((pre, post));
                // A result that this function returns is written as the function's result.
                let parts = conjuncts(&post);
                let post = match self.named(&parts, &bound) {
                    Some((i, name)) => self.with_value(span, &parts, i, &bound, name),
                    None => post,
                };
                // Where the result is used, the precondition must hold for every such
                // value and the postcondition holds for some such value.
                self.quantify(span, &bound, &typ, pre, post)
            }
        };
        let (pre, post) = (mk_and(&pre_here, &pre), mk_and(&determined, &post));
        Ok(self.quantify_each(span, reference_result, pre, post))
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
    /// The analysed function.
    fun: Fun,
    ret: Option<VarIdent>,
    ret_name: String,
    /// Bound variables that are printed under another name while their binder is printed,
    /// because a different variable of the same name is free in the binder's body.
    renamed: std::cell::RefCell<HashMap<VarIdent, String>>,
    helpers: &'a Helpers,
    names: &'a SourceNames,
    /// The module of the analysed function, where its specification is written.
    module: Option<crate::ast::Path>,
    /// Where the analysed function is visible. Its specification is read everywhere there.
    visibility: crate::ast::Visibility,
    /// The helpers that the printed clauses call and that do not exist yet.
    needed: std::cell::RefCell<Vec<HelperInfo>>,
    /// Whether a `requires` clause is being printed. There the value a `&mut` parameter has
    /// at entry is `*x`; in an `ensures` clause it is `*old(x)`.
    in_requires: std::cell::Cell<bool>,
    /// The quantified variables that stand for a mutable reference.
    references: std::cell::RefCell<HashSet<VarIdent>>,
    /// The parameter `self` where the clause is printed for a function that takes it by
    /// reference, though the analysed function takes it by value.
    dereferenced_self: std::cell::RefCell<Option<VarIdent>>,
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
            TypX::TypParam(x) if *x == crate::def::trait_self_type_param() => {
                Ok("Self".to_string())
            }
            TypX::TypParam(x) => Ok((**x).clone()),
            // An associated type: `<T as Trait<..>>::Name`.
            TypX::Projection { trait_typ_args, trait_path, name } => {
                let (Some(trait_name), Some(self_typ)) =
                    (self.path(trait_path), trait_typ_args.first())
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
                    TypDecoration::Box => Ok(format!("{}<{}>", self.box_path(), inner)),
                    TypDecoration::Rc => Ok(format!("{}<{}>", self.rc_path(), inner)),
                    TypDecoration::Arc => Ok(format!("{}<{}>", self.arc_path(), inner)),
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

    /// Print `e` where a value of type `expected` is needed: dereferenced, borrowed or put in
    /// a `Box` where the two types differ in their references and smart pointers, and cast
    /// where `expected` is another integer type. A type parameter in `expected` stands for
    /// its argument in `typ_args`.
    fn print_at(
        &self,
        e: &Exp,
        expected: &Typ,
        typ_args: &HashMap<Ident, Typ>,
        prec: u32,
    ) -> Result<String, String> {
        let have = |e: &Exp| pointers(&e.typ, &HashMap::new());
        let range = int_range_of_typ(&resolve_typ(expected, typ_args));
        // Branches that differ in their pointers are each brought to `expected`.
        if let ExpX::If(cond, e1, e2) = &strip(e).x {
            fn branches<'e>(e: &'e Exp, out: &mut Vec<&'e Exp>) {
                match &strip(e).x {
                    ExpX::If(_, e1, e2) => {
                        branches(e1, out);
                        branches(e2, out);
                    }
                    _ => out.push(e),
                }
            }
            let mut all = Vec::new();
            branches(e, &mut all);
            if all.iter().any(|branch| have(branch) != have(all[0])) {
                let s = format!(
                    "if {} {{ {} }} else {{ {} }}",
                    self.print(cond, 0)?,
                    self.print_at(e1, expected, typ_args, 0)?,
                    self.print_at(e2, expected, typ_args, 0)?
                );
                return Ok(if prec == 0 { s } else { format!("({})", s) });
            }
        }
        let (derefs, wraps) = repoint(&have(e), &pointers(expected, typ_args));
        if derefs == 0 && wraps.is_empty() {
            return self.print_as(e, range, prec);
        }
        let at = |(s, inner): (String, u32), prec: u32| {
            if inner >= prec { s } else { format!("({})", s) }
        };
        let mut printed = if derefs == 0 {
            self.print_prec(e)?
        } else {
            (format!("{}{}", "*".repeat(derefs), self.print(e, P_UNARY)?), P_UNARY)
        };
        if let (Some(expected), Some(actual)) = (range, source_int_range(e)) {
            if expected != actual {
                printed = (format!("{} as {}", at(printed, P_AS), int_range_name(&expected)), P_AS);
            }
        }
        Ok(at(self.behind(printed, &wraps), prec))
    }

    /// `printed` (source and its precedence) put behind each of `pointers`, from the inside
    /// out: `&x`, `Box::new(x)`.
    fn behind(
        &self,
        printed: (String, u32),
        pointers: &[crate::ast::TypDecoration],
    ) -> (String, u32) {
        use crate::ast::TypDecoration;
        let at = |(s, inner): (String, u32), prec: u32| {
            if inner >= prec { s } else { format!("({})", s) }
        };
        pointers.iter().fold(printed, |printed, pointer| match pointer {
            TypDecoration::Ref => (format!("&{}", at(printed, P_UNARY)), P_UNARY),
            TypDecoration::Box => (format!("{}::new({})", self.box_path(), printed.0), P_ATOM),
            TypDecoration::Rc => (format!("{}::new({})", self.rc_path(), printed.0), P_ATOM),
            _ => (format!("{}::new({})", self.arc_path(), printed.0), P_ATOM),
        })
    }

    /// `Rc`, as the crate's source names it.
    fn rc_path(&self) -> String {
        format!("{}::rc::Rc", self.names.alloc)
    }

    /// `Arc`, as the crate's source names it.
    fn arc_path(&self) -> String {
        format!("{}::sync::Arc", self.names.alloc)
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

    /// Whether a function outside `module` calls the analysed function, and so reads its
    /// specification.
    fn called_outside(&self, module: &crate::ast::Path) -> bool {
        use crate::recursion::Node;
        let graph = &self.ctx.global.func_call_graph;
        let callers = self.helpers.callers.get_or_init(|| {
            let mut callers: HashMap<Node, Vec<Node>> = HashMap::new();
            for rep in graph.sort_sccs() {
                for node in graph.get_scc_nodes(&rep) {
                    for callee in graph.get_edges_from(&node) {
                        callers.entry(callee.clone()).or_default().push(node.clone());
                    }
                }
            }
            callers
        });
        // A call can go through nodes that are not functions, such as a trait implementation.
        let mut seen: HashSet<&Node> = HashSet::new();
        let start = Node::Fun(self.fun.clone());
        let mut work: Vec<&Node> = callers.get(&start).into_iter().flatten().collect();
        while let Some(node) = work.pop() {
            if !seen.insert(node) {
                continue;
            }
            match node {
                Node::Fun(caller) if *caller == self.fun => {}
                Node::Fun(caller) if caller.path.krate != self.ctx.global.crate_name => {}
                Node::Fun(caller) if !caller.path.matches_prefix(module) => return true,
                Node::Fun(_) => {}
                _ => work.extend(callers.get(node).into_iter().flatten()),
            }
        }
        false
    }

    /// The name of the spec function through which the specification reads `field` of
    /// `variant` of the datatype `path`, or constructs that variant if `field` is `None`. For
    /// a field that is a mutable reference, `reference` says which of its values is read. One
    /// that exists and is visible wherever the analysed function is, is used; otherwise a new
    /// one is asked for.
    fn helper(
        &self,
        path: &crate::ast::Path,
        variant: &Ident,
        field: Option<&Ident>,
        reference: Option<bool>,
    ) -> Result<String, String> {
        let dt = Dt::Path(path.clone());
        // The function's signature has the types of the fields in it, and Verus needs every
        // module that reads the specification to see those types.
        let variants = self.ctx.datatype_map.get(&dt).map(|d| d.x.variants.iter());
        let fields = variants.into_iter().flatten().filter(|v| v.name == *variant);
        for binder in fields.flat_map(|v| v.fields.iter()) {
            if field.is_some_and(|f| *f != binder.name) {
                continue;
            }
            crate::ast_visitor::typ_visitor_check(&binder.a.0, &mut |t| match &**t {
                TypX::Datatype(dt @ Dt::Path(path), _, _) => {
                    let visibility = self.ctx.datatype_map.get(dt).map(|d| &d.x.visibility);
                    match visibility.and_then(|v| v.restricted_to.as_ref()) {
                        Some(module)
                            if !self.visibility.at_least_as_restrictive_as(visibility.unwrap())
                                && self.called_outside(module) =>
                        {
                            let name = crate::ast_util::path_as_friendly_rust_name(path);
                            Err(format!("cannot name the type {} in every caller", name))
                        }
                        _ => Ok(()),
                    }
                }
                _ => Ok(()),
            })?;
        }
        let existing = match (field, reference) {
            (Some(field), Some(of_final)) => {
                self.helpers.reference.get(&(dt.clone(), variant.clone(), field.clone(), of_final))
            }
            (Some(field), None) => {
                self.helpers.field.get(&(dt.clone(), variant.clone(), field.clone()))
            }
            (None, _) => self.helpers.ctor.get(&(dt.clone(), variant.clone())),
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
        let base = if reference == Some(true) { format!("{}_final", base) } else { base };
        let name = std::iter::once(base.clone())
            .chain((1u64..).map(|n| format!("{}_{}", base, n)))
            .find(|name| !self.helpers.names.contains(&format!("{}::{}", typ, name)))
            .expect("a fresh name");
        // The body can be shown wherever the type and all its fields are visible: Verus lets
        // code read a field or build a value only there.
        let mut scopes: Vec<&crate::ast::Visibility> = vec![&datatype.x.visibility];
        if let crate::ast::DatatypeTransparency::WhenVisible(fields) = &datatype.x.transparency {
            scopes.push(fields);
        }
        let scope = scopes
            .iter()
            .filter_map(|v| v.restricted_to.as_ref())
            .max_by_key(|path| path.segments.len());
        let open = match scope {
            None => Some(String::new()),
            Some(path) if Some(path) == datatype.x.owning_module.as_ref() => None,
            Some(path) if path.segments.is_empty() => Some("crate".to_string()),
            Some(path) => source_path(self.ctx, path).map(|path| format!("in {}", path)),
        };
        let helper = HelperInfo {
            typ: typ_path,
            span: datatype.span.clone(),
            variant: is_enum.then(|| (**variant).clone()),
            field: field.map(|f| (**f).clone()),
            reference,
            open,
            name: name.clone(),
        };
        let mut needed = self.needed.borrow_mut();
        if !needed.iter().any(|h| h.typ == helper.typ && h.name == helper.name) {
            needed.push(helper);
        }
        Ok(name)
    }

    /// A path as written in the crate's source, if every segment of it can be named there.
    fn path(&self, path: &crate::ast::Path) -> Option<String> {
        let text = source_path(self.ctx, path)?;
        Some(match text.strip_prefix("alloc::") {
            Some(rest) => format!("{}::{}", self.names.alloc, rest),
            None => text,
        })
    }

    /// A datatype's path as written in source. The standard types that every module has in
    /// scope are written without a path. A type of the crate is written by the path of its
    /// definition if the analysed function's module can use that path, and otherwise by the
    /// shortest path that it can use: the path of the definition may go through a module
    /// that is private there.
    fn datatype_path(&self, path: &crate::ast::Path) -> Option<String> {
        let full = source_path(self.ctx, path)?;
        let in_prelude = |name: &str| self.names.std_prelude.then(|| name.to_string());
        let standard = match full.as_str() {
            "core::option::Option" => Some("Option".to_string()),
            "core::result::Result" => Some("Result".to_string()),
            "alloc::vec::Vec" => in_prelude("Vec"),
            "alloc::string::String" => in_prelude("String"),
            _ => None,
        };
        if standard.is_some() {
            return standard;
        }
        let usable = |scope: &Option<crate::ast::Path>| match (scope, &self.module) {
            (None, _) => true,
            (Some(scope), Some(module)) => {
                scope.krate == module.krate
                    && module.segments.len() >= scope.segments.len()
                    && module.segments[..scope.segments.len()] == scope.segments[..]
            }
            (Some(_), None) => false,
        };
        // The path of the definition if the module can use it, otherwise the shortest one.
        let exported = self.names.paths.get(path).and_then(|paths| {
            let usable = || paths.iter().filter(|(_, scope)| usable(scope)).map(|(text, _)| text);
            usable().find(|text| **text == full).or_else(|| usable().next()).cloned()
        });
        exported.or_else(|| self.path(path))
    }

    /// `Box`, as the crate's source names it.
    fn box_path(&self) -> String {
        if self.names.std_prelude {
            "Box".to_string()
        } else {
            format!("{}::boxed::Box", self.names.alloc)
        }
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
            let helper = self.helper(path, variant, None, None)?;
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
            (self.path(&fun.path).is_none() && nameable).then(|| segments.join("::"))
        };
        let is_method = match &params {
            Some(params) if params.first().is_some_and(|p| p.x.name.0.as_str() == "self") => true,
            _ => through_type.is_none() && self.path(&fun.path).is_none() && !args.is_empty(),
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
            return match self.path(&fun.path) {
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
        // borrowed or dereferenced where the parameter takes more or fewer references than
        // they have. Method-call syntax does that for the receiver.
        let print_arg = |i: usize, prec: u32| -> Result<String, String> {
            let param_typ = match &params {
                Some(params) if i < params.len() => Some(&params[i].x.typ),
                _ => None,
            };
            let receiver = method_syntax && i == 0;
            // A literal for a parameter of generic type is given its type as a suffix.
            let declared = param_typ.and_then(|typ| int_range_of_typ(typ));
            let literal = match (&strip(&args[i]).x, declared, int_range_of_typ(&args[i].typ)) {
                (ExpX::Const(Constant::Int(i)), None, Some(range)) => {
                    Some(format!("{}{}", i, int_range_name(&range)))
                }
                _ => None,
            };
            match (literal, param_typ) {
                (Some(literal), Some(typ)) if !receiver => {
                    let (_, wraps) = repoint(&[], &pointers(typ, &typ_args));
                    let (s, inner) = self.behind((literal, P_ATOM), &wraps);
                    Ok(if inner >= prec { s } else { format!("({})", s) })
                }
                (Some(literal), _) => Ok(literal),
                (None, Some(typ)) if !receiver => self.print_at(&args[i], typ, &typ_args, prec),
                (None, typ) => {
                    let expected =
                        typ.and_then(|typ| int_range_of_typ(&resolve_typ(typ, &typ_args)));
                    self.print_as(&args[i], expected, prec)
                }
            }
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
        let Some(source_path) = self.path(&fun.path) else {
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
        let trait_name = self.path(trait_path)?;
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

    /// Print `e` as an operand of `is` or `->`, which do not dereference it: `(*old(x)) is V`,
    /// and `(**x) is V` for an `x: &Rc<E>`. A plain reference to the enum is looked through.
    fn print_dereferenced(&self, e: &Exp) -> Result<String, String> {
        let have = pointers(&e.typ, &HashMap::new());
        let derefs = have
            .iter()
            .rposition(|d| *d != crate::ast::TypDecoration::Ref)
            .map_or(0, |innermost| innermost + 1);
        if derefs > 0 {
            return Ok(format!("({}{})", "*".repeat(derefs), self.print(e, P_UNARY)?));
        }
        let (s, inner) = self.print_prec(e)?;
        Ok(if inner >= P_ATOM { s } else { format!("({})", s) })
    }

    /// The source for what the mutable reference `inner` points to, now or at the end of its
    /// borrow as `op` says. The text is either the value itself (true), or a reference still
    /// to be dereferenced (false): `old(x)`, `final(x)`, `ret.field`, `final(x.field)`.
    fn dereferenced(&self, op: &UnaryOp, inner: &Exp) -> Result<(String, bool), String> {
        let of_final = matches!(op, UnaryOp::MutRefFuture(_));
        let in_requires = self.in_requires.get();
        let inner = strip(inner);
        // A quantified reference.
        if let ExpX::Var(x) = &inner.x {
            if self.references.borrow().contains(x) {
                let x = self.var(x)?;
                return Ok((if of_final { format!("final({})", x) } else { x }, false));
            }
        }
        if of_final && in_requires {
            return Err("final value of a mutable reference in a precondition".to_string());
        }
        let stored = || Err("mutable reference stored in a value".to_string());
        // A private field is read through a spec function of its type.
        if let ExpX::UnaryOpr(UnaryOpr::Field(field), of) = &inner.x {
            if let Dt::Path(path) = &field.datatype {
                if self.is_private(&field.datatype)? {
                    let helper =
                        self.helper(path, &field.variant, Some(&field.field), Some(of_final))?;
                    return Ok((format!("{}.{}()", self.print(of, P_ATOM)?, helper), true));
                }
            }
        }
        // Whether the reference is reached through the result or through another reference,
        // which is then written with `old` or `final` already, or is a part of a parameter.
        let mut root = inner;
        let mut through_reference = false;
        loop {
            match &root.x {
                ExpX::UnaryOpr(UnaryOpr::Field(_), of) => root = strip(of),
                ExpX::Unary(UnaryOp::MutRefCurrent | UnaryOp::MutRefFuture(_), of) => {
                    through_reference = true;
                    root = strip(of);
                }
                _ => break,
            }
        }
        let text = match (&inner.x, &root.x) {
            (ExpX::VarAt(x, VarAt::Pre), _) => {
                let x = self.var(x)?;
                return Ok((
                    if of_final {
                        format!("final({})", x)
                    } else if in_requires {
                        x
                    } else {
                        format!("old({})", x)
                    },
                    false,
                ));
            }
            (ExpX::Var(x), _) if Some(x) == self.ret.as_ref() => self.var(x)?,
            (_, ExpX::Var(x)) if Some(x) == self.ret.as_ref() => self.print(inner, P_ATOM)?,
            (_, ExpX::VarAt(..)) if through_reference => self.print(inner, P_ATOM)?,
            (ExpX::Var(_), _) => return stored(),
            (_, ExpX::Var(x))
                if is_source_ident(&x.0) && self.renamed.borrow().get(x).is_none() =>
            {
                let text = self.print(inner, P_ATOM)?;
                if through_reference || of_final || in_requires {
                    text
                } else {
                    format!("old({})", text)
                }
            }
            _ => return stored(),
        };
        Ok((if of_final { format!("final({})", text) } else { text }, false))
    }

    /// Print `e`, parenthesized if it binds more loosely than `prec`.
    fn print(&self, e: &Exp, prec: u32) -> Result<String, String> {
        // A method call, field access or index dereferences its receiver: `old(x).f`, not
        // `(*old(x)).f`.
        if prec >= P_ATOM {
            if let ExpX::Unary(op @ (UnaryOp::MutRefCurrent | UnaryOp::MutRefFuture(_)), inner) =
                &strip(e).x
            {
                return Ok(self.dereferenced(op, inner)?.0);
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
            ExpX::Const(Constant::StrSlice(s)) => Ok((format!("{:?}", s), P_ATOM)),
            ExpX::ArrayLiteral(elements) => {
                let element_typ = match &*undecorate_typ(&e.typ) {
                    TypX::Primitive(_, typs) => typs.first().cloned(),
                    _ => None,
                };
                // Nothing in `[]` says what its elements are, so it is given its type.
                if elements.is_empty() {
                    let typ = self.typ(&undecorate_typ(&e.typ))?;
                    return Ok((format!("({{ let empty: {} = []; empty }})", typ), P_ATOM));
                }
                let elements: Result<Vec<String>, String> = elements
                    .iter()
                    .map(|x| match &element_typ {
                        Some(typ) => self.print_at(x, typ, &HashMap::new(), 0),
                        None => self.print(x, 0),
                    })
                    .collect();
                Ok((format!("[{}]", elements?.join(", ")), P_ATOM))
            }
            // A reference has a value now and one at the end; which one is meant must be said.
            ExpX::Var(x)
                if matches!(&*e.typ, TypX::MutRef(_)) && !self.references.borrow().contains(x) =>
            {
                Err("mutable reference stored in a value".to_string())
            }
            ExpX::Var(x) if self.dereferenced_self.borrow().as_ref() == Some(x) => {
                Ok((format!("*{}", self.var(x)?), P_UNARY))
            }
            ExpX::Var(x) => Ok((self.var(x)?, P_ATOM)),
            // A `&mut` parameter as it is when the function is entered.
            ExpX::VarAt(x, VarAt::Pre) => Ok(if self.in_requires.get() {
                (self.var(x)?, P_ATOM)
            } else {
                (format!("old({})", self.var(x)?), P_ATOM)
            }),
            // What a mutable reference points to, now or at the end of its borrow.
            ExpX::Unary(op @ (UnaryOp::MutRefCurrent | UnaryOp::MutRefFuture(_)), inner) => {
                Ok(match self.dereferenced(op, inner)? {
                    (s, true) => (s, P_ATOM),
                    (s, false) => (format!("*{}", s), P_UNARY),
                })
            }
            ExpX::Ctor(_, variant, _) if **variant == REFERENCE => {
                Err("mutable reference stored in a value".to_string())
            }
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
                match self.trait_fun_path(fun, &typs).or_else(|| self.path(&fun.path)) {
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
                // `->` is a method that Verus adds to the enums of the crate, and vstd to
                // `Option` and `Result`. The field of any other enum is read by name.
                if let (Dt::Path(path), true, false) = (&field.datatype, is_enum, private) {
                    let has_arrow = path.krate == self.ctx.global.crate_name
                        || matches!(self.datatype_path(path).as_deref(), Some("Option" | "Result"));
                    if !has_arrow {
                        let derefs = pointers(&inner.typ, &HashMap::new()).len();
                        let value = match derefs {
                            0 => self.print(inner, 0)?,
                            n => format!("{}{}", "*".repeat(n), self.print(inner, P_UNARY)?),
                        };
                        let s = format!(
                            "vstd::prelude::get_variant_field::<_, {}>({}, \"{}\", \"{}\")",
                            self.typ(&e.typ)?,
                            value,
                            field.variant,
                            field.field
                        );
                        return Ok((s, P_ATOM));
                    }
                }
                // `->` does not look through a reference as `.` does.
                let inner = if is_enum && !private {
                    self.print_dereferenced(inner)?
                } else {
                    self.print(inner, P_ATOM)?
                };
                Ok(match (&field.datatype, private, is_enum) {
                    (Dt::Path(path), true, _) => {
                        let helper = self.helper(path, &field.variant, Some(&field.field), None)?;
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
            // Two values are compared behind the same smart pointers.
            ExpX::Binary(op @ (BinaryOp::Eq | BinaryOp::Ne), e1, e2)
                if owners(&e1.typ) != owners(&e2.typ) =>
            {
                let op = if matches!(op, BinaryOp::Eq) { "==" } else { "!=" };
                let left = self.print_left_of(op, e1, P_CMP + 1)?;
                let right = self.print_at(e2, &e1.typ, &HashMap::new(), P_CMP + 1)?;
                Ok((format!("{} {} {}", left, op, right), P_CMP))
            }
            ExpX::BinaryOpr(crate::ast::BinaryOpr::ExtEq(deep, _), e1, e2) => {
                let op = if *deep { "=~~=" } else { "=~=" };
                binary(op, P_CMP, P_CMP + 1, P_CMP + 1, e1, e2)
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
                    // Quantifiers of the same kind directly inside this one are printed as
                    // one, for which Verus can choose triggers that have all the variables.
                    let mut binders: Vec<_> = binders.iter().cloned().collect();
                    let mut body = body;
                    while let ExpX::Bind(inner, inner_body) = &body.x {
                        match &inner.x {
                            BndX::Quant(q, more, _, _)
                                if q.quant == quant.quant
                                    && more.iter().all(|b| {
                                        binders
                                            .iter()
                                            .all(|a| self.var(&a.name) != self.var(&b.name))
                                    }) =>
                            {
                                binders.extend(more.iter().cloned());
                                body = inner_body;
                            }
                            _ => break,
                        }
                    }
                    let mut added: Vec<VarIdent> = Vec::new();
                    for b in binders.iter() {
                        if matches!(&*b.a, TypX::MutRef(_)) {
                            self.references.borrow_mut().insert(b.name.clone());
                        }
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
                        // The triggers that the quantifier was written with.
                        let (triggers, body) = match &body.x {
                            ExpX::WithTriggers(triggers, body) => (triggers.to_vec(), body),
                            _ => (vec![], body),
                        };
                        let mut attributes = String::new();
                        for trigger in triggers {
                            let terms: Result<Vec<String>, String> =
                                trigger.iter().map(|t| self.print(t, 0)).collect();
                            attributes.push_str(&format!("#![trigger {}] ", terms?.join(", ")));
                        }
                        let body = self.print(body, 0)?;
                        Ok(format!("{}|{}| {}{}", q, binders?.join(", "), attributes, body))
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
            // Triggers are written where their quantifier is; anywhere else they have none.
            ExpX::WithTriggers(_, body) => self.print_prec(body),
            // A const generic parameter used as a value.
            ExpX::NullaryOpr(crate::ast::NullaryOpr::ConstGeneric(typ)) => {
                Ok((self.typ(typ)?, P_ATOM))
            }
            _ => Err(format!("cannot print this expression: {}", describe_exp(e))),
        }
    }
}

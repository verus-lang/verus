//! A Symbolic Interpreter for VIR
//!
//! Operates on VIR's SST representation
//!
//! Current target is supporting proof by computation
//! https://github.com/secure-foundations/verus/discussions/120

use crate::ast::{
    ArchWordBits, ArrayKind, BitwiseOp, ComputeMode, Constant, CrateId, Dt, Fun, Ident,
    InequalityOp, IntRange, IntegerTypeBitwidth, IntegerTypeBoundKind, Primitive, SpannedTyped,
    Typ, TypX, Typs, UnaryOp, VarBinders, VarIdent, VarIdentDisambiguate, VirErr,
};
use crate::ast_to_sst_func::SstMap;
use crate::ast_util::{int_typ, n_types_equal, path_as_vstd_name, types_equal, undecorate_typ};
use crate::context::GlobalCtx;
use crate::messages::{Message, Span, ToAny, WarningAllow, error};
use crate::sst::{
    ArithOp, BinaryOp, Bnd, BndX, CallFun, Exp, ExpX, Exps, FunctionSst, Trigs, UniqueIdent,
};
use crate::sst_util::{free_vars_exp, free_vars_exps, subst_exp};
use crate::unicode::valid_unicode_scalar_bigint;
use air::ast::{Binder, BinderX, Binders};
use air::scope_map::ScopeMap;
use im::Vector;
use num_bigint::BigInt;
use num_traits::identities::Zero;
use num_traits::{Euclid, FromPrimitive, One, ToPrimitive};
use std::collections::HashMap;
use std::fs::File;
use std::hash::{Hash, Hasher};
use std::io::Write;
use std::iter::FromIterator;
use std::ops::ControlFlow;
use std::sync::Arc;
use std::thread;
use std::time::Instant;
use vir_macros::ToDebugSNode;

// An approximation of how many interpreter invocations we can do in 1 second (in release mode)
const RLIMIT_MULTIPLIER: u64 = 400_000;

// Depth limit multiplier: max recursion depth as a multiplier of rlimit.
//
// This is set to be generous enough for legitimate use cases (like complex mathematical
// computations) while still preventing stack overflow. Stack overflow typically occurs
// around 50,000+ recursion levels, so this gives us good protection.
const DEPTH_LIMIT_MULTIPLIER: u64 = 500;

// Time-based warning interval in seconds
const WARNING_INTERVAL_SECS: u64 = 2;

type Env = ScopeMap<UniqueIdent, Exp>;
type TypeEnv = ScopeMap<Ident, Typ>;

/// A call's type and value arguments, supporting `Hash` and `Eq`, so that we can use them
/// as a key when caching the call's result.  Intended to never leave this module.
struct CallKey {
    typs: Typs,
    args: Exps,
}

impl Hash for CallKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // We hash only the value arguments to improve caching (hashing less is always safe)
        hash_exps(state, &self.args);
    }
}

impl PartialEq for CallKey {
    fn eq(&self, other: &Self) -> bool {
        // Include the type arguments, since a polymorphic function may return
        // different results for different types
        n_types_equal(&self.typs, &other.typs) && self.args.definitely_eq(&other.args)
    }
}

impl Eq for CallKey {}

impl From<(&Typs, &Exps)> for CallKey {
    fn from((typs, e): (&Typs, &Exps)) -> Self {
        Self { typs: typs.clone(), args: e.clone() }
    }
}

/// A set that allows membership queries to `Arc`'d values, such that pointer equality is necessary
/// to be called a member.
///
/// This container is intended as a safer replacement to `HashSet<*const T>`, which (while
/// memory-safe) can lead to surprising logic bugs, since the `*const` does not imply ownership,
/// leading to accidental clashes as objects appear and disappear from existence. `PtrSet` ensures
/// that such clashes cannot occur, by ensuring that every object in the set is kept alive until the
/// set itself is free'd.
#[derive(Default)]
struct PtrSet<T> {
    // Invariant: each pointer key in this set always points at its corresponding value, which
    // ensures that the strong count can never go below 0.
    store: HashMap<*const T, Arc<T>>,
}

impl<T> PtrSet<T> {
    fn new() -> Self {
        Self { store: HashMap::new() }
    }
    fn insert(&mut self, v: &Arc<T>) {
        self.store.insert(Arc::as_ptr(&v), v.clone());
    }
    fn contains(&mut self, v: &Arc<T>) -> bool {
        self.store.contains_key(&Arc::as_ptr(&v))
    }
}

/// Mutable interpreter state
struct State {
    /// Depth of our current recursion; used for formatting log output and recursion control
    depth: usize,
    /// Symbol table mapping bound variables to their values
    env: Env,
    /// Number of iterations computed thus far
    iterations: u64,
    /// Log to write out extra info
    log: Option<File>,
    /// Collect messages to be displayed after the computation
    msgs: Vec<Message>,
    /// Collect and display performance data
    perf: bool,
    /// Cache function invocations, based on their type and value arguments, so we can
    /// directly return the previously computed result.  Necessary for examples like Fibonacci.
    cache: HashMap<Fun, HashMap<CallKey, Exp>>,
    enable_cache: bool,
    /// Cache of expressions we have already simplified
    simplified: PtrSet<SpannedTyped<ExpX>>,
    /// Expressions known to contain no `Var` node (see `check_closed`)
    closed: PtrSet<SpannedTyped<ExpX>>,
    enable_simplified_cache: bool,

    /// Performance profiling data
    cache_hits: u64,
    cache_misses: u64,
    ptr_hits: u64,
    ptr_misses: u64,
    /// Number of calls for each function
    fun_calls: HashMap<Fun, u64>,

    /// Time tracking for warnings
    start_time: Instant,
    last_warning_time: Instant,
}

// Define the function-call cache's API
impl State {
    fn insert_call(&mut self, f: &Fun, typs: &Typs, args: &Exps, result: &Exp, memoize: bool) {
        if self.enable_cache && memoize {
            self.cache.entry(f.clone()).or_default().insert((typs, args).into(), result.clone());
        }
    }

    /// Check time-based warnings and emit warning if enough time has passed.  Do so only in debug mode.
    fn check_time_warning(&mut self, ctx: &Ctx) {
        if !cfg!(debug_assertions) {
            return;
        }
        if !ctx.report_long_running {
            return;
        }
        let now = Instant::now();
        if now.duration_since(self.last_warning_time).as_secs() >= WARNING_INTERVAL_SECS {
            let total_time = now.duration_since(self.start_time).as_secs();
            eprintln!(
                "note: assert_by_compute has been running for {} seconds (depth: {}, iterations: {})",
                total_time, self.depth, self.iterations
            );
            self.last_warning_time = now;
        }
    }

    fn lookup_call(&mut self, f: &Fun, typs: &Typs, args: &Exps, memoize: bool) -> Option<Exp> {
        if self.enable_cache && memoize {
            if self.perf {
                let count = self.fun_calls.entry(f.clone()).or_default();
                *count += 1;
            }
            self.cache.get(f)?.get(&(typs, args).into()).cloned()
        } else {
            None
        }
    }

    fn log(&self, s: String) {
        if let Some(mut log) = self.log.as_ref() {
            writeln!(log, "{}", s).expect("I/O error writing to the interpreter's log");
        }
    }
}

/// Static context for the interpreter
struct Ctx<'a> {
    /// Maps each function to the SST expression representing its body
    fun_ssts: &'a HashMap<Fun, FunctionSst>,
    /// We avoid infinite loops by running for a fixed number of intervals
    max_iterations: u64,
    /// Maximum recursion depth to prevent stack overflow
    max_depth: usize,
    arch: ArchWordBits,
    global: &'a GlobalCtx,
    current_fun: Option<Fun>,
    report_long_running: bool,
}

impl<'a> Ctx<'a> {
    pub(crate) fn warning<S: Into<String>>(
        &self,
        span: &Span,
        allow: &WarningAllow,
        note: impl FnOnce() -> S,
        emit: impl FnOnce(crate::messages::Message) -> (),
    ) {
        if let Some(current_fun) = &self.current_fun {
            let check_allow = &self.global.warning_ctx.fun_warn_configs[current_fun];
            crate::messages::warning_maybe_if_in_local_crate(check_allow, span, allow, note, emit);
        } else {
            emit(crate::messages::warning(span, note()));
        }
    }
}

/// Interpreter-internal expressions
#[derive(Debug, Clone, ToDebugSNode)]
pub enum InterpExp {
    /// Track free variables (those not introduced inside an assert_by_compute),
    /// so they don't get confused with bound variables.
    FreeVar(UniqueIdent),
    /// Optimized representation of intermediate sequence results
    Seq(Vector<Exp>),
    /// A lambda expression that carries with it the original context
    Closure(Exp, HashMap<UniqueIdent, Exp>),
    /// Optimized representation of intermediate array values
    Array(Vector<Exp>),
}

/*****************************************************************
 * Functionality needed to compute equality between expressions  *
 *****************************************************************/

/// A call to a trait method may resolve to a specific implementation, in which case the
/// resolved function and its type arguments are the ones that determine the call's meaning.
fn resolve_call<'a>(
    fun: &'a Fun,
    resolved: &'a Option<(Fun, Typs)>,
    typs: &'a Typs,
) -> (&'a Fun, &'a Typs) {
    match resolved {
        None => (fun, typs),
        Some((f, ts)) => (f, ts),
    }
}

/// Trait to compute syntactic equality of two objects.
trait SyntacticEquality {
    /// Compute syntactic equality. Returns `Some(b)` if syntactically, equality can be guaranteed,
    /// where `b` iff `self == other`. Otherwise, returns `None`.
    fn syntactic_eq(&self, other: &Self) -> Option<bool>;
    fn definitely_eq(&self, other: &Self) -> bool {
        matches!(self.syntactic_eq(other), Some(true))
    }
    #[allow(dead_code)]
    fn definitely_ne(&self, other: &Self) -> bool {
        matches!(self.syntactic_eq(other), Some(false))
    }
    /// If we cannot definitively establish equality, we conservatively return `None`
    fn conservative_eq(&self, other: &Self) -> Option<bool> {
        self.definitely_eq(other).then(|| true)
    }
}

// Automatically get syntactic equality over typs, exps, ... once we know syntactic equality over typ, exp, ...
impl<T: SyntacticEquality> SyntacticEquality for Arc<Vec<T>> {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        if self.len() != other.len() {
            Some(false)
        } else {
            let check = self.iter().zip(other.iter()).try_fold(true, |def_true, (l, r)| {
                match l.syntactic_eq(r) {
                    None => ControlFlow::Continue(false), // We still continue, since we might see a definitely false result
                    Some(false) => ControlFlow::Break(()), // Short circuit
                    Some(true) => ControlFlow::Continue(def_true),
                }
            });
            match check {
                ControlFlow::Break(_) => Some(false),
                ControlFlow::Continue(def_true) => {
                    if def_true {
                        Some(true)
                    } else {
                        None
                    }
                }
            }
        }
    }
}

impl<T: Clone + SyntacticEquality> SyntacticEquality for Vector<T> {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        if self.len() != other.len() {
            Some(false)
        } else {
            let check = self.iter().zip(other.iter()).try_fold(true, |def_true, (l, r)| {
                match l.syntactic_eq(r) {
                    None => ControlFlow::Continue(false), // We still continue, since we might see a definitely false result
                    Some(false) => ControlFlow::Break(()), // Short circuit
                    Some(true) => ControlFlow::Continue(def_true),
                }
            });
            match check {
                ControlFlow::Break(_) => Some(false),
                ControlFlow::Continue(def_true) => {
                    if def_true {
                        Some(true)
                    } else {
                        None
                    }
                }
            }
        }
    }
}

impl SyntacticEquality for Typ {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        use TypX::*;
        match (undecorate_typ(self).as_ref(), undecorate_typ(other).as_ref()) {
            (Bool, Bool) => Some(true),
            (Int(l), Int(r)) => Some(l == r),
            (SpecFn(formals_l, res_l), SpecFn(formals_r, res_r)) => {
                Some(formals_l.syntactic_eq(formals_r)? && res_l.syntactic_eq(res_r)?)
            }
            (Datatype(path_l, typs_l, _), Datatype(path_r, typs_r, _)) => {
                Some(path_l == path_r && typs_l.syntactic_eq(typs_r)?)
            }
            (TypParam(l), TypParam(r)) => {
                if l == r {
                    Some(true)
                } else {
                    None
                }
            }
            (TypeId, TypeId) => Some(true),
            (Air(l), Air(r)) => Some(l == r),
            _ => None,
        }
    }
}

impl SyntacticEquality for Bnd {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        use BndX::*;
        match (&self.x, &other.x) {
            (Let(bnds_l), Let(bnds_r)) => {
                if bnds_l.syntactic_eq(bnds_r)? {
                    Some(true)
                } else {
                    None
                }
            }
            (Quant(q_l, bnds_l, _trigs_l, _), Quant(q_r, bnds_r, _trigs_r, _)) => {
                if q_l == q_r {
                    bnds_l.conservative_eq(bnds_r)
                } else {
                    None
                }
            }
            (Lambda(bnds_l, _trigs_l), Lambda(bnds_r, _trigs_r)) => bnds_l.conservative_eq(bnds_r),
            (Choose(bnds_l, _trigs_l, e_l), Choose(bnds_r, _trigs_r, e_r)) => {
                Some(bnds_l.conservative_eq(bnds_r)? && e_l.conservative_eq(e_r)?)
            }
            _ => None,
        }
    }
}

// XXX: Generalize over `Binders<T>`?
impl SyntacticEquality for Binders<Typ> {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        self.iter().zip(other.iter()).try_fold(true, |acc, (bnd_l, bnd_r)| {
            Some(acc && bnd_l.name == bnd_r.name && bnd_l.a.syntactic_eq(&bnd_r.a)?)
        })
    }
}

// Constructor fields may appear in any source order. Use the same order for equality and hashing.
/// Trigger terms are evaluated in the same environment as the body they belong to,
/// so a free variable bound there (e.g. a function parameter) is replaced by its value
fn subst_env_into_trigger(env: &Env, trig: &[Exp]) -> Exps {
    let env_substs = free_vars_exps(trig)
        .into_keys()
        .filter_map(|id| env.get(&id).map(|v| (id, v.clone())))
        .collect();
    Arc::new(trig.iter().map(|e| subst_exp(&HashMap::new(), &env_substs, e)).collect())
}

fn sorted_ctor_fields(fields: &Binders<Exp>) -> Vec<&Binder<Exp>> {
    let mut fields: Vec<_> = fields.iter().collect();
    fields.sort_unstable_by(|l, r| l.name.cmp(&r.name));
    fields
}

impl SyntacticEquality for Binders<Exp> {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        sorted_ctor_fields(self).into_iter().zip(sorted_ctor_fields(other)).try_fold(
            true,
            |acc, (bnd_l, bnd_r)| {
                Some(acc && bnd_l.name == bnd_r.name && bnd_l.a.syntactic_eq(&bnd_r.a)?)
            },
        )
    }
}

impl SyntacticEquality for VarBinders<Typ> {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        if self.len() != other.len() {
            return None;
        }
        self.iter().zip(other.iter()).try_fold(true, |acc, (bnd_l, bnd_r)| {
            Some(acc && bnd_l.name == bnd_r.name && bnd_l.a.syntactic_eq(&bnd_r.a)?)
        })
    }
}
impl SyntacticEquality for VarBinders<Exp> {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        if self.len() != other.len() {
            return None;
        }
        self.iter().zip(other.iter()).try_fold(true, |acc, (bnd_l, bnd_r)| {
            Some(acc && bnd_l.name == bnd_r.name && bnd_l.a.syntactic_eq(&bnd_r.a)?)
        })
    }
}

impl SyntacticEquality for Exp {
    fn syntactic_eq(&self, other: &Self) -> Option<bool> {
        // Easy case where the pointers match
        if Arc::ptr_eq(self, other) {
            return Some(true);
        }
        // If we can't definitively establish equality, we conservatively return None
        let def_eq = |b| if b { Some(true) } else { None };
        use ExpX::*;
        match (&self.x, &other.x) {
            (Const(l), Const(r)) => {
                // Explicitly enumerate cases here, in case we someday introduce
                // a constant type that doesn't have a unique representation
                use Constant::*;
                match (l, r) {
                    (Bool(l), Bool(r)) => Some(l == r),
                    (Int(l), Int(r)) => Some(l == r),
                    (StrSlice(l), StrSlice(r)) => Some(l == r),
                    (ByteStr(l), ByteStr(r)) => Some(l == r),
                    (Char(l), Char(r)) => Some(l == r),
                    _ => None,
                }
            }
            (Var(l), Var(r)) => def_eq(l == r),
            (VarLoc(l), VarLoc(r)) => def_eq(l == r),
            (VarAt(l, at_l), VarAt(r, at_r)) => def_eq(l == r && at_l == at_r),
            (Loc(l), Loc(r)) => l.syntactic_eq(r),
            (Old(id_l, unique_id_l), Old(id_r, unique_id_r)) => {
                def_eq(id_l == id_r && unique_id_l == unique_id_r)
            }
            (
                Call(CallFun::Fun(f_l, resolved_l), typs_l, exps_l),
                Call(CallFun::Fun(f_r, resolved_r), typs_r, exps_r),
            ) => {
                // Resolve first, so that we compare the functions that actually get called
                let (f_l, typs_l) = resolve_call(f_l, resolved_l, typs_l);
                let (f_r, typs_r) = resolve_call(f_r, resolved_r, typs_r);
                if f_l == f_r && n_types_equal(typs_l, typs_r) && exps_l.len() == exps_r.len() {
                    def_eq(exps_l.syntactic_eq(exps_r)?)
                } else {
                    None
                }
            }
            (CallLambda(exp_l, exps_l), CallLambda(exp_r, exps_r)) => {
                Some(exp_l.conservative_eq(exp_r)? && exps_l.conservative_eq(exps_r)?)
            }

            (Ctor(path_l, id_l, bnds_l), Ctor(path_r, id_r, bnds_r)) => {
                if path_l != path_r || id_l != id_r {
                    // These are definitely different datatypes or different
                    // constructors of the same datatype
                    Some(false)
                } else if bnds_l.syntactic_eq(bnds_r)? {
                    // Matching fields only make the values equal if the datatypes are
                    // instantiated at the same type arguments.  We ignore decorations
                    // (e.g., `&T` vs. `T`), since they don't change a datatype's value,
                    // and `==` permits them to differ (see `builtin::SpecEq`).
                    def_eq(types_equal(&undecorate_typ(&self.typ), &undecorate_typ(&other.typ)))
                } else {
                    Some(false)
                }
            }
            (Unary(op_l, e_l), Unary(op_r, e_r)) => {
                // A cast's target type is recorded in the expression's type, so we check that too
                def_eq(
                    op_l == op_r
                        && types_equal(&undecorate_typ(&self.typ), &undecorate_typ(&other.typ))
                        && e_l.syntactic_eq(e_r)?,
                )
            }
            (UnaryOpr(op_l, e_l), UnaryOpr(op_r, e_r)) => {
                use crate::ast::UnaryOpr::*;
                let op_eq = match (op_l, op_r) {
                    (HasType(l), HasType(r)) => def_eq(l.syntactic_eq(r)?),
                    (
                        IsVariant { datatype: dt_l, variant: var_l },
                        IsVariant { datatype: dt_r, variant: var_r },
                    ) => def_eq(dt_l == dt_r && var_l == var_r),
                    (Field(l), Field(r)) => def_eq(l == r),
                    _ => None,
                };
                def_eq(op_eq? && e_l.syntactic_eq(e_r)?)
            }
            (Binary(op_l, e1_l, e2_l), Binary(op_r, e1_r, e2_r)) => {
                def_eq(op_l == op_r && e1_l.syntactic_eq(e1_r)? && e2_l.syntactic_eq(e2_r)?)
            }
            (If(e1_l, e2_l, e3_l), If(e1_r, e2_r, e3_r)) => {
                if !e1_l.definitely_eq(e1_r) {
                    return None;
                }
                let then_eq = e2_l.syntactic_eq(e2_r)?;
                let else_eq = e3_l.syntactic_eq(e3_r)?;
                if then_eq == else_eq { Some(then_eq) } else { None }
            }
            (WithTriggers(_trigs_l, e_l), WithTriggers(_trigs_r, e_r)) => e_l.syntactic_eq(e_r),
            (Bind(bnd_l, e_l), Bind(bnd_r, e_r)) => match (&bnd_l.x, &bnd_r.x) {
                (BndX::Quant(q_l, bnds_l, ..), BndX::Quant(q_r, bnds_r, ..)) => {
                    if q_l != q_r || bnds_l.len() != bnds_r.len() {
                        return None;
                    }
                    let e_l = cleanup_exp(e_l).ok()?;
                    let e_r = cleanup_exp(e_r).ok()?;
                    let mut free_vars = free_vars_exp(&e_l);
                    for b in bnds_l.iter() {
                        free_vars.remove(&b.name);
                    }
                    let mut substs = HashMap::new();
                    for (b_l, b_r) in bnds_l.iter().zip(bnds_r.iter()) {
                        if !types_equal(&b_l.a, &b_r.a) || free_vars.contains_key(&b_r.name) {
                            return None;
                        }
                        let var = SpannedTyped::new(&e_l.span, &b_r.a, Var(b_r.name.clone()));
                        substs.insert(b_l.name.clone(), var);
                    }
                    let empty_substs = HashMap::new();
                    let e_l = subst_exp(&empty_substs, &substs, &e_l);
                    def_eq(e_l.syntactic_eq(&e_r)?)
                }
                _ => def_eq(bnd_l.syntactic_eq(bnd_r)? && e_l.syntactic_eq(e_r)?),
            },
            (Interp(l), Interp(r)) => match (l, r) {
                (InterpExp::FreeVar(l), InterpExp::FreeVar(r)) => def_eq(l == r),
                (InterpExp::Seq(l), InterpExp::Seq(r)) => l.syntactic_eq(r),
                _ => None,
            },
            _ => None,
        }
    }
}

/*********************************************
 * Functionality needed to hash expressions  *
 *********************************************/

// Convenience function to simplify repetitive hashing behavior over an iterator.
fn hash_iter<H: Hasher, K: Hash, V>(
    state: &mut H,
    it: impl Iterator<Item = (K, V)>,
    f: impl Fn(&mut H, V),
) {
    it.for_each(|(k, v)| {
        k.hash(state);
        f(state, v);
    })
}

fn hash_exps<H: Hasher>(state: &mut H, exps: &Exps) {
    hash_iter(state, exps.iter().enumerate(), hash_exp)
}

fn hash_exps_vector<H: Hasher>(state: &mut H, exps: &Vector<Exp>) {
    hash_iter(state, exps.iter().enumerate(), hash_exp)
}

fn hash_trigs<H: Hasher>(state: &mut H, trigs: &Trigs) {
    hash_iter(state, trigs.iter().enumerate(), hash_exps)
}

fn hash_var_binders_typ<H: Hasher>(state: &mut H, bnds: &VarBinders<Typ>) {
    hash_iter(state, bnds.iter().map(|b| (&b.name, &b.a)), |st, v| v.hash(st))
}

fn hash_binders_exp<H: Hasher>(state: &mut H, bnds: &Binders<Exp>) {
    hash_iter(state, sorted_ctor_fields(bnds).into_iter().map(|b| (&b.name, &b.a)), hash_exp)
}

fn hash_var_binders_exp<H: Hasher>(state: &mut H, bnds: &VarBinders<Exp>) {
    hash_iter(state, bnds.iter().map(|b| (&b.name, &b.a)), hash_exp)
}

fn hash_bnd<H: Hasher>(state: &mut H, bnd: &Bnd) {
    use BndX::*;
    macro_rules! dohash {
        // See exact same macro in `hash_exp`
        ($($x:expr),* $(; $($f:ident($y:ident)),*)?) => {{
            $($x.hash(state);)*
            $($($f(state, $y);)*)?
        }}
    }
    match &bnd.x {
        Let(bnds) => dohash!(0; hash_var_binders_exp(bnds)),
        Quant(quant, bnds, _, _) => dohash!(1, quant, bnds.len()),
        Lambda(bnds, trigs) => dohash!(2; hash_var_binders_typ(bnds), hash_trigs(trigs)),
        Choose(bnds, trigs, e) => dohash!(3;
                    hash_var_binders_typ(bnds), hash_trigs(trigs), hash_exp(e)),
    }
}

fn hash_exp<H: Hasher>(state: &mut H, exp: &Exp) {
    use ExpX::*;
    macro_rules! dohash {
        // A simple macro to reduce the highly repetitive code. Use `dohash!(a, b; c(d), e(f))` to
        // hash components `a`, `b`, ... that implement `Hash`; The `c(d)`, `e(f)` components after
        // the semi-colon can be used for components that do not implement `Hash` but have an
        // equivalent function for them.
        //
        // TODO: Remove all the "equivalent functions" replacing them with wrapper structs
        // instead. It is not computationally different, but would allow cleaner code overall (eg:
        // auto-derive `hash_exps` from `hash_exp`)
        ($($x:expr),* $(; $($f:ident($y:ident)),*)?) => {{
            $($x.hash(state);)*
            $($($f(state, $y);)*)?
        }}
    }
    match &exp.x {
        Const(c) => dohash!(0, c),
        Var(id) => dohash!(1, id),
        VarLoc(id) => dohash!(2, id),
        VarAt(id, va) => dohash!(3, id, va),
        Loc(e) => dohash!(4; hash_exp(e)),
        Old(id, uid) => dohash!(5, id, uid),
        Call(fun, typs, exps) => dohash!(6, fun, typs; hash_exps(exps)),
        CallLambda(lambda, args) => {
            dohash!(7; hash_exp(lambda));
            hash_iter(state, args.iter().enumerate(), hash_exp);
        }
        Ctor(path, id, bnds) => dohash!(8, path, id; hash_binders_exp(bnds)),
        NullaryOpr(op) => dohash!(-1, op),
        Unary(op, e) => dohash!(9, op; hash_exp(e)),
        UnaryOpr(op, e) => dohash!(10, op; hash_exp(e)),
        Binary(op, e1, e2) => dohash!(11, op; hash_exp(e1), hash_exp(e2)),
        BinaryOpr(op, e1, e2) => dohash!(111, op; hash_exp(e1), hash_exp(e2)),
        If(e1, e2, e3) => dohash!(12; hash_exp(e1), hash_exp(e2), hash_exp(e3)),
        WithTriggers(trigs, e) => dohash!(13; hash_trigs(trigs), hash_exp(e)),
        Bind(bnd, e) => {
            dohash!(14; hash_bnd(bnd));
            // Alpha-equivalent quantifiers need identical hashes.
            if !matches!(&bnd.x, BndX::Quant(..)) {
                hash_exp(state, e);
            }
        }
        Interp(e) => {
            dohash!(15);
            match e {
                InterpExp::FreeVar(id) => dohash!(0, id),
                InterpExp::Seq(exps) => dohash!(1; hash_exps_vector(exps)),
                InterpExp::Closure(e, _ctx) => dohash!(2; hash_exp(e)),
                InterpExp::Array(exps) => dohash!(3; hash_exps_vector(exps)),
            }
        }
        StaticVar(f) => dohash!(16, f),
        ExecFnByName(fun) => {
            dohash!(17, fun);
        }
        ArrayLiteral(es) => dohash!(18; hash_exps(es)),
        FuelConst(i) => {
            dohash!(19, i);
        }
    }
}

/**********************
 * Utility functions  *
 **********************/

/// Truncate a u128 to a fixed width BigInt
fn u128_to_fixed_width(u: u128, width: u32) -> BigInt {
    match width {
        8 => BigInt::from_u8(u as u8),
        16 => BigInt::from_u16(u as u16),
        32 => BigInt::from_u32(u as u32),
        64 => BigInt::from_u64(u as u64),
        128 => BigInt::from_u128(u),
        _ => panic!("Unexpected fixed-width integer type U({})", width),
    }
    .unwrap()
}

/// Truncate an i128 to a fixed width BigInt
fn i128_to_fixed_width(i: i128, width: u32) -> BigInt {
    match width {
        8 => BigInt::from_i8(i as i8),
        16 => BigInt::from_i16(i as i16),
        32 => BigInt::from_i32(i as i32),
        64 => BigInt::from_i64(i as i64),
        128 => BigInt::from_i128(i),
        _ => panic!("Unexpected fixed-width integer type U({})", width),
    }
    .unwrap()
}

/// Truncate a u128 to an arch-specific BigInt, if possible
fn u128_to_arch_width(u: u128, arch: ArchWordBits) -> Option<BigInt> {
    match arch {
        ArchWordBits::Either32Or64 => {
            let v32 = u128_to_fixed_width(u, 32);
            let v64 = u128_to_fixed_width(u, 64);
            if v32 == v64 { Some(v32) } else { None }
        }
        ArchWordBits::Exactly(v) => Some(u128_to_fixed_width(u, v)),
    }
}

/// Truncate an i128 to an arch-specific BigInt, if possible
fn i128_to_arch_width(i: i128, arch: ArchWordBits) -> Option<BigInt> {
    match arch {
        ArchWordBits::Either32Or64 => {
            let v32 = i128_to_fixed_width(i, 32);
            let v64 = i128_to_fixed_width(i, 64);
            if v32 == v64 { Some(v32) } else { None }
        }
        ArchWordBits::Exactly(v) => Some(i128_to_fixed_width(i, v)),
    }
}

fn u128_to_width(u: u128, width: IntegerTypeBitwidth, arch: ArchWordBits) -> Option<BigInt> {
    match width {
        IntegerTypeBitwidth::Width(w) => Some(u128_to_fixed_width(u, w)),
        IntegerTypeBitwidth::ArchWordSize => u128_to_arch_width(u, arch),
    }
}

fn i128_to_width(i: i128, width: IntegerTypeBitwidth, arch: ArchWordBits) -> Option<BigInt> {
    match width {
        IntegerTypeBitwidth::Width(w) => Some(i128_to_fixed_width(i, w)),
        IntegerTypeBitwidth::ArchWordSize => i128_to_arch_width(i, arch),
    }
}

/// Displays data for profiling/debugging the interpreter
fn display_perf_stats(state: &State) {
    if state.perf {
        state.log(format!("\n{}\nPerformance Stats\n{}\n", "*".repeat(80), "*".repeat(80)));
        state.log(format!("Performed {} interpreter iterations", state.iterations));
        if state.enable_simplified_cache {
            let sum = state.ptr_hits + state.ptr_misses;
            let hit_perc = 100.0 * (state.ptr_hits as f64 / sum as f64);
            state.log(format!(
                "Simplified cache had {} hits out of {} ({:.1}%)",
                state.ptr_hits, sum, hit_perc
            ));
        } else {
            state.log("Simplified cache was disabled".to_string());
        }
        if state.enable_cache {
            let sum = state.cache_hits + state.cache_misses;
            let hit_perc = 100.0 * (state.cache_hits as f64 / sum as f64);
            state.log(format!(
                "Call result cache had {} hits out of {} ({:.1}%)",
                state.cache_hits, sum, hit_perc
            ));

            let mut cache_stats: Vec<(&Fun, usize)> =
                state.cache.iter().map(|(fun, vec)| (fun, vec.len())).collect();
            cache_stats.sort_by_key(|a| std::cmp::Reverse(a.1));
            for (fun, calls) in &cache_stats {
                state.log(format!("{:?} cached {} distinct invocations", fun.path, calls));
            }
        } else {
            state.log("Function-call cache was disabled".to_string());
        }
        state.log(format!("\nRaw call numbers:"));
        let mut fun_call_stats: Vec<(&Fun, _)> = state.fun_calls.iter().collect();
        fun_call_stats.sort_by(|a, b| b.1.cmp(&a.1));
        for (fun, count) in fun_call_stats {
            state.log(format!("{:?} called {} times", fun.path, count));
        }
    }
}

/***********************************************
 * Special handling for interpreting arrays    *
 ***********************************************/

#[derive(PartialEq, Eq, Debug, Clone, Copy, Hash)]
pub enum ArrayFn {
    View,
}

// TODO: Make the matching here more robust to changes in vstd
/// Identify array functions for which we provide custom interpretation
pub(crate) fn is_array_fn(fun: &Fun) -> Option<ArrayFn> {
    use ArrayFn::*;
    match path_as_vstd_name(&fun.path).as_ref().map(|x| x.as_str()) {
        Some("array::array_view") => Some(View),
        _ => None,
    }
}

/// Custom interpretation for array functions.
/// Expects to be called after is_array_fn has already identified
/// the relevant array function, and the args have already been simplified.
/// We still pass in the original Call Exp,
/// so that we can return it as a default if we encounter symbolic values
fn eval_array(
    ctx: &Ctx,
    _state: &mut State,
    array_fn: ArrayFn,
    exp: &Exp,
    args: &Exps,
) -> Result<Exp, VirErr> {
    use ExpX::*;
    use InterpExp::*;
    match &exp.x {
        Call(fun, typs, _old_args) => {
            use ArrayFn::*;
            match array_fn {
                View => {
                    let array_exp = &args[0];
                    match &array_exp.x {
                        Interp(Array(es)) => {
                            let im_vec: Vector<Exp> =
                                Vector::from_iter(es.iter().map(|e| e.clone()));
                            let inner_typ = match &*array_exp.typ {
                                TypX::Primitive(Primitive::Array, typs) => typs[0].clone(),
                                TypX::Decorate(_, _, t) => match &**t {
                                    TypX::Primitive(Primitive::Array, typs) => typs[0].clone(),
                                    _ => panic!(
                                        "Expected array_view with decorated argument to contain an array type.  Got: {:?}",
                                        array_exp.typ
                                    ),
                                },
                                _ => panic!(
                                    "Expected array_view to be called with an array or decorated type.  Got: {:?}",
                                    array_exp.typ
                                ),
                            };
                            let seq_type_path = crate::path!(CrateId::Vstd => "seq", "Seq");
                            let seq_typ = Arc::new(TypX::Datatype(
                                Dt::Path(seq_type_path),
                                Arc::new(vec![inner_typ]),
                                Arc::new(vec![]),
                            ));
                            let e = SpannedTyped::new(&exp.span, &seq_typ, Interp(Seq(im_vec)));
                            Ok(e)
                        }
                        // Symbolic array: return the partially simplified call
                        _ => Ok(SpannedTyped::new(
                            &exp.span,
                            &exp.typ,
                            Call(fun.clone(), typs.clone(), args.clone()),
                        )),
                    }
                }
            }
        }
        _ => panic!(
            "Expected array expression to be a Call.  Got {:} instead.",
            exp.x.to_user_string(&ctx.global)
        ),
    }
}

/// A string literal's view is its sequence of chars.
/// Without this, the literal stays symbolic, and recursive spec functions over its view
/// (e.g., `encode_utf8` in the spec for `str::len`) unfold forever.
fn eval_str_view(exp: &Exp, fun: &Fun, typs: &Typs, args: &Exps) -> Option<Exp> {
    if path_as_vstd_name(&fun.path).as_deref() != Some("view::View::view")
        || typs.len() != 1
        || !matches!(&*undecorate_typ(&typs[0]), TypX::Primitive(Primitive::StrSlice, _))
    {
        return None;
    }
    let ExpX::Const(Constant::StrSlice(s)) = &args.first()?.x else {
        return None;
    };
    let char_typ = Arc::new(TypX::Int(IntRange::Char));
    let chars = s
        .chars()
        .map(|c| SpannedTyped::new(&exp.span, &char_typ, ExpX::Const(Constant::Char(c))))
        .collect();
    Some(SpannedTyped::new(&exp.span, &exp.typ, ExpX::Interp(InterpExp::Seq(chars))))
}

/***********************************************
 * Special handling for interpreting sequences *
 ***********************************************/

#[derive(PartialEq, Eq, Debug, Clone, Copy, Hash)]
pub enum SeqFn {
    Empty,
    New,
    Push,
    Update,
    Subrange,
    Add,
    Len,
    Index,
    ExtEqual,
    Last,
}

// TODO: Make the matching here more robust to changes in vstd
/// Identify sequence functions for which we provide custom interpretation
pub(crate) fn is_sequence_fn(fun: &Fun) -> Option<SeqFn> {
    use SeqFn::*;
    match path_as_vstd_name(&fun.path).as_ref().map(|x| x.as_str()) {
        Some("seq::Seq::empty") => Some(Empty),
        Some("seq::Seq::new") => Some(New),
        Some("seq::Seq::push") => Some(Push),
        Some("seq::Seq::update") => Some(Update),
        Some("seq::Seq::subrange") => Some(Subrange),
        Some("seq::Seq::add") => Some(Add),
        Some("seq::Seq::len") => Some(Len),
        Some("seq::Seq::index") => Some(Index),
        Some("seq::Seq::ext_equal") => Some(ExtEqual),
        Some("seq::Seq::last") => Some(Last),
        _ => None,
    }
}

/// Functions that seq_to_sst may introduce, which pruning must keep
pub(crate) fn is_seq_to_sst_fun(fun: &Fun) -> bool {
    matches!(is_sequence_fn(fun), Some(SeqFn::Empty | SeqFn::Push))
        || matches!(is_array_fn(fun), Some(ArrayFn::View))
}

/// Convert an interpreter-internal sequence representation back into a
/// representation we can pass to AIR.  The algorithm follows the seq_internal
/// macro definition in vstd's seq.rs.
// TODO: More robust way of pointing to vstd's sequence functions
fn seq_to_sst(span: &Span, inner_typ: Typ, s: &Vector<Exp>) -> Result<Exp, VirErr> {
    let seq_type_path = crate::path!(CrateId::Vstd => "seq", "Seq");
    let seq_typ = Arc::new(TypX::Datatype(
        Dt::Path(seq_type_path),
        Arc::new(vec![inner_typ.clone()]),
        Arc::new(vec![]),
    ));
    let new_seq_exp = |e: ExpX| SpannedTyped::new(span, &seq_typ, e);
    if s.len() <= 1 {
        let typs = Arc::new(vec![inner_typ.clone()]);
        let fun_empty = crate::fun!(CrateId::Vstd => "seq", "Seq"; "empty");
        let fun_push = crate::fun!(CrateId::Vstd => "seq", "Seq"; "push");
        let empty =
            new_seq_exp(ExpX::Call(CallFun::Fun(fun_empty, None), typs.clone(), Arc::new(vec![])));
        let seq = s.iter().fold(empty, |acc, e| {
            let args = Arc::new(vec![acc, e.clone()]);
            new_seq_exp(ExpX::Call(CallFun::Fun(fun_push.clone(), None), typs.clone(), args))
        });
        Ok(seq)
    } else {
        // Describe the sequence in terms of a view on an array literal
        let fun_view = crate::fun!(CrateId::Vstd => "array"; "array_view");
        let array_len_typ = Arc::new(TypX::ConstInt(BigInt::from(s.len())));
        let array_typ = Arc::new(TypX::Primitive(
            Primitive::Array,
            Arc::new(vec![inner_typ.clone(), array_len_typ.clone()]),
        ));
        // Keep hidden variables hidden: this also runs during interpretation (a partially
        // simplified sequence), where a restored variable could be captured by a callee's
        // parameter of the same name. The final cleanup_exp restores them.
        let array = raw_array(span, array_typ, s);
        let array_view = new_seq_exp(ExpX::Call(
            CallFun::Fun(fun_view, None),
            Arc::new(vec![inner_typ.clone(), array_len_typ]),
            Arc::new(vec![array]),
        ));
        Ok(array_view)
    }
}

/// An array literal of type `arr_typ` with the given elements, as they are (no cleanup)
fn raw_array(span: &Span, arr_typ: Typ, arr: &Vector<Exp>) -> Exp {
    SpannedTyped::new(span, &arr_typ, ExpX::ArrayLiteral(Arc::new(arr.iter().cloned().collect())))
}

/// Convert an interpreter-internal array representation back into a
/// representation we can pass to AIR
fn array_to_sst(span: &Span, arr_typ: Typ, arr: &Vector<Exp>) -> Result<Exp, VirErr> {
    let exp_new = |e: ExpX| SpannedTyped::new(span, &arr_typ, e);
    let exps: Result<Vec<Exp>, VirErr> = arr.iter().map(|e| cleanup_exp(e)).collect();
    let exps = Arc::new(exps?);
    let exp = exp_new(ExpX::ArrayLiteral(exps));
    Ok(exp)
}

/// Custom interpretation for sequence functions.
/// Expects to be called after is_sequence_fn has already identified
/// the relevant sequence function.  We still pass in the original Call Exp,
/// so that we can return it as a default if we encounter symbolic values
fn eval_seq(
    ctx: &Ctx,
    state: &mut State,
    seq_fn: SeqFn,
    exp: &Exp,
    args: &Exps,
) -> Result<Exp, VirErr> {
    use ExpX::*;
    use InterpExp::*;
    match &exp.x {
        Call(fun, typs, _old_args) => {
            let exp_new = |e: ExpX| SpannedTyped::new(&exp.span, &exp.typ, e);
            let bool_new = |b: bool| Ok(exp_new(Const(Constant::Bool(b))));
            let int_new = |i: BigInt| Ok(exp_new(Const(Constant::Int(i))));
            let seq_new = |v| Ok(exp_new(Interp(Seq(v))));
            // If we can't make any progress at all, we return the partially simplified call
            let ok = Ok(exp_new(Call(fun.clone(), typs.clone(), args.clone())));
            // We made partial progress, so convert the internal sequence back to SST
            // and reassemble the call with the sequence in its original argument position.
            let ok_seq = |index: usize, seq: &Vector<Exp>| {
                let mut new_args = args.as_ref().clone();
                new_args[index] = seq_to_sst(&args[index].span, typs[0].clone(), &seq)?;
                let new_args = Arc::new(new_args);
                Ok(exp_new(Call(fun.clone(), typs.clone(), new_args)))
            };
            let get_int = |e: &Exp| match &e.x {
                Const(Constant::Int(index)) => match BigInt::to_usize(index) {
                    Some(i) => Some(i),
                    None => None,
                },
                _ => None,
            };
            use SeqFn::*;
            match seq_fn {
                Empty => seq_new(Vector::new()),
                New => {
                    match get_int(&args[0]) {
                        Some(len) => {
                            // Extract the lambda argument passed to Seq::new
                            let lambda = &args[1];
                            // Apply the lambda to each index of the new sequence
                            let vec: Result<Vec<Exp>, VirErr> = (0..len)
                                .map(|i| {
                                    let int_i = SpannedTyped::new(
                                        &exp.span,
                                        &int_typ(),
                                        Const(Constant::Int(BigInt::from(i))),
                                    );
                                    let args = Arc::new(vec![int_i]);
                                    let call = SpannedTyped::new(
                                        &exp.span,
                                        &typs[0],
                                        CallLambda(lambda.clone(), args),
                                    );
                                    eval_expr_internal(ctx, state, &call)
                                })
                                .collect();
                            let im_vec: Vector<Exp> = vec?.into_iter().collect();
                            seq_new(im_vec)
                        }
                        _ => ok,
                    }
                }
                Push => match &args[0].x {
                    Interp(Seq(s)) => {
                        let mut s = s.clone();
                        s.push_back(args[1].clone());
                        seq_new(s)
                    }
                    _ => ok,
                },
                Update => match &args[0].x {
                    Interp(Seq(s)) => match get_int(&args[1]) {
                        Some(index) if index < s.len() => {
                            let s = s.update(index, args[2].clone());
                            seq_new(s)
                        }
                        _ => ok_seq(0, &s),
                    },
                    _ => ok,
                },
                Subrange => match &args[0].x {
                    Interp(Seq(s)) => {
                        let start = get_int(&args[1]);
                        let end = get_int(&args[2]);
                        match (start, end) {
                            (Some(start), Some(end)) if start <= end && end <= s.len() => {
                                seq_new(s.clone().slice(start..end))
                            }
                            _ => ok_seq(0, &s),
                        }
                    }
                    _ => ok,
                },
                Add => match (&args[0].x, &args[1].x) {
                    (Interp(Seq(s1)), Interp(Seq(s2))) => {
                        let mut s = s1.clone();
                        s.append(s2.clone());
                        seq_new(s)
                    }
                    (_, Interp(Seq(s2))) => ok_seq(1, &s2),
                    (Interp(Seq(s1)), _) => ok_seq(0, &s1),
                    _ => ok,
                },
                Len => match &args[0].x {
                    Interp(Seq(s)) => int_new(BigInt::from_usize(s.len()).unwrap()),
                    _ => ok,
                },
                Index => match &args[0].x {
                    Interp(Seq(s)) => match &args[1].x {
                        Const(Constant::Int(index)) => match BigInt::to_usize(index) {
                            None => {
                                ctx.warning(
                                    &exp.span,
                                    &WarningAllow::AssertComputeUnsimplified,
                                    || "computation tried to index into a sequence using a value that does not fit into usize",
                                    |msg| state.msgs.push(msg),
                                );
                                ok_seq(0, &s)
                            }
                            Some(index) => {
                                if index < s.len() {
                                    Ok(s[index].clone())
                                } else {
                                    ctx.warning(
                                        &exp.span,
                                        &WarningAllow::AssertComputeUnsimplified,
                                        || "computation tried to index past the length of a sequence",
                                        |msg| state.msgs.push(msg),
                                    );
                                    ok_seq(0, &s)
                                }
                            }
                        },
                        _ => ok_seq(0, &s),
                    },
                    _ => ok,
                },
                ExtEqual => match (&args[0].x, &args[1].x) {
                    (Interp(Seq(l)), Interp(Seq(r))) => match l.syntactic_eq(r) {
                        None => {
                            let new_args = vec![
                                seq_to_sst(&args[0].span, typs[0].clone(), &l)?,
                                seq_to_sst(&args[1].span, typs[0].clone(), &r)?,
                            ];
                            let new_args = Arc::new(new_args);
                            Ok(exp_new(Call(fun.clone(), typs.clone(), new_args)))
                        }
                        Some(b) => bool_new(b),
                    },
                    (_, Interp(Seq(r))) => ok_seq(1, &r),
                    (Interp(Seq(l)), _) => ok_seq(0, &l),
                    _ => ok,
                },
                Last => match &args[0].x {
                    Interp(Seq(s)) => {
                        if s.len() > 0 {
                            Ok(s.last().unwrap().clone())
                        } else {
                            ok_seq(0, &s)
                        }
                    }
                    _ => ok,
                },
            }
        }
        _ => panic!(
            "Expected sequence expression to be a Call.  Got {:} instead.",
            exp.x.to_user_string(&ctx.global)
        ),
    }
}

/// Custom interpretation for array_index
fn eval_array_index(
    ctx: &Ctx,
    state: &mut State,
    exp: &Exp,
    arr: &Exp,
    index_exp: &Exp,
) -> Result<Exp, VirErr> {
    use ExpX::*;
    use InterpExp::*;
    let exp_new = |e: ExpX| SpannedTyped::new(&exp.span, &exp.typ, e);
    // If we can't make any progress at all, we return the partially simplified call
    let ok = Ok(exp_new(Binary(BinaryOp::Index(ArrayKind::Array), arr.clone(), index_exp.clone())));
    // For now, the only possible function is array_index
    match &arr.x {
        Interp(Array(s)) => match &index_exp.x {
            Const(Constant::Int(i)) => match BigInt::to_usize(i) {
                None => {
                    ctx.warning(
                        &exp.span,
                        &WarningAllow::AssertComputeUnsimplified,
                        || "computation tried to index into an array using a value that does not fit into usize",
                        |msg| state.msgs.push(msg),
                    );
                    ok
                }
                Some(index) => {
                    if index < s.len() {
                        Ok(s[index].clone())
                    } else {
                        ctx.warning(
                            &exp.span,
                            &WarningAllow::AssertComputeUnsimplified,
                            || "computation tried to index past the length of an array",
                            |msg| state.msgs.push(msg),
                        );
                        ok
                    }
                }
            },
            _ => ok,
        },
        _ => ok,
    }
}

/********************
 * Core interpreter *
 ********************/

/// Symbolically execute the expression as far as we can,
/// stopping when we hit a symbolic control-flow decision
/// Values cross scopes when a call binds its arguments in the callee's environment and when
/// the callee's result returns to the caller's. Evaluation turns every variable into its value
/// or a hidden `FreeVar`, so a variable in such a value escaped evaluation: the other scope
/// would take it to mean its own variable of that name (#3182, #3198). Fail rather than let
/// it cross. Only `Var` counts: it is the one form the interpreter resolves in its environment.
/// Triggers are skipped; they do not affect the meaning of an expression.
///
/// Expressions that contain no `Var` node at all are remembered in `state.closed`, so each
/// unfolding only walks the parts it newly built. The memo is keyed by pointer, and a memoized
/// expression has no `Var` node, so skipping it is correct in any scope.
fn check_closed(state: &mut State, value: &Exp, what: impl Fn() -> String) -> Result<(), VirErr> {
    use crate::sst_visitor::{Visitor, VisitorScopeMap, Walk};

    struct Checker<'a> {
        closed: &'a mut PtrSet<SpannedTyped<ExpX>>,
        scope_map: VisitorScopeMap,
        // number of `Var` nodes visited, bound or not
        var_nodes: u64,
        // the first variable not bound inside the value
        free: Option<UniqueIdent>,
    }

    impl<'a> Visitor<Walk, (), VisitorScopeMap> for Checker<'a> {
        fn scoper(&mut self) -> Option<&mut VisitorScopeMap> {
            Some(&mut self.scope_map)
        }

        // also covers the triggers of `WithTriggers`, which `visit_exp_rec` visits through this
        fn visit_triggers(&mut self, _trigs: &Trigs) -> Result<(), ()> {
            Ok(())
        }

        fn visit_exp(&mut self, exp: &Exp) -> Result<(), ()> {
            if self.closed.contains(exp) {
                return Ok(());
            }
            let before = self.var_nodes;
            if let ExpX::Var(x) = &exp.x {
                self.var_nodes += 1;
                if self.free.is_none() && !self.scope_map.contains_key(x) {
                    self.free = Some(x.clone());
                }
            }
            self.visit_exp_rec(exp)?;
            if self.var_nodes == before {
                self.closed.insert(exp);
            }
            Ok(())
        }
    }

    let mut checker = Checker {
        closed: &mut state.closed,
        scope_map: VisitorScopeMap::new(),
        var_nodes: 0,
        free: None,
    };
    checker.visit_exp(value).unwrap();
    match checker.free {
        None => Ok(()),
        Some(x) => Err(error(
            &value.span,
            format!(
                "internal error in assert_by_compute: the variable `{}` was left unevaluated in {}",
                x.0,
                what()
            ),
        )),
    }
}

fn fname(fun: &Fun) -> String {
    crate::ast_util::fun_as_friendly_rust_name(fun)
}

fn eval_expr_internal(ctx: &Ctx, state: &mut State, exp: &Exp) -> Result<Exp, VirErr> {
    state.iterations += 1;
    if state.iterations > ctx.max_iterations {
        return Err(error(&exp.span, "`assert_by_compute` timed out"));
    }
    if state.depth > ctx.max_depth {
        return Err(error(&exp.span, "`assert_by_compute` exceeded maximum recursion depth"));
    }
    state.check_time_warning(ctx);

    // Only render expressions when logging: they can grow large, and rendering isn't counted
    // towards the interpreter's limits
    if state.log.is_some() {
        state.log(format!(
            "{}Evaluating {:}",
            "\t".repeat(state.depth),
            exp.x.to_user_string(&ctx.global)
        ));
    }
    // No catch-all "return `exp` unchanged": an unevaluated `exp` may mention variables of the
    // current environment, which mean something else once the result leaves this scope
    // (#3198). Each arm that returns `exp` as is says why that is safe.
    let unchanged = || Ok(exp.clone());
    if state.enable_simplified_cache && state.simplified.contains(exp) {
        state.ptr_hits += 1;
        state
            .log(format!("{}=> already simplified as far as it will go", "\t".repeat(state.depth)));
        return Ok(exp.clone());
    }
    state.ptr_misses += 1;
    state.depth += 1;
    let exp_new = |e: ExpX| Ok(SpannedTyped::new(&exp.span, &exp.typ, e));
    let bool_new = |b: bool| exp_new(Const(Constant::Bool(b)));
    let int_new = |i: BigInt| exp_new(Const(Constant::Int(i)));
    let zero = int_new(BigInt::zero());
    use ExpX::*;
    let r = match &exp.x {
        Const(_) => unchanged(), // closed
        Var(id) => match state.env.get(id) {
            None => {
                state.log(format!("Failed to find a match for variable {:?}", id));
                // "Hide" the variable, so that we don't accidentally
                // mix free and bound variables while interpreting
                exp_new(Interp(InterpExp::FreeVar(id.clone())))
            }
            Some(e) => Ok(e.clone()),
        },
        NullaryOpr(op) => match op {
            crate::ast::NullaryOpr::ConstGeneric(typ) => match &**typ {
                TypX::ConstInt(i) => {
                    // Recursive definitions require const arguments to fit their declared type.
                    match crate::ast_util::int_range_from_type(&exp.typ) {
                        Some(IntRange::Int) => int_new(i.clone()),
                        Some(range) => {
                            let value = exp.new_x(Const(Constant::Int(i.clone())));
                            let clipped =
                                exp.new_x(Unary(UnaryOp::Clip { range, truncate: false }, value));
                            let value = eval_expr_internal(ctx, state, &clipped)?;
                            // a const generic mentions no variables
                            if matches!(&value.x, Const(Constant::Int(_))) {
                                Ok(value)
                            } else {
                                unchanged()
                            }
                        }
                        None => unchanged(),
                    }
                }
                TypX::ConstBool(b) => bool_new(*b),
                TypX::TypParam(id) => {
                    let var_id = VarIdent(id.clone(), VarIdentDisambiguate::TypParamBare);
                    exp_new(Interp(InterpExp::FreeVar(var_id)))
                }
                _ => unchanged(), // mentions types only
            },
            _ => unchanged(), // the other nullary operators mention no variables
        },
        Unary(op, e) => {
            use Constant::*;
            use UnaryOp::*;
            let e = eval_expr_internal(ctx, state, e)?;
            let ok = exp_new(Unary(*op, e.clone()));
            match &e.x {
                Const(Bool(b)) => {
                    // Explicitly enumerate UnaryOps, in case more are added
                    match op {
                        Not => bool_new(!b),
                        BitNot(..)
                        | Clip { .. }
                        | IntToReal
                        | RealToInt
                        | FloatToBits
                        | IeeeFloat(_)
                        | HeightTrigger
                        | Trigger(_)
                        | CoerceMode { .. }
                        | NewStrLit
                        | StrLen
                        | Length(..)
                        | CastToInteger
                        | MutRefCurrent
                        | MutRefFuture(_)
                        | MutRefFinal(_) => ok,
                        MustBeFinalized | UnaryOp::MustBeElaborated => {
                            panic!("Found MustBeFinalized op {:?} after calling finalize_exp", exp)
                        }
                    }
                }
                Const(Int(i)) => {
                    // Explicitly enumerate UnaryOps, in case more are added
                    match op {
                        BitNot(None) => match i.to_i128() {
                            Some(i) => int_new(BigInt::from_i128(!i).unwrap()),
                            None => ok,
                        },
                        BitNot(Some(w)) => match i.to_u128() {
                            Some(i) => match u128_to_width(!i, *w, ctx.arch) {
                                Some(i) => int_new(i),
                                None => ok,
                            },
                            None => ok,
                        },
                        Clip { range, truncate: _ } => {
                            let in_range =
                                |lower: BigInt, upper: BigInt| !(i < &lower || i > &upper);
                            let mut apply_range = |lower: BigInt, upper: BigInt| {
                                if !in_range(lower, upper) {
                                    ctx.warning(
                                        &exp.span,
                                        &WarningAllow::AssertComputeUnsimplified,
                                        || "computation clipped an integer that was out of range",
                                        |msg| state.msgs.push(msg),
                                    );
                                    ok.clone()
                                } else {
                                    // Use the type of clip, not the inner expression,
                                    // to reflect the type change imposed by clip
                                    Ok(SpannedTyped::new(&e.span, &exp.typ, e.x.clone()))
                                }
                            };
                            let apply_unicode_scalar_range = |state: &mut State| {
                                if !valid_unicode_scalar_bigint(i) {
                                    ctx.warning(
                                        &exp.span,
                                        &WarningAllow::AssertComputeUnsimplified,
                                        || "computation clipped an integer that was out of range",
                                        |msg| state.msgs.push(msg),
                                    );
                                    ok.clone()
                                } else {
                                    // Use the type of clip, not the inner expression,
                                    // to reflect the type change imposed by clip
                                    Ok(SpannedTyped::new(&e.span, &exp.typ, e.x.clone()))
                                }
                            };
                            match range {
                                IntRange::Int => ok,
                                IntRange::Nat => apply_range(BigInt::zero(), i.clone()),
                                IntRange::Char => apply_unicode_scalar_range(state),
                                IntRange::U(n) => {
                                    let u = apply_range(
                                        BigInt::zero(),
                                        (BigInt::one() << n) - BigInt::one(),
                                    );
                                    u
                                }
                                IntRange::I(n) => apply_range(
                                    -1 * (BigInt::one() << (n - 1)),
                                    (BigInt::one() << (n - 1)) - BigInt::one(),
                                ),
                                IntRange::USize => {
                                    let lower = BigInt::zero();
                                    let upper = |n| (BigInt::one() << n) - BigInt::one();
                                    match ctx.arch {
                                        ArchWordBits::Either32Or64 => {
                                            if in_range(lower.clone(), upper(32)) {
                                                // then must be in range of 64 too
                                                apply_range(lower, upper(32))
                                            } else {
                                                // may or may not be in range of 64, we must conservatively give up.
                                                ctx.warning(
                                                    &exp.span,
                                                    &WarningAllow::AssertComputeUnsimplified,
                                                    || "computation clipped an arch-dependent integer that was out of range",
                                                    |msg| state.msgs.push(msg),
                                                );
                                                ok.clone()
                                            }
                                        }
                                        ArchWordBits::Exactly(n) => apply_range(lower, upper(n)),
                                    }
                                }
                                IntRange::ISize => {
                                    let lower = |n| -1 * (BigInt::one() << (n - 1));
                                    let upper = |n| (BigInt::one() << (n - 1)) - BigInt::one();
                                    match ctx.arch {
                                        ArchWordBits::Either32Or64 => {
                                            if in_range(lower(32), upper(32)) {
                                                // then must be in range of 64 too
                                                apply_range(lower(32), upper(32))
                                            } else {
                                                // may or may not be in range of 64, we must conservatively give up.
                                                ctx.warning(
                                                    &exp.span,
                                                    &WarningAllow::AssertComputeUnsimplified,
                                                    || "computation clipped an arch-dependent integer that was out of range",
                                                    |msg| state.msgs.push(msg),
                                                );
                                                ok.clone()
                                            }
                                        }
                                        ArchWordBits::Exactly(n) => apply_range(lower(n), upper(n)),
                                    }
                                }
                            }
                        }
                        MustBeFinalized | UnaryOp::MustBeElaborated => {
                            panic!("Found MustBeFinalized op {:?} after calling finalize_exp", exp)
                        }
                        CastToInteger => Ok(e.clone()),
                        Not
                        | HeightTrigger
                        | Trigger(_)
                        | IntToReal
                        | RealToInt
                        | FloatToBits
                        | IeeeFloat(_)
                        | CoerceMode { .. }
                        | NewStrLit
                        | StrLen
                        | Length(..)
                        | MutRefCurrent
                        | MutRefFuture(_)
                        | MutRefFinal(_) => ok,
                    }
                }
                // !(!(e_inner)) == e_inner
                Unary(Not, e_inner) if matches!(op, Not) => Ok(e_inner.clone()),
                _ => ok,
            }
        }
        UnaryOpr(op, e) => {
            let e = eval_expr_internal(ctx, state, e)?;
            let ok = exp_new(UnaryOpr(op.clone(), e.clone()));
            use crate::ast::UnaryOpr::*;
            match op {
                Box(_) | Unbox(_) => {
                    panic!("Box/Unbox are added later; we shouldn't see them here")
                }
                HasType(_) => ok,
                IsVariant { datatype, variant } => match &e.x {
                    Ctor(dt, var, _) => bool_new(dt == datatype && var == variant),
                    _ => ok,
                },
                Field(f) => match &e.x {
                    Ctor(_dt, var, binders) if var == &f.variant => {
                        match binders.iter().position(|b| b.name == f.field) {
                            None => ok,
                            Some(i) => Ok(binders.get(i).unwrap().a.clone()),
                        }
                    }
                    _ => ok,
                },
                IntegerTypeBound(kind) => {
                    // We're about to take an exponent, so bound this
                    // by something reasonable.
                    match &e.x {
                        Const(Constant::Int(i)) => match i.to_u32() {
                            Some(i) if i <= 1024 => match kind {
                                IntegerTypeBoundKind::ArchWordBits => match ctx.arch {
                                    ArchWordBits::Exactly(b) => {
                                        int_new(BigInt::from_u32(b).unwrap())
                                    }
                                    _ => ok,
                                },
                                _ if i == 0 => int_new(BigInt::from_usize(0).unwrap()),
                                IntegerTypeBoundKind::UnsignedMax => {
                                    int_new(BigInt::from_usize(2).unwrap().pow(i) - 1)
                                }
                                IntegerTypeBoundKind::SignedMax => {
                                    int_new(BigInt::from_usize(2).unwrap().pow(i - 1) - 1)
                                }
                                IntegerTypeBoundKind::SignedMin => {
                                    int_new(-BigInt::from_usize(2).unwrap().pow(i - 1))
                                }
                            },
                            _ => ok,
                        },
                        _ => ok,
                    }
                }
                ToDyn(..) => ok,
                HasResolved(_) => ok,
                CustomErr(_) => Ok(e),
                AutoDecreases => Ok(e),
                AutoLoopEnsures => Ok(e),
                ProofNote(_) => Ok(e),
                LoopIsolationBoundary(_) => Ok(e),
            }
        }
        Binary(BinaryOp::Eq, e1, e2) if e1.definitely_eq(e2) => bool_new(true),
        Binary(BinaryOp::Ne, e1, e2) if e1.definitely_eq(e2) => bool_new(false),
        Binary(op, e1, e2) => {
            use BinaryOp::*;
            use Constant::*;
            // We initially evaluate only e1, since op may short circuit
            // e.g., x != 0 && y == 5 / x
            let e1 = eval_expr_internal(ctx, state, e1)?;
            // Create the default value with a possibly updated value for e2
            let ok_e2 = |e2: Exp| exp_new(Binary(*op, e1.clone(), e2.clone()));
            match op {
                And => match &e1.x {
                    Const(Bool(true)) => eval_expr_internal(ctx, state, e2),
                    Const(Bool(false)) => bool_new(false),
                    _ => {
                        let e2 = eval_expr_internal(ctx, state, e2)?;
                        match &e2.x {
                            Const(Bool(true)) => Ok(e1.clone()),
                            Const(Bool(false)) => bool_new(false),
                            _ => ok_e2(e2),
                        }
                    }
                },
                Or => match &e1.x {
                    Const(Bool(true)) => bool_new(true),
                    Const(Bool(false)) => eval_expr_internal(ctx, state, e2),
                    _ => {
                        let e2 = eval_expr_internal(ctx, state, e2)?;
                        match &e2.x {
                            Const(Bool(true)) => bool_new(true),
                            Const(Bool(false)) => Ok(e1.clone()),
                            _ => ok_e2(e2),
                        }
                    }
                },
                Xor => {
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    match (&e1.x, &e2.x) {
                        (Const(Bool(b1)), Const(Bool(b2))) => {
                            let r = (*b1 && !b2) || (!b1 && *b2);
                            bool_new(r)
                        }
                        (Const(Bool(true)), _) => exp_new(Unary(UnaryOp::Not, e2.clone())),
                        (Const(Bool(false)), _) => Ok(e2.clone()),
                        (_, Const(Bool(true))) => exp_new(Unary(UnaryOp::Not, e1.clone())),
                        (_, Const(Bool(false))) => Ok(e1.clone()),
                        _ => ok_e2(e2),
                    }
                }
                Implies => {
                    match &e1.x {
                        Const(Bool(true)) => eval_expr_internal(ctx, state, e2),
                        Const(Bool(false)) => bool_new(true),
                        _ => {
                            let e2 = eval_expr_internal(ctx, state, e2)?;
                            match &e2.x {
                                Const(Bool(true)) => bool_new(true),
                                Const(Bool(false)) =>
                                // Recurse in case we can simplify the new negation
                                {
                                    eval_expr_internal(
                                        ctx,
                                        state,
                                        &exp_new(Unary(UnaryOp::Not, e1.clone()))?,
                                    )
                                }
                                _ => ok_e2(e2),
                            }
                        }
                    }
                }
                Eq => {
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    match e1.syntactic_eq(&e2) {
                        None => ok_e2(e2),
                        Some(b) => bool_new(b),
                    }
                }
                Ne => {
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    match e1.syntactic_eq(&e2) {
                        None => ok_e2(e2),
                        Some(b) => bool_new(!b),
                    }
                }
                Inequality(op) => {
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    match (&e1.x, &e2.x) {
                        (Const(Int(i1)), Const(Int(i2))) => {
                            use InequalityOp::*;
                            let b = match op {
                                Le => i1 <= i2,
                                Ge => i1 >= i2,
                                Lt => i1 < i2,
                                Gt => i1 > i2,
                            };
                            bool_new(b)
                        }
                        _ => ok_e2(e2),
                    }
                }
                Arith(op) => {
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    use ArithOp::*;
                    match (&e1.x, &e2.x) {
                        // Ideal case where both sides are concrete
                        (Const(Int(i1)), Const(Int(i2))) => {
                            use ArithOp::*;
                            match op {
                                Add => int_new(i1 + i2),
                                Sub => int_new(i1 - i2),
                                Mul => int_new(i1 * i2),
                                EuclideanDiv => {
                                    if i2.is_zero() {
                                        ok_e2(e2) // Treat as symbolic instead of erroring
                                    } else {
                                        int_new(i1.div_euclid(i2))
                                    }
                                }
                                EuclideanMod => {
                                    if i2.is_zero() {
                                        ok_e2(e2) // Treat as symbolic instead of erroring
                                    } else {
                                        int_new(i1.rem_euclid(i2))
                                    }
                                }
                            }
                        }
                        // Special cases for certain concrete values
                        (Const(Int(i1)), _) if i1.is_zero() && matches!(op, Add) => Ok(e2.clone()),
                        (Const(Int(i1)), _) if i1.is_zero() && matches!(op, Mul) => zero,
                        (Const(Int(i1)), _) if i1.is_one() && matches!(op, Mul) => Ok(e2.clone()),
                        (_, Const(Int(i2))) if i2.is_zero() => {
                            use ArithOp::*;
                            match op {
                                Add | Sub => Ok(e1.clone()),
                                Mul => zero,
                                EuclideanDiv | EuclideanMod => {
                                    ok_e2(e2) // Treat as symbolic instead of erroring
                                }
                            }
                        }
                        (_, Const(Int(i2))) if i2.is_one() && matches!(op, EuclideanMod) => {
                            int_new(BigInt::zero())
                        }
                        (_, Const(Int(i2))) if i2.is_one() && matches!(op, Mul | EuclideanDiv) => {
                            Ok(e1.clone())
                        }
                        _ => {
                            match op {
                                // X - X => 0
                                ArithOp::Sub if e1.definitely_eq(&e2) => zero,
                                _ => ok_e2(e2),
                            }
                        }
                    }
                }
                Bitwise(op) => {
                    use BitwiseOp::*;
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    match (&e1.x, &e2.x) {
                        // Ideal case where both sides are concrete
                        (Const(Int(i1)), Const(Int(i2))) => match op {
                            BitXor => int_new(i1 ^ i2),
                            BitAnd => int_new(i1 & i2),
                            BitOr => int_new(i1 | i2),
                            Shr => match i2.to_u128() {
                                None => ok_e2(e2),
                                Some(i2) => int_new(i1 >> i2),
                            },
                            Shl(w, signed) => {
                                if *signed {
                                    match (i1.to_i128(), i2.to_u128()) {
                                        (Some(i1), Some(i2)) => {
                                            let i1_shifted =
                                                if i2 >= 128 { 0i128 } else { i1 << i2 };
                                            match i128_to_width(i1_shifted, *w, ctx.arch) {
                                                Some(i) => int_new(i),
                                                None => ok_e2(e2),
                                            }
                                        }
                                        _ => ok_e2(e2),
                                    }
                                } else {
                                    match (i1.to_u128(), i2.to_u128()) {
                                        (Some(i1), Some(i2)) => {
                                            let i1_shifted =
                                                if i2 >= 128 { 0u128 } else { i1 << i2 };
                                            match u128_to_width(i1_shifted, *w, ctx.arch) {
                                                Some(i) => int_new(i),
                                                None => ok_e2(e2),
                                            }
                                        }
                                        _ => ok_e2(e2),
                                    }
                                }
                            }
                        },
                        // Special cases for certain concrete values
                        (Const(Int(i)), _) | (_, Const(Int(i)))
                            if i.is_zero() && matches!(op, BitAnd) =>
                        {
                            zero
                        }
                        (Const(Int(i1)), _) if i1.is_zero() && matches!(op, BitOr) => {
                            Ok(e2.clone())
                        }
                        (_, Const(Int(i2))) if i2.is_zero() && matches!(op, BitOr) => {
                            Ok(e1.clone())
                        }
                        _ => {
                            match op {
                                // X ^ X => 0
                                BitXor if e1.definitely_eq(&e2) => zero,
                                // X & X = X, X | X = X
                                BitAnd | BitOr if e1.definitely_eq(&e2) => Ok(e1.clone()),
                                _ => ok_e2(e2),
                            }
                        }
                    }
                }
                Index(ArrayKind::Array) => {
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    eval_array_index(ctx, state, exp, &e1, &e2)
                }
                Index(ArrayKind::Slice)
                | HeightCompare { .. }
                | StrGetChar
                | RealArith(..)
                | IeeeFloat(_) => ok_e2(eval_expr_internal(ctx, state, e2)?),
            }
        }
        BinaryOpr(op, e1, e2) => {
            let e1 = eval_expr_internal(ctx, state, e1)?;
            let e2 = eval_expr_internal(ctx, state, e2)?;
            match op {
                crate::ast::BinaryOpr::ExtEq(..) => match e1.syntactic_eq(&e2) {
                    None => exp_new(BinaryOpr(op.clone(), e1.clone(), e2.clone())),
                    Some(b) => bool_new(b),
                },
            }
        }
        If(e1, e2, e3) => {
            let e1 = eval_expr_internal(ctx, state, e1)?;
            match &e1.x {
                Const(Constant::Bool(b)) => {
                    if *b {
                        eval_expr_internal(ctx, state, e2)
                    } else {
                        eval_expr_internal(ctx, state, e3)
                    }
                }
                _ => {
                    // We still try to simplify both branches, if we can
                    let e2 = eval_expr_internal(ctx, state, e2)?;
                    let e3 = eval_expr_internal(ctx, state, e3)?;
                    exp_new(If(e1, e2, e3))
                }
            }
        }
        Call(CallFun::Fun(fun, resolved_method), typs, args) => {
            // Resolve the implementation for evaluation, but preserve the original trait call
            // when returning a partially evaluated expression. AIR uses the trait declaration's
            // name and type arguments, not a separate function for the implementation.
            let (reduced_fun, reduced_typs) = resolve_call(fun, resolved_method, typs);
            if state.perf {
                // Record the call for later performance analysis
                match state.fun_calls.get_mut(reduced_fun) {
                    None => {
                        state.fun_calls.insert(reduced_fun.clone(), 1);
                    }
                    Some(count) => {
                        *count += 1;
                    }
                }
            }
            // Simplify arguments
            let new_args: Result<Vec<Exp>, VirErr> =
                args.iter().map(|e| eval_expr_internal(ctx, state, e)).collect();
            let new_args = Arc::new(new_args?);
            if let Some(e) = eval_str_view(exp, fun, typs, &new_args) {
                Ok(e)
            } else if let Some(array_fn) = is_array_fn(&reduced_fun) {
                eval_array(ctx, state, array_fn, exp, &new_args)
            } else if let Some(seq_fn) = is_sequence_fn(&reduced_fun) {
                eval_seq(ctx, state, seq_fn, exp, &new_args)
            } else {
                // Try to find the function's body
                match ctx.fun_ssts.get(reduced_fun) {
                    Some(func)
                        if func.x.axioms.spec_axioms.is_some() && func.x.kind.inline_okay() =>
                    {
                        let memoize = func.x.attrs.memoize;
                        match state.lookup_call(&reduced_fun, &reduced_typs, &new_args, memoize) {
                            Some(prev_result) => {
                                state.cache_hits += 1;
                                Ok(prev_result)
                            }
                            None => {
                                let typ_params = &func.x.typ_params;
                                let pars = &func.x.pars;
                                let spec_axioms = func.x.axioms.spec_axioms.as_ref().unwrap();
                                state.cache_misses += 1;
                                for a in new_args.iter() {
                                    check_closed(state, a, || {
                                        format!("an argument of `{}`", fname(reduced_fun))
                                    })?;
                                }
                                let mut env = Env::new();
                                let mut type_env = TypeEnv::new();
                                env.push_scope(true);
                                type_env.push_scope(true);
                                for (formal, actual) in pars.iter().zip(new_args.iter()) {
                                    let formal_id = formal.x.name.clone();
                                    env.insert(formal_id, actual.clone()).unwrap();
                                }
                                for (formal, actual) in typ_params.iter().zip(reduced_typs.iter()) {
                                    type_env.insert(formal.clone(), actual.clone()).unwrap();
                                }
                                // Proactively apply the type environment to the body.
                                // We don't do this for the variable environment, since
                                // the body might locally shadow some of the parameter names.
                                let empty_substs = HashMap::new();
                                let prev_env = std::mem::replace(&mut state.env, env);
                                // The function's definition only holds when its `when` condition
                                // holds, so only unfold the body if the condition simplifies to true
                                let when_holds = match &spec_axioms.decrease_when {
                                    None => true,
                                    Some(when) => {
                                        let when = subst_exp(type_env.map(), &empty_substs, when);
                                        let when = eval_expr_internal(ctx, state, &when)?;
                                        matches!(when.x, Const(Constant::Bool(true)))
                                    }
                                };
                                let result = if when_holds {
                                    let body = &spec_axioms.body_exp;
                                    let body = subst_exp(type_env.map(), &empty_substs, body);
                                    eval_expr_internal(ctx, state, &body)
                                } else {
                                    // return unevaluated call
                                    exp_new(Call(
                                        CallFun::Fun(fun.clone(), resolved_method.clone()),
                                        typs.clone(),
                                        new_args.clone(),
                                    ))
                                };
                                state.env = prev_env;
                                let result = result.and_then(|r| {
                                    check_closed(state, &r, || {
                                        format!("the result of `{}`", fname(reduced_fun))
                                    })
                                    .map(|_| r)
                                });
                                state.insert_call(
                                    reduced_fun,
                                    &reduced_typs,
                                    &new_args,
                                    &result.clone()?,
                                    memoize,
                                );
                                result
                            }
                        }
                    }
                    _ => {
                        // We don't have the body for this function, so we can't simplify further
                        exp_new(Call(
                            CallFun::Fun(fun.clone(), resolved_method.clone()),
                            typs.clone(),
                            new_args.clone(),
                        ))
                    }
                }
            }
        }
        Call(fun @ CallFun::Recursive(_), typs, args) => {
            // not unfolded, but the arguments must be evaluated in this environment
            let new_args: Result<Vec<Exp>, VirErr> =
                args.iter().map(|e| eval_expr_internal(ctx, state, e)).collect();
            exp_new(Call(fun.clone(), typs.clone(), Arc::new(new_args?)))
        }
        Call(fun @ CallFun::InternalFun(_), typs, args) => {
            let new_args: Result<Vec<Exp>, VirErr> =
                args.iter().map(|e| eval_expr_internal(ctx, state, e)).collect();
            let new_args = Arc::new(new_args?);
            exp_new(Call(fun.clone(), typs.clone(), new_args.clone()))
        }
        CallLambda(lambda, args) => {
            let lambda = eval_expr_internal(ctx, state, lambda)?;
            let new_args: Result<Vec<Exp>, VirErr> =
                args.iter().map(|e| eval_expr_internal(ctx, state, e)).collect();
            let new_args = Arc::new(new_args?);
            let ok = exp_new(CallLambda(lambda.clone(), new_args.clone()));
            match &lambda.x {
                Interp(InterpExp::Closure(lambda, context)) => match &lambda.x {
                    Bind(bnd, body) => match &bnd.x {
                        BndX::Lambda(bnds, _trigs) => {
                            let mut env = Env::new();
                            env.push_scope(true);
                            // Process the original context first, so formal args take precedence
                            context.iter().for_each(|(k, v)| {
                                env.insert(k.clone(), v.clone()).unwrap();
                            });
                            env.push_scope(true);
                            for (formal, actual) in bnds.iter().zip(new_args.iter()) {
                                check_closed(state, actual, || {
                                    "an argument of a closure".to_string()
                                })?;
                                let formal_id = formal.name.clone();
                                env.insert(formal_id, actual.clone()).unwrap();
                            }
                            let prev_env = std::mem::replace(&mut state.env, env);
                            let e = eval_expr_internal(ctx, state, body);
                            state.env = prev_env;
                            let e = e?;
                            check_closed(state, &e, || "the result of a closure".to_string())?;
                            Ok(e)
                        }
                        _ => panic!(
                            "Expected CallLambda's binder to contain a lambda.  Instead found {:?}",
                            bnd
                        ),
                    },
                    _ => ok,
                },
                _ => ok,
            }
        }
        Bind(bnd, e) => match &bnd.x {
            BndX::Let(bnds) => {
                state.env.push_scope(true);
                for b in bnds.iter() {
                    let id = b.name.clone();
                    let val = eval_expr_internal(ctx, state, &b.a)?;
                    state.env.insert(id, val).unwrap();
                }
                let e = eval_expr_internal(ctx, state, e);
                state.env.pop_scope();
                e
            }
            BndX::Lambda(_, _) => {
                let mut env = HashMap::new();
                env.extend(state.env.map().iter().map(|(k, v)| (k.clone(), v.clone())));
                exp_new(Interp(InterpExp::Closure(exp.clone(), env)))
            }
            BndX::Quant(quant_type, bnds, triggers, by_locals) => {
                let mut substs = HashMap::new();
                let bnds = Arc::new(
                    bnds.iter()
                        .map(|b| {
                            if b.name.0.ends_with("$compute") {
                                return b.clone();
                            }
                            // Binders may share a name (macro hygiene), so number each one
                            state.iterations += 1;
                            let id = VarIdent(
                                Arc::new(format!("{}$compute", b.name.0)),
                                VarIdentDisambiguate::VirSubst(state.iterations),
                            );
                            let val = SpannedTyped::new(&e.span, &b.a, Var(id.clone()));
                            substs.insert(b.name.clone(), val);
                            b.rename(id)
                        })
                        .collect::<Vec<_>>(),
                );
                let empty_substs = HashMap::new();
                let e = subst_exp(&empty_substs, &substs, e);
                state.env.push_scope(true);
                for b in bnds.iter() {
                    let id = b.name.clone();
                    let val =
                        SpannedTyped::new(&e.span, &b.a, Interp(InterpExp::FreeVar(id.clone())));
                    state.env.insert(id, val).unwrap();
                }
                let triggers = Arc::new(
                    triggers
                        .iter()
                        .map(|trig| {
                            let trig: Vec<Exp> =
                                trig.iter().map(|e| subst_exp(&empty_substs, &substs, e)).collect();
                            subst_env_into_trigger(&state.env, &trig)
                        })
                        .collect(),
                );
                let bnd = crate::def::Spanned::new(
                    bnd.span.clone(),
                    BndX::Quant(*quant_type, bnds.clone(), triggers, by_locals.clone()),
                );
                let e = eval_expr_internal(ctx, state, &e)?;
                state.env.pop_scope();
                if let ExpX::Const(Constant::Bool(_)) = e.x {
                    // We simplified the body so far that we can eliminate the quantifier too
                    Ok(e)
                } else {
                    // Restore the quantifier with a (hopefully) simpler body
                    exp_new(Bind(bnd.clone(), e))
                }
            }
            BndX::Choose(..) => {
                let free_vars = free_vars_exp(exp);
                if free_vars.is_empty() {
                    unchanged() // closed
                } else {
                    let substs: Result<HashMap<UniqueIdent, Exp>, VirErr> = free_vars
                        .keys()
                        .filter_map(|id| {
                            state.env.get(id).map(|e| cleanup_exp(e).map(|e| (id.clone(), e)))
                        })
                        .collect();
                    let e = subst_exp(&HashMap::new(), &substs?, exp);
                    let substs = free_vars_exp(&e)
                        .into_iter()
                        .map(|(id, typ)| {
                            let var = SpannedTyped::new(
                                &exp.span,
                                &typ,
                                Interp(InterpExp::FreeVar(id.clone())),
                            );
                            (id, var)
                        })
                        .collect();
                    Ok(subst_exp(&HashMap::new(), &substs, &e))
                }
            }
        },
        Ctor(path, id, bnds) => {
            let new_bnds: Result<Vec<Binder<Exp>>, VirErr> = bnds
                .iter()
                .map(|b| {
                    let name = b.name.clone();
                    let a = eval_expr_internal(ctx, state, &b.a)?;
                    Ok(Arc::new(BinderX { name, a }))
                })
                .collect();
            let new_bnds = new_bnds?;
            exp_new(Ctor(path.clone(), id.clone(), Arc::new(new_bnds)))
        }
        ArrayLiteral(exprs) => {
            let new_exprs: Result<Vec<Exp>, VirErr> =
                exprs.iter().map(|e| eval_expr_internal(ctx, state, e)).collect();
            let im_vec: Vector<Exp> = new_exprs?.into_iter().collect();
            exp_new(Interp(InterpExp::Array(im_vec)))
        }
        Interp(e) => match e {
            // already evaluated: a hidden variable, or a value whose free variables are hidden
            // (a closure carries its own environment)
            InterpExp::FreeVar(_) => unchanged(),
            InterpExp::Seq(_) => unchanged(),
            InterpExp::Closure(_, _) => unchanged(),
            InterpExp::Array(_) => unchanged(),
        },
        WithTriggers(triggers, body) => {
            let triggers = Arc::new(
                triggers.iter().map(|trig| subst_env_into_trigger(&state.env, trig)).collect(),
            );
            let body = eval_expr_internal(ctx, state, body)?;
            exp_new(WithTriggers(triggers, body))
        }
        // Ignored by the interpreter at present (i.e., treated as symbolic). The interpreter
        // never looks these up in its environment, and none can occur in a spec function's
        // body, so each comes from the assertion itself (perhaps inside a closure written
        // there) and keeps its meaning wherever evaluation moves it.
        VarAt(..) | VarLoc(..) | Loc(..) | Old(..) | StaticVar(..) => unchanged(),
        ExecFnByName(_) => unchanged(), // closed
        FuelConst(_) => unchanged(),    // closed
    };
    let res = r?;
    state.depth -= 1;
    if state.log.is_some() {
        state.log(format!("{}=> {:}", "\t".repeat(state.depth), res.x.to_user_string(&ctx.global)));
    }
    if state.enable_simplified_cache {
        state.simplified.insert(&res);
    }
    Ok(res)
}

fn cleanup_seq(span: &Span, typ: Typ, v: &Vector<Exp>) -> Result<Exp, VirErr> {
    match &*typ {
        TypX::Datatype(_, typs, _) => {
            // Grab the type the sequence holds
            let inner_type = typs[0].clone();
            // Clean up any nested Interp nodes in the sequence elements
            let cleaned: Result<Vector<Exp>, VirErr> = v.iter().map(|e| cleanup_exp(e)).collect();
            // Convert back to a standard SST representation
            seq_to_sst(span, inner_type.clone(), &cleaned?)
        }
        _ => Err(crate::messages::internal_error(
            &span,
            format!("expected to find a sequence type but found: {:?}", typ),
        )),
    }
}

fn cleanup_array(span: &Span, typ: Typ, v: &Vector<Exp>) -> Result<Exp, VirErr> {
    array_to_sst(span, typ.clone(), v)
}

/// Restore the free variables we hid during interpretation
/// and any sequence expressions we partially simplified during interpretation
fn cleanup_exp(exp: &Exp) -> Result<Exp, VirErr> {
    crate::sst_visitor::map_exp_visitor_result(exp, &mut |e| match &e.x {
        ExpX::Interp(InterpExp::FreeVar(v)) => {
            let x = if v.1 == VarIdentDisambiguate::TypParamBare {
                ExpX::NullaryOpr(crate::ast::NullaryOpr::ConstGeneric(Arc::new(TypX::TypParam(
                    v.0.clone(),
                ))))
            } else {
                ExpX::Var(v.clone())
            };
            Ok(e.new_x(x))
        }
        ExpX::Interp(InterpExp::Array(v)) => cleanup_array(&e.span, e.typ.clone(), v),
        ExpX::Interp(InterpExp::Seq(v)) => cleanup_seq(&e.span, e.typ.clone(), v),
        ExpX::Interp(InterpExp::Closure(..)) => Err(error(
            &e.span,
            "Verus does not currently support proof by computation that includes a closure literal that isn't applied",
        )),
        _ => Ok(e.clone()),
    })
}

enum SimplificationResult {
    /// Expression evaluated to true.
    True,
    /// Expression evaluated to false.
    /// If the optional argument is given, then it is equivalent
    /// to the original and also simplifies to 'false'.
    False(Option<Exp>),
    /// Expression evaluates to something that we can't simplify
    /// further via the interpreter.
    Complex(Exp),
}

/// Evaluate the result
///
/// Includes a special case when the top-level operation is a binary op.
/// For example, if the user tries to prove `a == b`, and it evaluates
/// to `7 == 5` which evaluates to false, we return
///     SimplificationResult::False(Some(`7 == 5`))
/// This lets the caller report a nicer error message
fn eval_expr_top(ctx: &Ctx, state: &mut State, exp: &Exp) -> Result<SimplificationResult, VirErr> {
    use BinaryOp::*;
    use ExpX::*;
    match &exp.x {
        Binary(Eq, e1, e2) if e1.definitely_eq(e2) => Ok(SimplificationResult::True),
        Binary(Ne, e1, e2) if e1.definitely_eq(e2) => {
            Ok(SimplificationResult::False(Some(exp.clone())))
        }
        Binary(op @ (Eq | Ne | Inequality(_)), e1, e2) => {
            let e1 = eval_expr_internal(ctx, state, e1)?;
            let e2 = eval_expr_internal(ctx, state, e2)?;

            let simpl_exp = exp.new_x(Binary(*op, e1, e2));

            // This should only take one step to simplify the binary expression
            let final_exp = eval_expr_internal(ctx, state, &simpl_exp)?;

            if let ExpX::Const(Constant::Bool(b)) = final_exp.x {
                if b {
                    Ok(SimplificationResult::True)
                } else {
                    Ok(SimplificationResult::False(Some(simpl_exp)))
                }
            } else {
                Ok(SimplificationResult::Complex(final_exp))
            }
        }
        _ => {
            let final_exp = eval_expr_internal(ctx, state, exp)?;
            if let ExpX::Const(Constant::Bool(b)) = final_exp.x {
                if b {
                    Ok(SimplificationResult::True)
                } else {
                    Ok(SimplificationResult::False(None))
                }
            } else {
                Ok(SimplificationResult::Complex(final_exp))
            }
        }
    }
}

/// We run the interpreter on a separate thread, so that we can give it a larger-than-default stack
fn eval_expr_launch(
    global: &GlobalCtx,
    current_fun: Option<Fun>,
    exp: Exp,
    fun_ssts: &HashMap<Fun, FunctionSst>,
    rlimit: f32,
    arch: ArchWordBits,
    mode: ComputeMode,
    log: &mut Option<File>,
    quiet: bool,
) -> Result<(Exp, Vec<Message>), VirErr> {
    let env = ScopeMap::new();
    let cache = HashMap::new();
    let logging = log.is_some();
    let msgs = Vec::new();
    let now = Instant::now();
    let mut state = State {
        depth: 0,
        env,
        iterations: 1,
        msgs,
        log: log.take(),
        perf: logging,
        cache,
        enable_cache: true,
        cache_hits: 0,
        cache_misses: 0,
        simplified: PtrSet::new(),
        closed: PtrSet::new(),
        enable_simplified_cache: false,
        ptr_hits: 0,
        ptr_misses: 0,
        fun_calls: HashMap::new(),
        start_time: now,
        last_warning_time: now,
    };
    // Don't run for too long
    let max_iterations = (rlimit as f64 * RLIMIT_MULTIPLIER as f64) as u64;
    // Calculate max recursion depth as a fraction of rlimit
    let max_depth = (rlimit as f64 * DEPTH_LIMIT_MULTIPLIER as f64) as usize;
    let ctx = Ctx {
        fun_ssts: &fun_ssts,
        max_iterations,
        max_depth,
        arch,
        global,
        current_fun,
        report_long_running: global.report_long_running,
    };
    let result = eval_expr_top(&ctx, &mut state, &exp)?;
    display_perf_stats(&state);
    if let Some(state_log) = state.log {
        log.replace(state_log);
    }

    match result {
        SimplificationResult::True => {
            return Ok((crate::sst_util::sst_bool(&exp.span, true), state.msgs));
        }
        SimplificationResult::False(None) => {
            if quiet {
                return Ok((crate::sst_util::sst_bool(&exp.span, false), state.msgs));
            } else {
                return Err(error(&exp.span, "expression simplifies to false"));
            }
        }
        SimplificationResult::False(Some(small_exp)) => {
            let small_exp = cleanup_exp(&small_exp)?;
            if quiet {
                return Ok((crate::sst_util::sst_bool(&exp.span, false), state.msgs));
            } else {
                return Err(error(
                    &exp.span,
                    format!(
                        "expression simplifies to `{}`, which evaluates to false",
                        small_exp.x.to_user_string(&ctx.global)
                    ),
                ));
            }
        }
        SimplificationResult::Complex(res) => match mode {
            ComputeMode::Z3 => {
                let res = cleanup_exp(&res)?;
                // Send partial result to Z3
                if exp.definitely_eq(&res) {
                    ctx.warning(
                        &exp.span,
                        &WarningAllow::AssertComputeUnsimplified,
                        || {
                            format!(
                                "failed to simplify expression <<{}>> before sending to Z3",
                                exp.x.to_user_string(&ctx.global),
                            )
                        },
                        |msg| state.msgs.push(msg),
                    );
                }
                Ok((res, state.msgs))
            }
            ComputeMode::ComputeOnly => {
                // Proof must succeed purely through computation
                let res = cleanup_exp(&res)?;
                Err(error(
                    &exp.span,
                    &format!(
                        "`assert_by_compute_only` failed to simplify down to true; instead got: {}",
                        res.x.to_user_string(&ctx.global)
                    )
                    .to_string(),
                ))
            }
        },
    }
}

/// Symbolically evaluate an expression, simplifying it as much as possible
pub fn eval_expr<D>(
    ctx: &crate::context::Ctx,
    exp: &Exp,
    diagnostics: Option<&D>,
    fun_ssts: SstMap,
    rlimit: f32,
    arch: ArchWordBits,
    mode: ComputeMode,
    log: &mut Option<File>,
) -> Result<Exp, VirErr>
where
    D: air::messages::Diagnostics + ?Sized,
{
    // Make a new global so we can move it into the new thread
    let global = ctx.global.from_self_with_log(ctx.global.interpreter_log.clone());
    let current_fun = ctx.fun.as_ref().map(|f| f.current_fun.clone());

    let builder =
        thread::Builder::new().name("interpreter".to_string()).stack_size(1024 * 1024 * 1024); // 1 GB
    let mut taken_log = log.take();
    let quiet = diagnostics.is_none();
    let (taken_log, res) = {
        let handler = {
            // Create local versions that we own and hence can pass to the closure
            let exp = exp.clone();
            builder
                .spawn(move || {
                    let res = eval_expr_launch(
                        &global,
                        current_fun,
                        exp,
                        &*fun_ssts,
                        rlimit,
                        arch,
                        mode,
                        &mut taken_log,
                        quiet,
                    );
                    (taken_log, res)
                })
                .unwrap()
        };
        handler.join().unwrap()
    };
    *log = taken_log;
    let (e, msgs) = res?;
    if let Some(diagnostics) = diagnostics {
        msgs.iter().for_each(|m| diagnostics.report(&m.clone().to_any()));
    }
    Ok(e)
}

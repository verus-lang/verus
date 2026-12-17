use crate::ast::{
    AssertQueryMode, AutospecUsage, BinaryOp, ByRef, CallTarget, CallTargetKind, CtorUpdateTail,
    DeclProph, Dt, Expr, ExprX, FieldOpr, Fun, Function, FunctionKind, FunctionStub, InvAtomicity,
    ItemKind, Label, LogicalOp, LoopSource, Mode, ModeCoercion, MoveExecToProofOkay, MultiOp,
    MutRefFutureSourceName, OverflowBehavior, Path, Pattern, PatternBinding, PatternX, Place,
    PlaceX, ReadKind, SpannedTyped, Stmt, StmtX, Typ, TypDecoration, TypX, UnaryOp, UnaryOpr,
    UnfinalizedReadKind, UnwindSpec, VarIdent, VirErr,
};
use crate::ast_util::{
    get_field, is_unit, path_as_vstd_name, place_to_friendly_string, typ_to_diagnostic_str,
};
use crate::def::{Spanned, user_local_name};
use crate::messages::{Span, error, internal_error};
use crate::messages::{error_bare, error_with_label};
use crate::resolution_inference::ResolutionInfo;
use crate::traits::{DemoteTraitLookup, method_if_not_demoted};
use crate::util::vec_map_result;
use crate::well_formed::WfLookup;
use air::scope_map::ScopeMap;
use std::collections::{HashMap, HashSet};
use std::mem::swap;
use std::rc::Rc;
use std::sync::Arc;

// Exec <= Proof <= Spec
pub fn mode_le(m1: Mode, m2: Mode) -> bool {
    match (m1, m2) {
        (_, Mode::Spec) => true,
        (Mode::Exec, _) => true,
        _ if m1 == m2 => true,
        _ => false,
    }
}

// least upper bound
pub fn mode_join(m1: Mode, m2: Mode) -> Mode {
    match (m1, m2) {
        (_, Mode::Spec) => Mode::Spec,
        (Mode::Spec, _) => Mode::Spec,
        (Mode::Exec, m) => m,
        (m, Mode::Exec) => m,
        (Mode::Proof, Mode::Proof) => Mode::Proof,
    }
}

// least upper bound
pub fn mode_meet(m1: Mode, m2: Mode) -> Mode {
    match (m1, m2) {
        (_, Mode::Exec) => Mode::Exec,
        (Mode::Exec, _) => Mode::Exec,
        (Mode::Spec, m) => m,
        (m, Mode::Spec) => m,
        (Mode::Proof, Mode::Proof) => Mode::Proof,
    }
}

#[derive(Clone, Debug)]
enum Proph {
    No,
    Yes(ProphReason),
}

#[derive(Clone, Debug)]
enum ProphVar {
    No,
    Yes(ProphVarReason),
}

#[derive(Clone, Debug)]
struct ProphReason {
    span: Span,
    kind: ProphReasonKind,
}

#[derive(Clone, Debug)]
enum ProphReasonKind {
    MutRefFuture(MutRefFutureSourceName),
    AfterBorrow,
    HasResolved,
    ClosureSpecFun(&'static str),
    SpecFunction(Span),
    SpecConst(Span),
    Var(VarIdent, ProphVarReason),
}

#[derive(Clone, Debug)]
enum ProphVarReason {
    Explicit(Span),
    Inferred(Rc<ProphReason>),
}

#[derive(Clone, Copy)]
enum NoProphReason {
    NonPropheticSpecFnBody,
    Return,
    ExecFnCall,
    ProofFnCall,
    DecreasesClause,
    NonSpecDecl,
    AssignToNonProphPlace,
    MutBorrow,
    Index,
    LoopCondition,
    GhostWrap,
    TrackedWrap,
    LetElse,
    OpenInvariantArg,
    ShrRefStructWrap,
}

#[derive(Clone, Copy)]
enum OuterProphReason {
    ExecFnCall,
    ProofFnCall,
    AssignToNonProphPlace,
    MutBorrow,
    Loop,
    BreakableBlock,
    Return,
    Break,
    Continue,
    OpenInvariant,
    OpenAtomicUpdate,
    Update,
    NonSpecClosure,
    LetElse,
    ShrRefStructWrap,
}

impl Proph {
    fn join(self, other: Proph) -> Proph {
        match (self, other) {
            (Proph::No, other) => other,
            (other, Proph::No) => other,
            (Proph::Yes(r1), Proph::Yes(r2)) => {
                // Prioritize the simpler reason
                if matches!(r1.kind, ProphReasonKind::Var(..))
                    && !matches!(r2.kind, ProphReasonKind::Var(..))
                {
                    Proph::Yes(r2)
                } else {
                    Proph::Yes(r1)
                }
            }
        }
    }

    fn check(&self, span: &Span, reason: NoProphReason) -> Result<(), VirErr> {
        let Proph::Yes(proph_reason) = self else {
            return Ok(());
        };
        let (reason_str, short) = match reason {
            NoProphReason::NonPropheticSpecFnBody => ("body of non-prophetic spec function", ""),
            NoProphReason::Return => ("return value", "this return value"),
            NoProphReason::ExecFnCall => ("argument to exec-mode function", "this argument"),
            NoProphReason::ProofFnCall => {
                ("argument to proof-mode function with tracked parameters", "this argument")
            }
            NoProphReason::DecreasesClause => ("`decreases` clause", "this decreases-measure"),
            NoProphReason::NonSpecDecl => ("declaration of non-ghost variables", "this expression"),
            NoProphReason::MutBorrow => ("mutable borrow", "this operand"),
            NoProphReason::Index => ("index into array or slice", "index"),
            NoProphReason::LoopCondition => ("loop condition", "this condition"),
            NoProphReason::GhostWrap => ("`Ghost` wrapper", "operand of this wrapper"),
            NoProphReason::TrackedWrap => ("`Tracked` wrapper", "operand of this wrapper"),
            NoProphReason::LetElse => ("let-else statement", "this matched expression"),
            NoProphReason::OpenInvariantArg => ("invariant statement", "this operand"),
            NoProphReason::AssignToNonProphPlace => {
                ("assignment to non-prophetic location", "this expression")
            } //NoProphReason::AssignToNonProphSpecPlace => "assignment to ghost location that is not marked prophetic",
            //NoProphReason::AssignToNonSpecPlace => "assignment to non-ghost location",
            NoProphReason::ShrRefStructWrap => ("`shr_ref_struct_wrap`", "this operand"),
        };
        let mut err = error(span, format!("prophetic value not allowed for {:}", reason_str));
        err = proph_reason.annotate_err(err);
        if !short.is_empty() {
            err = err.primary_label(span, format!("{:} is expected to be non-prophetic", short));
        }
        match reason {
            NoProphReason::NonPropheticSpecFnBody => {
                err = err.help("consider marking this function prophetic with the `#[verifier::prophetic]` attribute");
            }
            //NoProphReason::AssignToNonProphSpecPlace => {
            //    err = err.help("consider annotating the declaration of this variable with the `#[verifier::prophetic]` attribute");
            //}
            NoProphReason::DecreasesClause => {
                err = err.help("prophetic values cannot soundly be used for termination reasoning because they are not bounded a priori");
            }
            _ => {}
        }
        Err(err)
    }

    fn outer_check(&self, span: &Span, reason: OuterProphReason) -> Result<(), VirErr> {
        let Proph::Yes(proph_reason) = self else {
            return Ok(());
        };
        let reason_str = match reason {
            OuterProphReason::ExecFnCall => "call to exec-mode function",
            OuterProphReason::ProofFnCall => "call to proof-mode function with tracked parameters",
            OuterProphReason::AssignToNonProphPlace => "assignment to non-prophetic location",
            OuterProphReason::MutBorrow => "mutable borrow",
            OuterProphReason::Loop => "loop",
            OuterProphReason::BreakableBlock => "breakable block",
            OuterProphReason::Return => "return",
            OuterProphReason::Break => "break",
            OuterProphReason::Continue => "continue",
            OuterProphReason::OpenInvariant => "opening an invariant",
            OuterProphReason::OpenAtomicUpdate => "opening an atomic update",
            OuterProphReason::Update => "update function call",
            OuterProphReason::NonSpecClosure => "closure",
            OuterProphReason::LetElse => "let-else statement",
            OuterProphReason::ShrRefStructWrap => "`shr_ref_struct_wrap` operator",
        };
        let mut err = error_with_label(
            span,
            format!("{:} cannot occur in prophecy-conditional context", reason_str),
            "this operation cannot be performed conditionally when the condition depends on a prophecy",
        );
        err = proph_reason.annotate_err(err);
        Err(err)
    }

    fn to_inferred_proph_var(&self) -> ProphVar {
        match self {
            Proph::No => ProphVar::No,
            Proph::Yes(reason) => ProphVar::Yes(ProphVarReason::Inferred(Rc::new(reason.clone()))),
        }
    }
}

/// For any expression that can't be allowed in prophecy-conditional context
/// i.e., if it should be an error to do this:
/// ```
/// if proph_value() {
///    e;
/// }
/// ```
/// Then either this function should return a reason, OR it needs to be checked as part
/// of the main `check_expr` function.
///
/// When in doubt, make it an error.
///
/// The main purpose of splitting this function out is to make it easy to add a check when
/// someone adds a new variant to ExprX
fn outer_reason_by_expr_kind(e: &Expr) -> Option<OuterProphReason> {
    match &e.x {
        ExprX::Const(_)
            | ExprX::Var(_)
            | ExprX::VarAt(..)
            | ExprX::ConstVar(..)
            | ExprX::StaticVar(..)
            | ExprX::Call {..} // requires more complex checks
            | ExprX::Ctor(..)
            | ExprX::NullaryOpr(_)
            | ExprX::Unary(..)
            | ExprX::UnaryOpr(..)
            | ExprX::Logical(..)
            | ExprX::Binary(..)
            | ExprX::BinaryOpr(..)
            | ExprX::Multi(..)
            | ExprX::Quant(..)
            | ExprX::Closure(..)
            | ExprX::ArrayLiteral(_)
            | ExprX::ExecFnByName(_)
            | ExprX::Choose { .. }
            | ExprX::WithTriggers { .. }
            | ExprX::Assign { .. } // requires more complex checks
            | ExprX::Fuel(..)
            | ExprX::RevealString(..)
            | ExprX::RevealByteString(..)
            | ExprX::Header(..)
            | ExprX::AssertAssume { .. }
            | ExprX::AssertAssumeUserDefinedTypeInvariant { .. }
            | ExprX::AssertBy { .. }
            | ExprX::AssertQuery { .. }
            | ExprX::AssertCompute { .. }
            | ExprX::If(..)
            | ExprX::Match(..)
            | ExprX::Ghost { .. }
            | ExprX::ProofInSpec(..)
            | ExprX::Block(..)
            | ExprX::AirStmt(..)
            | ExprX::NeverToAny(..)
            | ExprX::Nondeterministic
            | ExprX::EvalAndResolve(..)
            | ExprX::ReadPlace(..)
            | ExprX::MatchGuardFreeze(..)
            // all borrow types checked in the main function
            | ExprX::ImplicitReborrowOrSpecRead(..)
            | ExprX::BorrowMut(..)
            | ExprX::BorrowMutTracked(..)
            | ExprX::TwoPhaseBorrowMut(..)
            | ExprX::AtomicUpdateInitDummy
            | ExprX::Atomically(..)
            | ExprX::InvMask(..)
            | ExprX::Old(..)
            | ExprX::ForcePureAndNonProphetic(..)
            | ExprX::Await(..)
        => None,
        ExprX::NonSpecClosure { .. } => Some(OuterProphReason::NonSpecClosure),
        ExprX::Loop { source, .. } => match source {
            LoopSource::Loop => Some(OuterProphReason::Loop),
            LoopSource::BreakableBlock => Some(OuterProphReason::BreakableBlock),
        },
        ExprX::OpenInvariantBegin(..) | ExprX::OpenInvariantEnd(..) => {
            Some(OuterProphReason::OpenInvariant)
        }
        ExprX::Return(..) => Some(OuterProphReason::Return),
        ExprX::BreakOrContinue { is_break: true, .. } => Some(OuterProphReason::Break),
        ExprX::BreakOrContinue { is_break: false, .. } => Some(OuterProphReason::Continue),
        ExprX::TryOpenAtomicUpdate(..) => Some(OuterProphReason::OpenAtomicUpdate),
        ExprX::Update(..) => Some(OuterProphReason::Update),
        ExprX::ShrRefStructWrap ( .. ) => Some(OuterProphReason::ShrRefStructWrap),
    }
}

impl ProphVar {
    fn to_proph(&self, name: &VarIdent, use_span: &Span) -> Proph {
        match self {
            ProphVar::No => Proph::No,
            ProphVar::Yes(reason) => Proph::Yes(ProphReason {
                span: use_span.clone(),
                kind: ProphReasonKind::Var(name.clone(), reason.clone()),
            }),
        }
    }
}

impl ProphReason {
    fn annotate_err(&self, err: crate::messages::Message) -> crate::messages::Message {
        let mut err = err;
        if let ProphReasonKind::Var(name, ProphVarReason::Inferred(_)) = &self.kind {
            err = err.secondary_label(
                &self.span,
                format!("the variable `{:}` is inferred as prophetic", user_local_name(name)),
            );
        }
        let mut root = self;
        while let ProphReasonKind::Var(_, ProphVarReason::Inferred(r)) = &root.kind {
            root = &r;
        }
        match &root.kind {
            ProphReasonKind::Var(_, ProphVarReason::Inferred(_)) => unreachable!(),
            ProphReasonKind::Var(name, ProphVarReason::Explicit(decl_span)) => {
                err = err.secondary_label(
                    &root.span,
                    format!("the variable `{:}` is marked prophetic", user_local_name(name)),
                );
                err = err.secondary_label(decl_span, "variable marked prophetic at declaration");
            }
            ProphReasonKind::MutRefFuture(source_name) => {
                err = err.secondary_label(
                    &root.span,
                    format!("the `{:}` builtin is prophetic", source_name.as_str()),
                );
            }
            ProphReasonKind::AfterBorrow => {
                err = err.secondary_label(&root.span, "the `after_borrow` builtin is prophetic");
            }
            ProphReasonKind::HasResolved => {
                err = err.secondary_label(&root.span, "the `has_resolved` builtin is prophetic");
            }
            ProphReasonKind::ClosureSpecFun(name) => {
                err = err
                    .secondary_label(&root.span, format!("the `{:}` builtin is prophetic", name));
            }
            ProphReasonKind::SpecFunction(decl_span) => {
                err = err.secondary_label(&root.span, "the result of this call is prophetic");
                err = err.secondary_label(
                    &decl_span,
                    "function is declared prophetic at this definition",
                );
            }
            ProphReasonKind::SpecConst(decl_span) => {
                err = err.secondary_label(&root.span, "this const is prophetic");
                err = err
                    .secondary_label(&decl_span, "const is declared prophetic at this definition");
            }
        }
        err
    }
}

fn function_allows_proph(
    function: &FunctionStub,
) -> (Option<NoProphReason>, Option<OuterProphReason>) {
    match function.x.mode {
        Mode::Spec => (None, None),
        Mode::Exec => (Some(NoProphReason::ExecFnCall), Some(OuterProphReason::ExecFnCall)),
        Mode::Proof => {
            let mut any_non_spec = false;
            for param in function.x.params.iter() {
                if param.x.mode != Mode::Spec {
                    any_non_spec = true;
                    break;
                }
            }
            any_non_spec |=
                function.x.outer_ret.x.mode != Mode::Spec && !is_unit(&function.x.outer_ret.x.typ);

            if any_non_spec {
                (Some(NoProphReason::ProofFnCall), Some(OuterProphReason::ProofFnCall))
            } else {
                (None, None)
            }
        }
    }
}

fn mode_proph_join(m1: (Mode, Proph), m2: (Mode, Proph)) -> (Mode, Proph) {
    (mode_join(m1.0, m2.0), m1.1.join(m2.1))
}

/// Represents Rust ghost blocks
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Ghost {
    /// Not in a ghost block
    Exec,
    /// In a ghost block
    Ghost,
}

/// Indicates we should eagerly coerce up to the given mode, when possible.
/// This does *not* impose any extra checks; the caller of any function which takes an Expect
/// argument is still responsible for checking the result.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Expect(Mode);

impl Expect {
    fn join(&self, mode: Mode) -> Mode {
        mode_join(self.0, mode)
    }

    fn meet(&self, mode: Mode) -> Mode {
        mode_meet(self.0, mode)
    }

    /// Use the lowest mode to have no effect
    fn none() -> Self {
        Expect(Mode::Exec)
    }
}

#[derive(Clone, Debug)]
pub struct ErasureModes {
    // Modes of variables in Var, Assign, Decl
    // first mode = canonical mode of the variable
    // second mode = mode of this usage (might be greater)
    pub local_modes: Vec<(Span, (Mode, Mode))>,
    pub binder_modes: Vec<(Span, Mode)>,
    // Modes of calls and struct Ctors
    pub ctor_modes: Vec<(Span, Mode)>,
}

impl Ghost {
    fn of_mode(mode: Mode) -> Ghost {
        match mode {
            Mode::Spec | Mode::Proof => Ghost::Ghost,
            Mode::Exec => Ghost::Exec,
        }
    }

    fn join_mode(self, mode: Mode) -> Mode {
        match self {
            Ghost::Ghost => mode_join(mode, Mode::Proof),
            Ghost::Exec => mode,
        }
    }
}

struct SpecialPaths {
    pub(crate) create_open_invariant_credit_name: String,
    pub(crate) spend_open_invariant_credit_name: String,
    pub(crate) exec_nonstatic_call_name: String,
}

impl SpecialPaths {
    pub fn new() -> Self {
        let create_open_invariant_credit_name =
            path_as_vstd_name(&crate::def::create_open_invariant_credit_path())
                .expect("could not find path to create_open_invariant_credit");
        let spend_open_invariant_credit_name =
            path_as_vstd_name(&crate::def::spend_open_invariant_credit_path())
                .expect("could not find path to spend_open_invariant_credit");
        let exec_nonstatic_call_name = path_as_vstd_name(&crate::def::nonstatic_call_path(false))
            .expect("could not find path to exec_nonstatic_call");
        Self {
            create_open_invariant_credit_name,
            spend_open_invariant_credit_name,
            exec_nonstatic_call_name,
        }
    }

    pub fn is_create_or_spend_open_invariant_credit_path(&self, path: &Path) -> bool {
        match path_as_vstd_name(path) {
            None => false,
            Some(s) => {
                s == *self.create_open_invariant_credit_name
                    || s == *self.spend_open_invariant_credit_name
            }
        }
    }

    pub fn is_exec_nonstatic_call_path(&self, path: &Path) -> bool {
        match path_as_vstd_name(path) {
            None => false,
            Some(s) => s == *self.exec_nonstatic_call_name,
        }
    }
}

struct Ctxt {
    pub(crate) funs: Arc<HashMap<Fun, FunctionStub>>,
    pub(crate) lookup: Arc<WfLookup>,
    pub(crate) fun_mode: Mode,
    pub(crate) special_paths: SpecialPaths,
}

pub(crate) struct TypeInvInfo {
    pub ctor_needs_check: HashMap<crate::messages::AstId, bool>,
}

pub type ReadKindFinals = HashMap<u64, ReadKind>;

/// Accumulated data recorded during mode checking
struct Record {
    pub(crate) erasure_modes: ErasureModes,
    type_inv_info: TypeInvInfo,
    read_kind_finals: ReadKindFinals,
    var_modes: HashMap<VarIdent, Mode>,
    /// Modes of all PlaceX::Temporary nodes
    temporary_modes: HashMap<crate::messages::AstId, Mode>,
    /// Modes of the ImplicitReborrow nodes
    infer_spec_for_implicit_reborrows: Option<HashMap<crate::messages::AstId, bool>>,
    /// Modes inferred for the places of mutable borrows
    mut_bor_place_modes: HashMap<crate::messages::AstId, (Mode, Option<ProofModeMutRefNote>)>,
    /// Nodes to set the 'assert_irrefutable' flag
    assert_irrefutable: HashSet<crate::messages::AstId>,
    /// Does the function contain any calls to `Pin::new_unchecked`?
    /// (If so, pin_new_unchecked.rs needs to check the function.)
    has_pin_new_unchecked: bool,
}

#[derive(Debug)]
enum VarMode {
    Infer(Span),
    /// We know mode to be spec, but propheticness hasn't been inferred yet
    SpecInferProph,
    Mode(Mode, ProphVar),
}

#[derive(Clone)]
struct Loop {
    /// Is this a ghost (i.e., proof-mode) loop? (Only possible via logatom call)
    ghost_loop: bool,
}

// Temporary state pushed and popped during mode checking
struct State {
    // for each variable: (is_mutable, mode)
    // mode = None is used for short-term internal inference -- we allow "let x1 ... x1 = x2;"
    // where x2 retroactively determines the mode of x1, where no uses if x1
    // are allowed between "let x1" and "x1 = x2;"
    pub(crate) vars: ScopeMap<VarIdent, VarMode>,
    // In a pure context (assert, require etc.) where all var reads should be spec mode,
    // all var bindings should be spec mode, no assignments or mutations allowed
    pub(crate) in_pure: bool,
    pub(crate) in_assert_by_body: bool,
    pub(crate) in_proof_in_spec: bool,
    pub(crate) in_assert_query: Option<AssertQueryMode>,
    // Are we in a syntactic ghost block?
    // If not, Ghost::Exec (corresponds to exec mode).
    // If yes (corresponding to proof/spec mode), say whether variables are tracked or not.
    // (note that tracked may be false even in proof mode,
    // and tracked is allowed in spec mode, although that would be needlessly constraining)
    pub(crate) block_ghostness: Ghost,
    pub(crate) ret_mode: Option<Mode>,
    pub(crate) atomic_insts: Option<AtomicInstCollector>,
    pub(crate) loops: HashMap<Label, Loop>,
    pub(crate) unbounded_ghost_context: Option<(UnboundedGhostContext, Span)>,
    // OpenInvariantBegin/OpenInvariantEnd expressions that are in an allowed position
    // (see `check_block`); any others are an error
    pub(crate) allowed_open_inv_ops: Vec<Expr>,
}

mod typing {
    use super::*;

    pub(super) struct Typing<'a> {
        // don't use these fields directly; use * and push_*
        internal_state: &'a mut State,
        internal_undo: Option<Box<dyn for<'b> FnOnce(&'b mut State)>>,
    }

    impl Drop for Typing<'_> {
        fn drop(&mut self) {
            let f: Box<dyn for<'b> FnOnce(&'b mut State)> =
                self.internal_undo.take().expect("drop-undo");
            f(&mut self.internal_state);
        }
    }

    impl Typing<'_> {
        pub(super) fn new<'a>(state: &'a mut State) -> Typing<'a> {
            Typing { internal_state: state, internal_undo: Some(Box::new(|_| {})) }
        }

        #[must_use]
        pub(super) fn push_var_scope<'a>(&'a mut self) -> Typing<'a> {
            self.internal_state.vars.push_scope(true);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(|state| {
                    state.vars.pop_scope();
                })),
            }
        }

        #[must_use]
        pub(super) fn push_var_multi_scope<'a>(&'a mut self) -> Typing<'a> {
            let vars_scope_count = self.internal_state.vars.num_scopes();
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state: &mut State| {
                    while state.vars.num_scopes() != vars_scope_count {
                        state.vars.pop_scope();
                    }
                })),
            }
        }

        // For use after push_var_multi_scope (otherwise, use push_var_scope)
        pub(super) fn add_var_multi_scope<'a>(&mut self) {
            self.internal_state.vars.push_scope(true);
        }

        #[must_use]
        pub(super) fn push_in_pure<'a>(&'a mut self, mut in_pure: bool) -> Typing<'a> {
            swap(&mut in_pure, &mut self.internal_state.in_pure);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.in_pure = in_pure;
                })),
            }
        }

        #[must_use]
        pub(super) fn push_unbounded_ghost_context<'a>(
            &'a mut self,
            kind: UnboundedGhostContext,
            span: &Span,
        ) -> Typing<'a> {
            if self.unbounded_ghost_context.is_none() {
                self.internal_state.unbounded_ghost_context = Some((kind, span.clone()));
                Typing {
                    internal_state: self.internal_state,
                    internal_undo: Some(Box::new(move |state| {
                        state.unbounded_ghost_context = None;
                    })),
                }
            } else {
                Typing {
                    internal_state: self.internal_state,
                    internal_undo: Some(Box::new(move |_| {})),
                }
            }
        }

        #[must_use]
        pub(super) fn push_in_assert_query<'a>(
            &'a mut self,
            mut in_assert_query: Option<AssertQueryMode>,
        ) -> Typing<'a> {
            swap(&mut in_assert_query, &mut self.internal_state.in_assert_query);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.in_assert_query = in_assert_query;
                })),
            }
        }

        #[must_use]
        pub(super) fn push_in_assert_by_body<'a>(
            &'a mut self,
            mut in_assert_by_body: bool,
        ) -> Typing<'a> {
            swap(&mut in_assert_by_body, &mut self.internal_state.in_assert_by_body);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.in_assert_by_body = in_assert_by_body;
                })),
            }
        }

        #[must_use]
        pub(super) fn push_in_proof_in_spec<'a>(
            &'a mut self,
            mut in_proof_in_spec: bool,
        ) -> Typing<'a> {
            swap(&mut in_proof_in_spec, &mut self.internal_state.in_proof_in_spec);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.in_proof_in_spec = in_proof_in_spec;
                })),
            }
        }

        #[must_use]
        pub(super) fn push_block_ghostness<'a>(
            &'a mut self,
            mut block_ghostness: Ghost,
        ) -> Typing<'a> {
            swap(&mut block_ghostness, &mut self.internal_state.block_ghostness);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.block_ghostness = block_ghostness;
                })),
            }
        }

        #[must_use]
        pub(super) fn push_ret_mode<'a>(&'a mut self, mut ret_mode: Option<Mode>) -> Typing<'a> {
            swap(&mut ret_mode, &mut self.internal_state.ret_mode);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.ret_mode = ret_mode;
                })),
            }
        }

        #[must_use]
        pub(super) fn push_atomic_insts<'a>(
            &'a mut self,
            mut atomic_insts: Option<AtomicInstCollector>,
        ) -> Typing<'a> {
            swap(&mut atomic_insts, &mut self.internal_state.atomic_insts);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.atomic_insts = atomic_insts;
                })),
            }
        }

        #[must_use]
        pub(super) fn push_loop<'a>(&'a mut self, label: Label, new_loop: Loop) -> Typing<'a> {
            assert!(!self.internal_state.loops.contains_key(&label));
            self.internal_state.loops.insert(label.clone(), new_loop);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    state.loops.remove(&label);
                })),
            }
        }

        pub(super) fn assert_zero_scopes(&self) {
            assert_eq!(self.internal_state.vars.num_scopes(), 0);
        }

        pub(super) fn to_be_inferred(&self, x: &VarIdent) -> Option<Span> {
            if let VarMode::Infer(span) =
                self.internal_state.vars.get(x).expect("internal error: missing mode")
            {
                Some(span.clone())
            } else {
                None
            }
        }

        pub(super) fn proph_to_be_inferred(&self, x: &VarIdent) -> bool {
            if let VarMode::SpecInferProph =
                self.internal_state.vars.get(x).expect("internal error: missing mode")
            {
                true
            } else {
                false
            }
        }

        pub(super) fn insert_var_mode(&mut self, x: &VarIdent, mode: VarMode) {
            self.internal_state
                .vars
                .insert(x.clone(), mode)
                .expect("internal error: Typing insert");
        }

        pub(super) fn insert(&mut self, x: &VarIdent, mode: Mode, pv: Option<ProphVar>) {
            if let Some(pv) = pv {
                self.insert_var_mode(x, VarMode::Mode(mode, pv))
            } else {
                assert!(mode == Mode::Spec);
                self.insert_var_mode(x, VarMode::SpecInferProph);
            }
        }

        pub(super) fn infer_as(&mut self, x: &VarIdent, mode: Mode, pv: ProphVar) {
            assert!(self.to_be_inferred(x).is_some());
            self.internal_state.vars.replace(x.clone(), VarMode::Mode(mode, pv)).expect("infer_as");
        }

        pub(super) fn infer_proph_as(&mut self, x: &VarIdent, pv: ProphVar) {
            assert!(self.proph_to_be_inferred(x));
            self.internal_state
                .vars
                .replace(x.clone(), VarMode::Mode(Mode::Spec, pv))
                .expect("infer_as");
        }

        pub(super) fn update_atomic_insts<'a>(&'a mut self) -> &'a mut Option<AtomicInstCollector> {
            &mut self.internal_state.atomic_insts
        }

        /// Add to the allowed_open_inv_ops (restoring the old ones afterwards)
        #[must_use]
        pub(super) fn push_allowed_open_inv_ops<'a>(
            &'a mut self,
            allowed: Vec<Expr>,
        ) -> Typing<'a> {
            let mut old = self.internal_state.allowed_open_inv_ops.clone();
            self.internal_state.allowed_open_inv_ops.extend(allowed);
            Typing {
                internal_state: self.internal_state,
                internal_undo: Some(Box::new(move |state| {
                    swap(&mut old, &mut state.allowed_open_inv_ops);
                })),
            }
        }

        pub(super) fn is_allowed_open_inv_op(&self, expr: &Expr) -> bool {
            self.internal_state.allowed_open_inv_ops.iter().any(|e| Arc::ptr_eq(e, expr))
        }

        /// If `expr` is one of the allowed_open_inv_ops, remove it and return true
        pub(super) fn take_allowed_open_inv_op(&mut self, expr: &Expr) -> bool {
            let allowed = &mut self.internal_state.allowed_open_inv_ops;
            if let Some(i) = allowed.iter().position(|e| Arc::ptr_eq(e, expr)) {
                allowed.remove(i);
                true
            } else {
                false
            }
        }

        pub(super) fn get_loop(&self, label: &Label) -> &Loop {
            &self.internal_state.loops[label]
        }
    }

    impl std::ops::Deref for Typing<'_> {
        type Target = State;

        fn deref(&self) -> &State {
            &self.internal_state
        }
    }
}
use typing::Typing;

impl State {
    fn get<'a>(&'a self, x: &VarIdent, span: &Span) -> Result<(Mode, &'a ProphVar), VirErr> {
        let Some(var_mode) = self.vars.get(x) else {
            eprintln!("{x:#?}");
            panic!("internal error: missing mode");
        };

        match var_mode {
            VarMode::Mode(mode, proph) => Ok((*mode, proph)),
            _ => Err(error(span, "uninitialized infer-mode variable")),
        }
    }
}

// One tricky thing in mode-checking is that an invariant block needs to have
// *at most one* atomic instruction in it.
// Thus, we can't just declare everything inside it to be 'proof' code,
// but we can't allow it all to be 'exec' code either.
// Instead, we need to measure *how much* exec code there is.
//
// Our plan is to pass around this AtomicInstCollector object. We instantiate a fresh
// one when we begin an atomic block; as we traverse the atomic block, we collect
// relevant information; when we're done with the block,
// we look at what we picked up and error if necessary.
// For simplicity, we just wait until the end of the block for the validation,
// rather than erroring as soon as we find something bad.
//
// Note that we aren't interested in local manipulations like field accesses,
// even if it's exec code. (We just need to make sure any exec code is terminating.)
// What we're really interested in is *calls*. Any call can either be "atomic"
// (if it is marked as such as its definition) or "non-atomic" (anything else).
// Any non-atomic call at all is an error. It's also an error to have >= 2 atomic calls.
//
// We disallow loops entirely. (It would be OK to allow proof-only loops, but those
// currently aren't supported at all.) We don't do anything fancy for branching statements.
// In principle, we could do something fancy and allow 1 atomic instruction in each branch,
// but for now we just error if there is more than 1 atomic call in the AST.

#[derive(Default, Clone)]
struct AtomicInstCollector {
    atomics: Vec<Span>,
    non_atomics: Vec<Span>,
    loops: Vec<Span>,
}

#[derive(Debug, Clone, Copy)]
enum ValidateCtx {
    AtomicFunction,
    OpenAtomicInvariant,
    OpenAtomicUpdate,
}

impl AtomicInstCollector {
    fn new() -> AtomicInstCollector {
        Default::default()
    }

    fn add_atomic(&mut self, span: &Span) {
        self.atomics.push(span.clone());
    }

    fn add_non_atomic(&mut self, span: &Span) {
        self.non_atomics.push(span.clone());
    }

    fn add_loop(&mut self, span: &Span) {
        self.loops.push(span.clone());
    }

    /// Check that the collected operations are well-formed; error if not
    /// `is_atomic_fn` is for error-reporting purposes; if 'true', then the check
    /// is for a fn marked #[verifier(atomic)]. Otherwise, it's for a invariant block.
    pub fn validate(&self, span: &Span, ctx: ValidateCtx) -> Result<(), VirErr> {
        use ValidateCtx as V;

        let ctx = match ctx {
            V::AtomicFunction => "atomic function",
            V::OpenAtomicInvariant => "open_atomic_invariant",
            V::OpenAtomicUpdate => "try_open_atomic_update",
        };

        if let Some(first_loop) = self.loops.first() {
            return Err(error_with_label(
                span,
                format!("{ctx} cannot contain an `exec` loop"),
                "this invariant block contains a loop",
            )
            .secondary_span(first_loop));
        }

        if self.non_atomics.len() > 0 {
            let mut err = error(span, format!("{ctx} cannot contain non-atomic operations"));
            for non_atomic in self.non_atomics.iter().take(3) {
                err = err.secondary_label(non_atomic, "non-atomic here");
            }
            return Err(err);
        }

        if self.atomics.len() > 1 {
            let mut err =
                error(span, format!("{ctx} cannot contain more than one atomic operation"));
            for atomic in self.non_atomics.iter().take(3) {
                err = err.secondary_label(atomic, "atomic here");
            }
            return Err(err);
        }

        Ok(())
    }
}

/// Describes a body of ghost code that could run an unbounded number of times
/// in between executable statements.
#[derive(Clone, Copy)]
enum UnboundedGhostContext {
    Closure,
    AtomicallyLoop,
    ProofFn,
}

fn err_create_credit(c: UnboundedGhostContext, span: &Span, expr_span: &Span) -> VirErr {
    error(expr_span, format!("creating an invariant credit in potentially-unbounded ghost code"))
        .secondary_label(
            span,
            match c {
                UnboundedGhostContext::Closure => "in this proof closure",
                UnboundedGhostContext::AtomicallyLoop => "in this `atomically` block with a loop",
                UnboundedGhostContext::ProofFn => "in this non-exec-mode function",
            },
        )
}

fn add_pattern(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    outer_mode: Mode,
    mode: Mode,
    proph_var: Option<ProphVar>,
    pattern: &Pattern,
    scrutinee_exec: bool,
) -> Result<(), VirErr> {
    let mut decls = vec![];
    add_pattern_rec(ctxt, record, typing, &mut decls, outer_mode, mode, pattern, scrutinee_exec)?;
    for decl in decls {
        let PatternBoundDecl { span: _, name, mode } = decl;
        typing.insert(&name, mode, proph_var.clone());
        record.var_modes.insert(name.clone(), mode);
    }
    Ok(())
}

struct PatternBoundDecl {
    span: Span,
    name: VarIdent,
    mode: Mode,
}

fn add_pattern_rec(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    decls: &mut Vec<PatternBoundDecl>,
    outer_mode: Mode,
    mode: Mode,
    pattern: &Pattern,
    scrutinee_exec: bool,
) -> Result<(), VirErr> {
    if matches!(&pattern.x, PatternX::Var(..) | PatternX::Binding { .. }) {
        record.erasure_modes.binder_modes.push((pattern.span.clone(), mode));
    }

    let mode = if typing.in_pure { Mode::Spec } else { mode };

    let check_match_allowed = || {
        if outer_mode == Mode::Exec && mode != Mode::Exec {
            Err(error(&pattern.span, "cannot match on ghost value in exec context"))
        } else {
            Ok(())
        }
    };

    match &pattern.x {
        PatternX::Wildcard => Ok(()),
        PatternX::Var(PatternBinding {
            name: x,
            user_mut: _,
            by_ref,
            typ: _,
            copy,
            move_exec_to_proof_okay,
        }) => {
            check_binding(
                &pattern.span,
                by_ref,
                mode,
                *copy,
                *move_exec_to_proof_okay,
                typing.block_ghostness,
                scrutinee_exec,
            )?;
            decls.push(PatternBoundDecl { span: pattern.span.clone(), name: x.clone(), mode });
            Ok(())
        }
        PatternX::Binding {
            binding:
                PatternBinding { name: x, user_mut: _, by_ref, typ: _, copy, move_exec_to_proof_okay },
            sub_pat,
        } => {
            check_binding(
                &pattern.span,
                by_ref,
                mode,
                *copy,
                *move_exec_to_proof_okay,
                typing.block_ghostness,
                scrutinee_exec,
            )?;
            add_pattern_rec(
                ctxt,
                record,
                typing,
                decls,
                outer_mode,
                mode,
                sub_pat,
                scrutinee_exec,
            )?;
            decls.push(PatternBoundDecl { span: pattern.span.clone(), name: x.clone(), mode });
            Ok(())
        }
        PatternX::Constructor(dt, variant, patterns) => {
            let variant = match dt {
                Dt::Path(path) => {
                    let datatype = &ctxt.lookup.dts[path];
                    if datatype.x.variants.len() > 1 {
                        check_match_allowed()?;
                    }
                    Some(
                        datatype
                            .x
                            .variants
                            .iter()
                            .find(|v| v.name == *variant)
                            .expect("missing variant"),
                    )
                }
                Dt::Tuple(_arity) => None,
            };

            for binder in patterns.iter() {
                let field_mode = match variant {
                    Some(variant) => get_field(&variant.fields, &binder.name).a.1,
                    None => Mode::Exec, // mode of a tuple field is Exec
                };
                add_pattern_rec(
                    ctxt,
                    record,
                    typing,
                    decls,
                    outer_mode,
                    mode_join(field_mode, mode),
                    &binder.a,
                    scrutinee_exec,
                )?;
            }
            Ok(())
        }
        PatternX::Or(pat1, pat2) => {
            let mut decls1 = vec![];
            let mut decls2 = vec![];
            add_pattern_rec(
                ctxt,
                record,
                typing,
                &mut decls1,
                outer_mode,
                mode,
                pat1,
                scrutinee_exec,
            )?;
            add_pattern_rec(
                ctxt,
                record,
                typing,
                &mut decls2,
                outer_mode,
                mode,
                pat2,
                scrutinee_exec,
            )?;

            // Rust type-checking should have made sure that both sides
            // of the pattern bound the same variables with the same types.
            // But we need to check that they have the same modes.

            assert!(decls1.len() == decls2.len());
            for d1 in decls1 {
                let d2 = decls2
                    .iter()
                    .find(|d| d.name == d1.name)
                    .expect("both sides of 'or' pattern should bind the same variables");

                if d1.mode != d2.mode {
                    let e = error_bare(format!(
                        "variable `{}` has different modes across alternatives separated by `|`",
                        user_local_name(&d1.name)
                    ));
                    let e = e.primary_label(&d1.span, format!("has mode `{}`", d1.mode));
                    let e = e.primary_label(&d2.span, format!("has mode `{}`", d2.mode));
                    return Err(e);
                }

                decls.push(d1);
            }

            Ok(())
        }
        PatternX::Expr(expr) => {
            check_match_allowed()?;
            check_expr_in_pattern(expr)?;
            check_expr_has_mode(ctxt, record, typing, mode, expr, mode, &Proph::No)?;
            Ok(())
        }
        PatternX::Range(expr1, expr2) => {
            check_match_allowed()?;
            if let Some(expr1) = expr1 {
                check_expr_in_pattern(expr1)?;
                check_expr_has_mode(ctxt, record, typing, mode, expr1, mode, &Proph::No)?;
            }
            if let Some((expr2, _ineq_op)) = expr2 {
                check_expr_in_pattern(expr2)?;
                check_expr_has_mode(ctxt, record, typing, mode, expr2, mode, &Proph::No)?;
            }
            Ok(())
        }
        PatternX::ImmutRef(sub_pat) => {
            add_pattern_rec(ctxt, record, typing, decls, outer_mode, mode, sub_pat, scrutinee_exec)
        }
        PatternX::MutRef(sub_pat) => {
            add_pattern_rec(ctxt, record, typing, decls, outer_mode, mode, sub_pat, scrutinee_exec)
        }
        PatternX::Slice(pats) => {
            check_match_allowed()?;
            for pat in pats.iter() {
                add_pattern_rec(
                    ctxt,
                    record,
                    typing,
                    decls,
                    outer_mode,
                    mode,
                    pat,
                    scrutinee_exec,
                )?;
            }
            Ok(())
        }
    }
}

fn check_binding(
    span: &Span,
    by_ref: &ByRef,
    mode: Mode,
    copy: bool,
    move_exec_to_proof_okay: MoveExecToProofOkay,
    block_ghostness: Ghost,
    scrutinee_exec: bool,
) -> Result<(), VirErr> {
    if *by_ref == ByRef::No
        && !copy
        && matches!(move_exec_to_proof_okay, MoveExecToProofOkay::No)
        && (mode == Mode::Exec || (scrutinee_exec && mode != Mode::Spec))
        && block_ghostness == Ghost::Ghost
    {
        return Err(move_exec_to_proof_error(span, "at this binding"));
    }
    match (by_ref, mode) {
        (ByRef::MutRef, Mode::Spec) => {
            Err(error(span, "a `ref mut` binding in a pattern is not allowed in spec mode"))
        }
        (ByRef::No | ByRef::ImmutRef, _) => Ok(()),
        (_, Mode::Proof) => Ok(()),
        (_, Mode::Exec) => Ok(()),
    }
}

fn check_expr_in_pattern(expr: &Expr) -> Result<(), VirErr> {
    match &expr.x {
        ExprX::ConstVar(_, _) => Ok(()),
        ExprX::Const(_) => Ok(()),
        ExprX::Binary(
            BinaryOp::Arith(crate::ast::ArithOp::Sub(OverflowBehavior::Allow)),
            expr1,
            expr2,
        ) => {
            check_expr_in_pattern(expr1)?;
            check_expr_in_pattern(expr2)
        }
        ExprX::UnaryOpr(UnaryOpr::IntegerTypeBound(..), expr1) => check_expr_in_pattern(expr1),
        _ => Err(crate::messages::internal_error(&expr.span, "bad PatternX::Expr")),
    }
}

fn check_place_has_mode(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    outer_mode: Mode,
    place: &Place,
    expected: Mode,
    access: PlaceAccess,
    outer_proph: &Proph,
) -> Result<(Mode, Proph), VirErr> {
    let (mode, p) = check_place(
        ctxt,
        record,
        typing,
        outer_mode,
        place,
        access,
        Expect(expected),
        outer_proph,
    )?;
    if is_unit(&place.typ) {
        return Ok((expected, Proph::No));
    }
    if !mode_le(mode, expected) {
        Err(error(&place.span, format!("expression has mode {}, expected mode {}", mode, expected)))
    } else {
        Ok((mode, p))
    }
}

#[derive(Clone)]
enum PlaceAccess {
    // FIXME: Read is currently used for patterns. This seems to be okay since ghost-mode mutable
    // borrows off patterns are disallowed, so if being in the Read state causes us to
    // perform an eager coercion to spec, then we know it really *is* Read.
    // Nonetheless, this is confusing and should be fixed.
    Read,
    MutAssign(Typ),
    MutBorrow(Option<Typ>),
}

impl PlaceAccess {
    fn is_mut(&self) -> bool {
        match self {
            PlaceAccess::MutAssign(_) | PlaceAccess::MutBorrow(_) => true,
            PlaceAccess::Read => false,
        }
    }
}

#[derive(Clone)]
struct ProofModeMutRefNote(Typ, Span);

fn check_place(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    outer_mode: Mode,
    place: &Place,
    access: PlaceAccess,
    expect: Expect,
    outer_proph: &Proph,
) -> Result<(Mode, Proph), VirErr> {
    let mut note = None;
    let (place_mode, proph) = check_place_rec(
        ctxt,
        record,
        typing,
        &mut note,
        outer_mode,
        place,
        &access,
        expect,
        outer_proph,
    )?;

    let mut context_mode = typing.block_ghostness.join_mode(outer_mode);
    if typing.in_assert_by_body || typing.in_proof_in_spec {
        context_mode = Mode::Spec;
    }

    let final_mode = match &access {
        PlaceAccess::Read => {
            // For non-mutating: coerce the mode to whatever is necessary for the context.

            // We also apply coerce to the "expected mode" here in order to compute the optimal
            // mode to put into local_modes (see below)

            // Be careful though:
            // Coercing exec to proof is not always okay, so don't do it yet, we must let the
            // caller decide this. This fortunately doesn't impact erasure, since there the
            // only difference is Spec vs Proof/Exec.

            let mut coerced_mode = if place_mode == Mode::Exec && expect.0 == Mode::Proof {
                Mode::Exec
            } else {
                mode_join(place_mode, expect.0)
            };
            if typing.in_assert_by_body || typing.in_proof_in_spec || typing.in_pure {
                coerced_mode = Mode::Spec;
            }
            coerced_mode
        }
        PlaceAccess::MutAssign(typ) => {
            // If mutating assignment: we can't coerce the mode;
            // thus, if a coercion is needed, then we produce an error.
            //
            // Note that we only need to do this coercion at the top-level Place node,
            // since for example, it's okay to do `x.foo = ...` in ghost code
            // even if `x` is exec but x.foo is ghost.
            let coerced_mode = mode_join(place_mode, context_mode);

            if coerced_mode == Mode::Proof && place_mode == Mode::Exec {
                // There are some special cases to allow mutating an
                // exec-place via a mutable reference in proof code.
                if !ok_to_assign_exec_place_in_erased_code(ctxt, place, typ) {
                    let mut e = error_with_label(
                        &place.span,
                        format!("cannot mutate {place_mode}-mode place in {context_mode}-code"),
                        if note.is_some() {
                            format!("this place may have mode {place_mode}")
                        } else {
                            format!("this place has mode {place_mode}")
                        },
                    );
                    if let Some(note) = note {
                        e = e.secondary_label(&note.1, "this mutable reference has mode `tracked`, but may point to an exec-mode location");
                        e = e.help(format!("Verus assumes any mutable reference may point to an exec-mode location unless it can determine otherwise based on the type; you can use the `Tracked` wrapper to force Verus to treat the location as tracked, e.g., try `&mut Tracked<{}>`", typ_to_diagnostic_str(&note.0)));
                    }
                    return Err(e);
                }
            } else if coerced_mode != place_mode {
                return Err(error_with_label(
                    &place.span,
                    format!("cannot mutate {place_mode}-mode place in {context_mode}-code"),
                    format!("this place has mode {place_mode}"),
                ));
            }

            coerced_mode
        }
        PlaceAccess::MutBorrow(None) => {
            let found = record.mut_bor_place_modes.insert(place.span.id, (place_mode, note));
            if found.is_some() {
                return Err(crate::messages::internal_error(
                    &place.span,
                    "duplicate ast id for mut borrow",
                ));
            }

            // Don't coerce because we want to be able to take
            // mut-borrows to exec places from proof code.
            // (This is safe because we still cannot modify the exec state through the reference)
            place_mode
        }
        PlaceAccess::MutBorrow(Some(mut_ref_tracked_typ)) => {
            let found =
                record.mut_bor_place_modes.insert(place.span.id, (place_mode, note.clone()));
            if found.is_some() {
                return Err(crate::messages::internal_error(
                    &place.span,
                    "duplicate ast id for mut borrow",
                ));
            }

            // Same cases as for assigning in proof mode
            if place_mode == Mode::Exec {
                if !ok_to_assign_exec_place_in_erased_code(ctxt, place, mut_ref_tracked_typ) {
                    let mut e = error_with_label(
                        &place.span,
                        format!("cannot mutate {place_mode}-mode place in {context_mode}-code"),
                        if note.is_some() {
                            format!("this place may have mode {place_mode}")
                        } else {
                            format!("this place has mode {place_mode}")
                        },
                    );
                    if let Some(note) = note {
                        e = e.secondary_label(&note.1, "this mutable reference has mode `tracked`, but may point to an exec-mode location");
                        e = e.help(format!("Verus assumes any mutable reference may point to an exec-mode location unless it can determine otherwise based on the type; you can use the `Tracked` wrapper to force Verus to treat the location as tracked, e.g., try `&mut Tracked<{}>`", typ_to_diagnostic_str(&note.0)));
                    }
                    return Err(e);
                }
            }

            place_mode
        }
    };

    // How we do erasure depends on whether we are accessing the place mutably or not.
    // For an expression like `x.f`, if the local variable `x` is non-spec and `x.f` is spec,
    // then for *mutations* we want to keep the expression during erasure.
    // So then `consume(x); x.f = ...` will give an "x has been moved" error.
    // However, if we're just reading from the place, we want to erase the whole expression.
    // Thus, for non-mut, we record the mode of the *whole expression*, and for mut,
    // we stor the mode of the local (the second case is in `check_place_rec`).
    if !access.is_mut() {
        if let Some(var_place) = crate::ast_util::place_get_local(place) {
            let var_mode = match &var_place.x {
                PlaceX::Local(var) => typing.get(var, &place.span)?.0,
                _ => unreachable!(),
            };
            record.erasure_modes.local_modes.push((var_place.span.clone(), (var_mode, final_mode)));
        }
    }

    Ok((final_mode, proph))
}

fn check_place_rec(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    note: &mut Option<ProofModeMutRefNote>,
    outer_mode: Mode,
    place: &Place,
    access: &PlaceAccess,
    expect: Expect,
    outer_proph: &Proph,
) -> Result<(Mode, Proph), VirErr> {
    let (mode, proph) = check_place_rec_inner(
        ctxt,
        record,
        typing,
        note,
        outer_mode,
        place,
        &access,
        expect,
        outer_proph,
    )?;
    if matches!(typing.block_ghostness, Ghost::Exec)
        && mode != Mode::Exec
        && !(matches!(&place.x, PlaceX::Temporary(..)) && is_unit(&place.typ))
    {
        return Err(error(
            &place.span,
            if matches!(&place.x, PlaceX::Temporary(..)) {
                format!("cannot use {mode}-mode expression in executable context")
            } else {
                format!("cannot access {mode}-mode place in executable context")
            },
        ));
    }
    Ok((mode, proph))
}

fn check_place_rec_inner(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    note: &mut Option<ProofModeMutRefNote>,
    outer_mode: Mode,
    place: &Place,
    access: &PlaceAccess,
    expect: Expect,
    outer_proph: &Proph,
) -> Result<(Mode, Proph), VirErr> {
    match &place.x {
        PlaceX::Field(FieldOpr { datatype, variant, field, get_variant, check }, p) => {
            let (mode, proph) = check_place_rec(
                ctxt,
                record,
                typing,
                note,
                outer_mode,
                p,
                access,
                expect,
                outer_proph,
            )?;
            if typing.in_pure && matches!(check, crate::ast::VariantCheck::Union) {
                return Err(error(
                    &place.span,
                    "union field access is not allowed in pure context (use the Verus `get_union_field` builtin instead)",
                ));
            }
            if *get_variant {
                return Err(crate::messages::internal_error(
                    &place.span,
                    "field accesses should be through Expr nodes for builtin spec operators like `get_variant_field`",
                ));
            }

            let field_mode = match datatype {
                Dt::Path(path) => {
                    let datatype = &ctxt.lookup.dts[path];
                    let field = get_field(&datatype.x.get_variant(variant).fields, field);
                    field.a.1
                }
                Dt::Tuple(_) => Mode::Exec,
            };

            Ok((mode_join(mode, field_mode), proph))
        }
        PlaceX::DerefMut(p) => {
            let (mode, proph) = check_place_rec(
                ctxt,
                record,
                typing,
                note,
                outer_mode,
                p,
                access,
                expect,
                outer_proph,
            )?;
            if mode == Mode::Spec && access.is_mut() {
                // In principle we could allow mutating the 'current' field a ghost mutable
                // reference. However, this probably has unintuitive behavior (i.e., it wouldn't
                // cause an update to any other place) so I disallow it.
                return Err(error(
                    &place.span,
                    &format!("cannot mutate through a spec-mode mutable reference"),
                ));
            }

            // The 'dereference' of a mutable reference is always considered an exec place,
            // even if the reference itself is only tracked.
            if mode == Mode::Proof {
                // If this case occurs, make a note of it in case we need it for diagnostics
                *note = Some(ProofModeMutRefNote(place.typ.clone(), p.span.clone()));
            }

            let deref_mode = if mode == Mode::Spec { Mode::Spec } else { Mode::Exec };
            Ok((deref_mode, proph))
        }
        PlaceX::Local(var) => {
            let (mode, proph) = typing.get(var, &place.span)?;
            let proph = proph.to_proph(var, &place.span);

            // Other case is handled in `check_place`; see the explanation there.
            if access.is_mut() {
                record.erasure_modes.local_modes.push((place.span.clone(), (mode, mode)));
            }

            Ok((mode, proph))
        }
        PlaceX::Temporary(e) => {
            let (mut mode, proph) =
                check_expr(ctxt, record, typing, outer_mode, expect, e, outer_proph)?;
            if typing.block_ghostness == Ghost::Ghost && mode == Mode::Exec {
                mode = Mode::Proof;
            }

            if record.temporary_modes.contains_key(&place.span.id) {
                return Err(crate::messages::internal_error(
                    &place.span,
                    &format!("duplicate PlaceX::Temporary ID"),
                ));
            }
            record.temporary_modes.insert(place.span.id, mode);

            Ok((mode, proph))
        }
        PlaceX::ModeUnwrap(p, wrapper_mode) => {
            let (mode, proph) = check_place_rec(
                ctxt,
                record,
                typing,
                note,
                outer_mode,
                p,
                access,
                expect,
                outer_proph,
            )?;
            let mode = mode_join(mode, wrapper_mode.to_mode());
            Ok((mode, proph))
        }
        PlaceX::WithExpr(..) => {
            return Err(crate::messages::internal_error(
                &place.span,
                &format!("WithExpr node shouldn't exist yet"),
            ));
        }
        PlaceX::UserDefinedTypInvariantObligation(..) => {
            return Err(crate::messages::internal_error(
                &place.span,
                &format!("UserDefinedTypInvariantObligation node shouldn't exist yet"),
            ));
        }
        PlaceX::Index(p, idx, _kind, _needs_bounds_check) => {
            let idx_expect = match typing.block_ghostness {
                Ghost::Exec => Expect(Mode::Exec),
                Ghost::Ghost => Expect(Mode::Spec),
            };

            let (place_mode, place_proph) = check_place_rec(
                ctxt,
                record,
                typing,
                note,
                outer_mode,
                p,
                access,
                expect,
                outer_proph,
            )?;
            let (idx_mode, idx_proph) =
                check_expr(ctxt, record, typing, outer_mode, idx_expect, idx, outer_proph)?;

            if matches!(typing.block_ghostness, Ghost::Exec) && idx_mode != Mode::Exec {
                return Err(error(
                    &place.span,
                    format!("cannot use {idx_mode}-mode expression in executable context"),
                ));
            }

            idx_proph.check(&place.span, NoProphReason::Index)?;

            // Why not return mode_join(place_mode, idx_mode)?
            // This function returns the mode of the place itself, not the mode of the
            // expression, so the mode of the indexed place is the same as the mode
            // of the slice/array place.
            // e.g.,
            //   tracked[spec] -> tracked
            //   exec[spec] -> exec
            // If we try to do `exec[spec]` outside a ghost block, it will get caught by
            // the above check.
            Ok((place_mode, place_proph))
        }
    }
}

fn check_tracked_swap(
    ctxt: &Ctxt,
    record: &Record,
    expr: &Expr,
    option_take: bool,
) -> Result<(), VirErr> {
    let ExprX::Call {
        target: CallTarget::Fun(_, _, typ_args, ..),
        args,
        post_args: None,
        body: None,
    } = &expr.x
    else {
        unreachable!()
    };
    if option_take {
        // For tracked_take we also allow if the type argument is tracked-only
        // This is only sound because tracked_take has a precondition that the argument is Some
        // This is because if T is a proof-only type, then None is still constructible in exec
        // mode, but Some(x) is not. Thus, Some(x) is proof that the place is tracked, whereas
        // None is not.
        if type_is_non_exec(ctxt, &typ_args[1]) {
            return Ok(());
        }
    }
    for arg in args.iter() {
        let (ok, note) = ok_to_assign_to_mut_bor_in_erased_code(ctxt, record, arg);
        if !ok {
            let mut e = error_with_label(
                &arg.span,
                format!("cannot mutate exec-mode place in ghost code"),
                if note.is_some() {
                    format!("this place may have mode exec")
                } else {
                    format!("this place has mode exec")
                },
            );
            if let Some(note) = note {
                if arg.span.id == note.1.id {
                    e = error(&arg.span, format!("cannot mutate exec-mode place in ghost code"));
                }
                e = e.secondary_label(&note.1, "this mutable reference has mode `tracked`, but may point to an exec-mode location");
                e = e.help(format!("Verus assumes any mutable reference may point to an exec-mode location unless it can determine otherwise based on the type; you can use the `Tracked` wrapper to force Verus to treat the location as tracked, e.g., try `&mut Tracked<{}>`", typ_to_diagnostic_str(&note.0)));
            }
            return Err(e);
        }
    }
    Ok(())
}

fn ok_to_assign_to_mut_bor_in_erased_code(
    ctxt: &Ctxt,
    record: &Record,
    expr: &Expr,
) -> (bool, Option<ProofModeMutRefNote>) {
    match &expr.x {
        ExprX::ImplicitReborrowOrSpecRead(p, _, _) => match &p.x {
            PlaceX::Temporary(e) => {
                return ok_to_assign_to_mut_bor_in_erased_code(ctxt, record, e);
            }
            _ => {}
        },
        ExprX::BorrowMut(place) | ExprX::TwoPhaseBorrowMut(place) => {
            match record.mut_bor_place_modes.get(&place.span.id).unwrap() {
                (Mode::Spec, _) => {
                    // If this passed type-checking before, this shouldn't be spec
                    panic!("Verus Internal Error: ok_to_assign_to_mut_bor_in_erased_code")
                }
                (Mode::Proof, _) => {
                    return (true, None);
                }
                (Mode::Exec, note) => {
                    let base_typ = match &*crate::ast_util::undecorate_typ(&expr.typ) {
                        TypX::MutRef(t) => t.clone(),
                        _ => panic!("Verus Internal Error: expected mutable ref"),
                    };
                    let ok = ok_to_assign_exec_place_in_erased_code(ctxt, place, &base_typ);
                    return (ok, note.clone());
                }
            }
        }
        _ => {}
    }

    let base_typ = match &*crate::ast_util::undecorate_typ(&expr.typ) {
        TypX::MutRef(t) => t.clone(),
        _ => panic!("Verus Internal Error: expected mutable ref"),
    };
    let ok = type_is_ghost_assignable_zst(&base_typ) || type_is_non_exec(ctxt, &base_typ);
    let note = ProofModeMutRefNote(base_typ.clone(), expr.span.clone());
    (ok, Some(note))
}

/// Determine if it's okay to assign to the given place in tracked mode even if the
/// place is determined to be Exec.
///
/// This should be sound if either of the following are true:
///  1. The type is a ZST
///  2. The type is tracked (and thus couldn't exist in an exec-mode place to begin with)
///
/// For (1), we're keeping our check a little weaker,
///
/// It would be really nice to support `Option<T>`, but the problem is that this is a non-ZST;
/// even if T is tracked, it's possible to create an `Option<T>` in exec-mode via `None`
/// and prohibiting this would be difficult to do.
fn ok_to_assign_exec_place_in_erased_code(ctxt: &Ctxt, place: &Place, typ: &Typ) -> bool {
    // Always say no if this doesn't involve a mutable reference.
    // This isn't really necessary as a restriction, but it's only for mutable references
    // that we need this extra allowance in the first place, i.e., if it's not a mutable
    // reference, then we can just check directly if it's a tracked location and there's
    // no need for all this guesswork.
    if !crate::ast_util::place_has_deref_mut(place) {
        return false;
    }

    if type_is_ghost_assignable_zst(typ) {
        return true;
    }

    let mut place = place;
    loop {
        if type_is_non_exec(ctxt, &place.typ) {
            return true;
        }
        match &place.x {
            PlaceX::Local(_) | PlaceX::Temporary(_) => {
                break;
            }
            PlaceX::DerefMut(_) => {
                break;
            }
            PlaceX::Field(_, p)
            | PlaceX::ModeUnwrap(p, _)
            | PlaceX::WithExpr(_, p)
            | PlaceX::UserDefinedTypInvariantObligation(p, _)
            | PlaceX::Index(p, ..) => {
                place = p;
            }
        }
    }

    false
}

/// Is this a special ZST that we allow assignment of in ghost code?
fn type_is_ghost_assignable_zst(typ: &Typ) -> bool {
    match &**typ {
        TypX::Decorate(TypDecoration::Ghost | TypDecoration::Tracked, _, _) => true,
        TypX::Int(crate::ast::IntRange::Int | crate::ast::IntRange::Nat) => true,
        _ => false,
    }
}

/// Is it impossible for this type to appear in exec mode?
fn type_is_non_exec(ctxt: &Ctxt, typ: &Typ) -> bool {
    match &**typ {
        TypX::Decorate(
            TypDecoration::Ref | TypDecoration::Box | TypDecoration::Rc | TypDecoration::Arc,
            _,
            t,
        ) => type_is_non_exec(ctxt, t),
        TypX::Datatype(dt, typ_args, _) => match dt {
            Dt::Tuple(_) => {
                for t in typ_args.iter() {
                    if type_is_non_exec(ctxt, t) {
                        return true;
                    }
                }
                false
            }
            Dt::Path(path) => {
                let datatype = &ctxt.lookup.dts[path];
                datatype.x.mode != Mode::Exec
            }
        },
        _ => false,
    }
}

fn move_exec_to_proof_error(span: &Span, s: &str) -> VirErr {
    error(span, format!("cannot move from exec place {s:} in non-executable context"))
        .help("consider using `vstd::modes::forget`")
}

fn check_expr_has_mode(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    outer_mode: Mode,
    expr: &Expr,
    expected: Mode,
    outer_proph: &Proph,
) -> Result<Proph, VirErr> {
    let (mode, proph) =
        check_expr(ctxt, record, typing, outer_mode, Expect(expected), expr, outer_proph)?;
    if is_unit(&expr.typ) {
        return Ok(Proph::No);
    }
    if !mode_le(mode, expected) {
        Err(error(&expr.span, format!("expression has mode {}, expected mode {}", mode, expected)))
    } else {
        Ok(proph)
    }
}

fn check_expr(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    outer_mode: Mode,
    expect: Expect,
    expr: &Expr,
    outer_proph: &Proph,
) -> Result<(Mode, Proph), VirErr> {
    if let Some(r) = outer_reason_by_expr_kind(expr) {
        outer_proph.outer_check(&expr.span, r)?;
    }

    match &expr.x {
        ExprX::Const(_) => Ok((Mode::Exec, Proph::No)),
        ExprX::Var(x) | ExprX::VarAt(x, _) => {
            let (x_mode, proph) = typing.get(x, &expr.span)?;
            let proph = proph.to_proph(x, &expr.span);

            if matches!(&expr.x, ExprX::VarAt(..)) {
                if let Some(prover) = typing.in_assert_query {
                    return Err(error(
                        &expr.span,
                        format!("`old` is not supported in `{:}` assert", prover.name()),
                    ));
                }
            }

            if typing.in_assert_by_body || typing.in_proof_in_spec || typing.in_pure {
                // Proof variables may be used as spec, but not as proof inside forall statements.
                // This protects against effectively consuming a linear proof variable
                // multiple times for different instantiations of the forall variables.
                record
                    .erasure_modes
                    .local_modes
                    .push((expr.span.clone(), (Mode::Spec, Mode::Spec)));
                return Ok((Mode::Spec, proph));
            }

            if typing.block_ghostness == Ghost::Exec && matches!(&expr.x, ExprX::VarAt(..)) {
                return Err(error(&expr.span, &format!("cannot use `old` in exec-code")));
            }

            if typing.block_ghostness == Ghost::Exec && x_mode != Mode::Exec {
                return Err(error(
                    &expr.span,
                    &format!("cannot use {x_mode} variable in exec-code"),
                ));
            }

            let mode = if matches!(&expr.x, ExprX::VarAt(..)) {
                Mode::Spec
            } else {
                mode_join(outer_mode, x_mode)
            };

            let mode = typing.block_ghostness.join_mode(mode);
            record.erasure_modes.local_modes.push((expr.span.clone(), (Mode::Spec, Mode::Spec)));
            return Ok((mode, proph));
        }
        ExprX::ConstVar(x, _)
        | ExprX::StaticVar(x)
        | ExprX::Call {
            target: CallTarget::Fun(_, x, _, _, crate::ast::CallTargetAttrs { const_var: true, .. }),
            args: _,
            post_args: _,
            body: _,
        } => {
            let function = match ctxt.funs.get(x) {
                None => {
                    let name = crate::ast_util::path_as_friendly_rust_name(&x.path);
                    return Err(error(&expr.span, format!("cannot find constant {}", name)));
                }
                Some(f) => f.clone(),
            };
            let kind = if matches!(&expr.x, ExprX::ConstVar(..)) { "const" } else { "static" };
            if function.x.mode == Mode::Exec && typing.block_ghostness != Ghost::Exec {
                return Err(error(
                    &expr.span,
                    format!("cannot read {} with mode {}", kind, function.x.mode),
                ));
            }
            if function.x.outer_ret.x.mode != Mode::Exec && typing.block_ghostness == Ghost::Exec {
                return Err(error(
                    &expr.span,
                    format!("cannot read {} with mode {}", kind, function.x.mode),
                ));
            }
            if !mode_le(outer_mode, function.x.mode) {
                return Err(error(
                    &expr.span,
                    format!("cannot read {} with mode {}", kind, function.x.mode),
                ));
            }
            let mode = typing.block_ghostness.join_mode(function.x.outer_ret.x.mode);

            let out_proph = if function.x.attrs.prophecy_dependent {
                Proph::Yes(ProphReason {
                    span: expr.span.clone(),
                    kind: ProphReasonKind::SpecConst(function.span.clone()),
                })
            } else {
                Proph::No
            };

            Ok((mode, out_proph))
        }
        ExprX::Call {
            target: CallTarget::Fun(CallTargetKind::ProofFn(param_modes, ret_mode), _, _, _, _),
            args: es,
            post_args: None,
            body,
        } => {
            assert!(body.is_none());

            // es = [FnProof, (...args...)]
            assert!(es.len() == 2);
            let binders = if let ExprX::Ctor(Dt::Tuple(_), _, binders, None) = &es[1].x {
                binders
            } else {
                return Err(error(&expr.span, "arguments must be a tuple"));
            };
            let mode_error_msg = "cannot call function with mode proof";
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, mode_error_msg));
            }
            if outer_mode != Mode::Proof {
                return Err(error(&expr.span, mode_error_msg));
            }
            outer_proph.outer_check(&expr.span, OuterProphReason::ProofFnCall)?;
            let p = check_expr_has_mode(
                ctxt,
                record,
                typing,
                Mode::Proof,
                &es[0],
                Mode::Proof,
                &Proph::No,
            )?;
            p.check(&expr.span, NoProphReason::ProofFnCall)?;
            assert!(param_modes.len() == binders.len());
            for (param_mode, binder) in param_modes.iter().zip(binders.iter()) {
                let arg = &binder.a;
                let p = check_expr_has_mode(
                    ctxt,
                    record,
                    typing,
                    Mode::Proof,
                    arg,
                    *param_mode,
                    &Proph::No,
                )?;
                p.check(&expr.span, NoProphReason::ProofFnCall)?;
            }

            Ok((*ret_mode, Proph::No))
        }
        ExprX::Call {
            target: CallTarget::Fun(kind, x, _, _, attrs),
            args: es,
            post_args: None,
            body,
        } => {
            assert!(attrs.autospec == AutospecUsage::Final);
            assert!(!attrs.const_var); // const_var is handled in ConstVar/StaticVar case

            let function = match ctxt.funs.get(x) {
                None => {
                    let name = crate::ast_util::path_as_friendly_rust_name(&x.path);
                    return Err(error(&expr.span, format!("cannot find function {}", name)));
                }
                Some(f) => f.clone(),
            };

            let mut out_proph = if function.x.attrs.prophecy_dependent {
                match kind {
                    CallTargetKind::DynamicResolved { resolved, .. } => {
                        let resolved_function = ctxt.funs.get(resolved).unwrap();
                        if resolved_function.x.attrs.prophecy_dependent {
                            Proph::Yes(ProphReason {
                                span: expr.span.clone(),
                                kind: ProphReasonKind::SpecFunction(resolved_function.span.clone()),
                            })
                        } else {
                            Proph::No
                        }
                    }
                    _ => Proph::Yes(ProphReason {
                        span: expr.span.clone(),
                        kind: ProphReasonKind::SpecFunction(function.span.clone()),
                    }),
                }
            } else {
                Proph::No
            };
            let (disallow_arg_proph, outer_proph_reason) = function_allows_proph(&function);
            if let Some(outer_proph_reason) = outer_proph_reason {
                outer_proph.outer_check(&expr.span, outer_proph_reason)?;
            }
            if function.x.mode == Mode::Exec {
                if let Some(collector) = typing.update_atomic_insts() {
                    if function.x.attrs.atomic {
                        collector.add_atomic(&expr.span);
                    } else {
                        // A call to `create_open_invariant_credit` or `spend_open_invariant_credit`
                        // is a no-op, so it's fine to include in an atomic block. And it's useful
                        // to be able to do so, so that we can nest an opening of an invariant
                        // inside an opening of another invariant. So we special-case these calls
                        // to not treat them as non-atomic.
                        if !ctxt
                            .special_paths
                            .is_create_or_spend_open_invariant_credit_path(&x.path)
                        {
                            collector.add_non_atomic(&expr.span);
                        }
                    }
                }
            }
            let mode_error_msg = || {
                if ctxt.special_paths.is_exec_nonstatic_call_path(&x.path) {
                    format!("to call a non-static function in ghost code, it must be a `spec_fn`")
                } else {
                    let name = crate::ast_util::path_as_friendly_rust_name(&x.path);
                    format!("cannot call function `{}` with mode {}", name, function.x.mode)
                }
            };
            if (function.x.mode == Mode::Exec) != (typing.block_ghostness == Ghost::Exec) {
                return Err(error(&expr.span, mode_error_msg()));
            }
            if !mode_le(outer_mode, function.x.mode) {
                return Err(error(&expr.span, mode_error_msg()));
            }
            for (param, arg) in function.x.params.iter().zip(es.iter()) {
                let param_mode = mode_join(outer_mode, param.x.mode);
                let p = check_expr_has_mode(
                    ctxt,
                    record,
                    typing,
                    param_mode,
                    arg,
                    param.x.mode,
                    outer_proph,
                )?;
                if let Some(disallow_arg_proph) = disallow_arg_proph {
                    p.check(&arg.span, disallow_arg_proph)?;
                };
                out_proph = out_proph.join(p);
            }
            if function.x.attrs.is_pin_new_unchecked {
                record.has_pin_new_unchecked = true;
            }
            if function.x.attrs.tracked_swap || function.x.attrs.tracked_take_option {
                if typing.block_ghostness == Ghost::Exec {
                    return Err(error(&expr.span, mode_error_msg()));
                }
                check_tracked_swap(ctxt, record, &expr, function.x.attrs.tracked_take_option)?;
            }
            if function.x.attrs.create_open_invariant_credit {
                if let Some((c, span)) = &typing.unbounded_ghost_context {
                    return Err(err_create_credit(*c, span, &expr.span));
                }
            }

            if let Some(expr) = body {
                let _ = check_expr(ctxt, record, typing, outer_mode, expect, expr, outer_proph)?;
            }

            Ok((function.x.outer_ret.x.mode, out_proph))
        }
        ExprX::Call { target: CallTarget::FnSpec(e0), args: es, post_args: None, body } => {
            assert!(body.is_none());
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot call spec function from exec mode"));
            }
            let mut proph =
                check_expr_has_mode(ctxt, record, typing, Mode::Spec, e0, Mode::Spec, outer_proph)?;
            for arg in es.iter() {
                let p = check_expr_has_mode(
                    ctxt,
                    record,
                    typing,
                    Mode::Spec,
                    arg,
                    Mode::Spec,
                    outer_proph,
                )?;
                proph = proph.join(p);
            }
            Ok((Mode::Spec, proph))
        }
        ExprX::Call {
            target: CallTarget::BuiltinSpecFun(f, _typs, _impl_paths),
            args: es,
            post_args: None,
            body,
        } => {
            assert!(body.is_none());
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot call spec function from exec mode"));
            }
            let mut proph = Proph::Yes(ProphReason {
                span: expr.span.clone(),
                kind: ProphReasonKind::ClosureSpecFun(crate::ast_util::builtin_spec_fun_name(f)),
            });
            for arg in es.iter() {
                let p = check_expr_has_mode(
                    ctxt,
                    record,
                    typing,
                    Mode::Spec,
                    arg,
                    Mode::Spec,
                    outer_proph,
                )?;
                proph = proph.join(p);
            }
            Ok((Mode::Spec, proph))
        }
        ExprX::Call { target: CallTarget::AssumeExternal, args: es, post_args: None, body } => {
            assert!(body.is_none());
            if typing.block_ghostness != Ghost::Exec {
                return Err(error(&expr.span, "cannot call external function from non-exec mode"));
            }
            for arg in es.iter() {
                check_expr_has_mode(
                    ctxt,
                    record,
                    typing,
                    Mode::Exec,
                    arg,
                    Mode::Exec,
                    outer_proph,
                )?;
            }
            Ok((Mode::Exec, Proph::No))
        }
        ExprX::Call { post_args: Some(_), .. } => {
            return Err(error(&expr.span, "ExprX::Call should not have `post_args` at this point"));
        }
        ExprX::ArrayLiteral(es) => {
            let modes = vec_map_result(es, |e| {
                check_expr(ctxt, record, typing, outer_mode, expect, e, outer_proph)
            })?;
            Ok(modes.into_iter().fold((Mode::Exec, Proph::No), mode_proph_join))
        }
        ExprX::Ctor(dt, variant, binders, update) => {
            let (variant_opt, mut mode) = match dt {
                Dt::Path(path) => {
                    let datatype = &ctxt.lookup.dts[path];
                    let variant = datatype.x.get_variant(variant);
                    let mode = datatype.x.mode;
                    (Some(variant), mode)
                }
                Dt::Tuple(_) => (None, Mode::Exec),
            };

            let get_field_mode = |field_ident: &crate::ast::Ident| {
                match variant_opt {
                    Some(variant) => get_field(&variant.fields, field_ident).a.1,
                    None => Mode::Exec, // tuple field is Mode exec
                }
            };

            let mut proph = Proph::No;

            for arg in binders.iter() {
                let field_mode = get_field_mode(&arg.name);
                let field_expect = Expect(expect.join(field_mode));
                let (arg_mode, arg_proph) = check_expr(
                    ctxt,
                    record,
                    typing,
                    mode_join(outer_mode, field_mode),
                    field_expect,
                    &arg.a,
                    outer_proph,
                )?;
                if !mode_le(arg_mode, field_mode) {
                    // allow this arg by weakening whole struct's mode
                    mode = mode_join(mode, arg_mode);
                }
                proph = proph.join(arg_proph);
            }

            let place_mode = if let Some(CtorUpdateTail { place, taken_fields }) = update {
                let place_expect = if typing.block_ghostness == Ghost::Exec {
                    Expect(Mode::Exec)
                } else {
                    let mut place_expect = Expect(Mode::Spec);
                    for (taken_field, _) in taken_fields.iter() {
                        let field_mode = get_field_mode(taken_field);
                        let field_mode_expect = expect.join(field_mode);
                        place_expect = Expect(place_expect.meet(field_mode_expect));
                    }
                    place_expect
                };

                let (place_mode, place_proph) = check_place(
                    ctxt,
                    record,
                    typing,
                    outer_mode,
                    place,
                    PlaceAccess::Read,
                    place_expect,
                    outer_proph,
                )?;

                for (taken_field, _) in taken_fields.iter() {
                    let field_mode = get_field_mode(taken_field);
                    let arg_mode = mode_join(place_mode, field_mode);
                    if !mode_le(arg_mode, field_mode) {
                        // allow this arg by weakening whole struct's mode
                        mode = mode_join(mode, arg_mode);
                    }
                }

                proph = proph.join(place_proph);
                Some(place_mode)
            } else {
                None
            };

            record.type_inv_info.ctor_needs_check.insert(expr.span.id, mode != Mode::Spec);
            if !matches!(dt, Dt::Tuple(_)) {
                record.erasure_modes.ctor_modes.push((expr.span.clone(), mode));
            }

            // Now that we've computed the final mode of this struct expr, go back through
            // all the 'take_fields' and see which ones require moves.
            if let Some(CtorUpdateTail { place: _, taken_fields }) = update {
                let place_mode = place_mode.unwrap();
                for (taken_field, read_kind) in taken_fields.iter() {
                    let field_mode = get_field_mode(taken_field);
                    let arg_mode = mode_join(place_mode, field_mode);
                    let expected_arg_mode = mode_join(field_mode, mode);

                    let final_read_kind = match expected_arg_mode {
                        Mode::Spec => ReadKind::Spec,
                        _ => read_kind.preliminary_kind,
                    };
                    record.read_kind_finals.insert(read_kind.id, final_read_kind);

                    if arg_mode == Mode::Exec
                        && typing.block_ghostness == Ghost::Ghost
                        && matches!(final_read_kind, ReadKind::Move(MoveExecToProofOkay::No))
                    {
                        return Err(move_exec_to_proof_error(
                            &expr.span,
                            &format!("(field `{taken_field:}` from the constructor tail)"),
                        ));
                    }
                }
            }

            Ok((mode, proph))
        }
        ExprX::NullaryOpr(crate::ast::NullaryOpr::ConstGeneric(_)) => Ok((Mode::Exec, Proph::No)),
        ExprX::NullaryOpr(crate::ast::NullaryOpr::TraitBound(..)) => Ok((Mode::Spec, Proph::No)),
        ExprX::NullaryOpr(crate::ast::NullaryOpr::TypEqualityBound(..)) => {
            Ok((Mode::Spec, Proph::No))
        }
        ExprX::NullaryOpr(crate::ast::NullaryOpr::ConstTypBound(..)) => Ok((Mode::Spec, Proph::No)),
        ExprX::Unary(UnaryOp::CoerceMode { op_mode, from_mode, to_mode, kind }, e1) => {
            // same as a call to an op_mode function with parameter from_mode and return to_mode
            if (*op_mode == Mode::Exec) != (typing.block_ghostness == Ghost::Exec) {
                return Err(error(
                    &expr.span,
                    format!(
                        "cannot perform operation with mode {}, {:?},\n{:?}",
                        op_mode, expr.x, e1
                    ),
                ));
            }
            if !mode_le(outer_mode, *op_mode) {
                return Err(error(
                    &expr.span,
                    format!("cannot perform operation with mode {}, {:?}", op_mode, expr.x),
                ));
            }
            let param_mode = mode_join(outer_mode, *from_mode);
            match kind {
                ModeCoercion::Constructor | ModeCoercion::Field => {
                    let (mode, proph) = check_expr(
                        ctxt,
                        record,
                        typing,
                        param_mode,
                        Expect(expect.join(*from_mode)),
                        e1,
                        outer_proph,
                    )?;
                    if *kind == ModeCoercion::Constructor {
                        let m = if !mode_le(mode, *from_mode) { mode } else { *to_mode };
                        let m = expect.join(m);
                        if m != Mode::Spec {
                            let reason = if *from_mode == Mode::Proof {
                                NoProphReason::TrackedWrap
                            } else {
                                NoProphReason::GhostWrap
                            };
                            proph.check(&expr.span, reason)?;
                        }
                        Ok((m, proph))
                    } else {
                        Ok((mode_join(mode, *to_mode), proph))
                    }
                }
            }
        }
        ExprX::Unary(UnaryOp::HeightTrigger, _) => {
            panic!("direct access to 'height' is not allowed")
        }
        ExprX::Unary(UnaryOp::MutRefFuture(source_name), e1) => {
            check_expr(ctxt, record, typing, Mode::Spec, Expect(Mode::Spec), e1, outer_proph)?;
            let proph = Proph::Yes(ProphReason {
                span: expr.span.clone(),
                kind: ProphReasonKind::MutRefFuture(*source_name),
            });
            Ok((Mode::Spec, proph))
        }
        ExprX::Unary(UnaryOp::MutRefCurrent, e1) => {
            let (_m, proph) =
                check_expr(ctxt, record, typing, Mode::Spec, Expect(Mode::Spec), e1, outer_proph)?;
            Ok((Mode::Spec, proph))
        }
        ExprX::Unary(_, e1) => {
            check_expr(ctxt, record, typing, outer_mode, expect, e1, outer_proph)
        }
        ExprX::UnaryOpr(UnaryOpr::LoopIsolationBoundary(_), e1) => {
            check_expr(ctxt, record, typing, outer_mode, expect, e1, outer_proph)
        }
        ExprX::UnaryOpr(UnaryOpr::ToDyn(..), e1) => {
            let (mode, proph) =
                check_expr(ctxt, record, typing, outer_mode, expect, e1, outer_proph)?;
            if matches!(&*crate::ast_util::undecorate_typ(&expr.typ), TypX::MutRef(_))
                && mode != Mode::Exec
            {
                return Err(error(
                    &expr.span,
                    "coercing mutable references to a trait object is not supported in spec/proof mode",
                ));
            }
            Ok((mode, proph))
        }
        ExprX::UnaryOpr(UnaryOpr::Box(_), _) => panic!("unexpected box"),
        ExprX::UnaryOpr(UnaryOpr::Unbox(_), _) => panic!("unexpected box"),
        ExprX::UnaryOpr(UnaryOpr::HasType(_), _) => panic!("internal error: HasType in modes.rs"),
        ExprX::UnaryOpr(UnaryOpr::IsVariant { .. }, e1) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot test variant in exec mode"));
            }
            check_expr(ctxt, record, typing, outer_mode, Expect(Mode::Spec), e1, outer_proph)
        }
        ExprX::UnaryOpr(
            UnaryOpr::Field(FieldOpr { datatype: _, variant: _, field: _, get_variant, check: _ }),
            e1,
        ) => {
            if !*get_variant {
                return Err(crate::messages::internal_error(
                    &expr.span,
                    "field accesses should be through Place nodes (except for builtin spec operators like `get_variant_field`)",
                ));
            }
            if *get_variant && typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot get variant in exec mode"));
            }
            let (_e1_mode, proph) =
                check_expr(ctxt, record, typing, outer_mode, expect, e1, outer_proph)?;

            let mode_read = Mode::Spec;
            Ok((mode_read, proph))
        }
        ExprX::UnaryOpr(UnaryOpr::IntegerTypeBound(_kind), e1) => {
            let (mode, proph) =
                check_expr(ctxt, record, typing, outer_mode, expect, e1, outer_proph)?;
            Ok((mode, proph))
        }
        ExprX::UnaryOpr(UnaryOpr::CustomErr(_), e1)
        | ExprX::UnaryOpr(UnaryOpr::ProofNote(_), e1)
        | ExprX::UnaryOpr(UnaryOpr::AutoDecreases | UnaryOpr::AutoLoopEnsures, e1) => {
            let proph =
                check_expr_has_mode(ctxt, record, typing, Mode::Spec, e1, Mode::Spec, outer_proph)?;
            Ok((Mode::Spec, proph))
        }
        ExprX::Logical(op, e1, e2) => {
            let op_mode = match op {
                LogicalOp::And | LogicalOp::Or => Mode::Exec,
                LogicalOp::Implies => Mode::Spec,
            };
            let outer_mode = match op {
                // because Implies isn't compiled, make it spec-only
                LogicalOp::Implies => Mode::Spec,
                _ => outer_mode,
            };
            let (mode1, proph1) =
                check_expr(ctxt, record, typing, outer_mode, Expect(op_mode), e1, outer_proph)?;
            // Join mode into the outer mode due to short-circuiting.
            // However, if in_pure is true, then we can treat the operation as
            // non-short-circuiting, so there is no need to join.
            let outer_proph2 = if typing.in_pure {
                outer_proph.clone()
            } else {
                outer_proph.clone().join(proph1.clone())
            };
            let (mode2, proph2) =
                check_expr(ctxt, record, typing, outer_mode, Expect(op_mode), e2, &outer_proph2)?;
            Ok((mode_join(op_mode, mode_join(mode1, mode2)), proph1.join(proph2)))
        }
        ExprX::Binary(op, e1, e2) => {
            let op_mode = match op {
                BinaryOp::Eq(mode) => *mode,
                BinaryOp::HeightCompare { .. } => Mode::Spec,
                _ => Mode::Exec,
            };
            let outer_mode = match op {
                BinaryOp::HeightCompare { .. } => Mode::Spec,
                _ => outer_mode,
            };
            let (mode1, proph1) =
                check_expr(ctxt, record, typing, outer_mode, Expect(op_mode), e1, outer_proph)?;
            let (mode2, proph2) =
                check_expr(ctxt, record, typing, outer_mode, Expect(op_mode), e2, outer_proph)?;
            Ok((mode_join(op_mode, mode_join(mode1, mode2)), proph1.join(proph2)))
        }
        ExprX::BinaryOpr(crate::ast::BinaryOpr::ExtEq(..), e1, e2) => {
            let proph1 =
                check_expr_has_mode(ctxt, record, typing, Mode::Spec, e1, Mode::Spec, outer_proph)?;
            let proph2 =
                check_expr_has_mode(ctxt, record, typing, Mode::Spec, e2, Mode::Spec, outer_proph)?;
            Ok((Mode::Spec, proph1.join(proph2)))
        }
        ExprX::Multi(MultiOp::Chained(_), es) => {
            let mut proph = Proph::No;
            for e in es.iter() {
                let p = check_expr_has_mode(
                    ctxt,
                    record,
                    typing,
                    Mode::Spec,
                    e,
                    Mode::Spec,
                    outer_proph,
                )?;
                proph = proph.join(p);
            }
            Ok((Mode::Spec, proph))
        }
        ExprX::Quant(_, binders, e1) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use `forall`/`exists` in exec mode"));
            }
            let mut typing = typing.push_var_scope();
            for binder in binders.iter() {
                typing.insert(&binder.name, Mode::Spec, Some(ProphVar::No));
            }
            let mut typing = typing.push_in_pure(true);
            let proph = check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                Mode::Spec,
                e1,
                Mode::Spec,
                outer_proph,
            )?;
            Ok((Mode::Spec, proph))
        }
        ExprX::Closure(params, body) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use `spec_fn` closure in `exec` mode"));
            }
            let mut typing = typing.push_var_scope();
            for binder in params.iter() {
                typing.insert(&binder.name, Mode::Spec, Some(ProphVar::No));
            }
            let mut typing = typing.push_in_pure(true);
            let mut typing = typing.push_atomic_insts(None);
            let p = check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                Mode::Spec,
                body,
                Mode::Spec,
                outer_proph,
            )?;
            Ok((Mode::Spec, p))
        }
        ExprX::NonSpecClosure {
            params,
            proof_fn_modes,
            ret,
            requires,
            ensures,
            mask_spec,
            body,
            external_spec,
        } => {
            // This should not be filled in yet
            assert!(external_spec.is_none());
            let (is_proof, param_modes, ret_mode, closure_mode) =
                if let Some((param_modes, ret_mode)) = proof_fn_modes {
                    (true, param_modes.clone(), *ret_mode, Mode::Proof)
                } else {
                    let param_modes = Arc::new(params.iter().map(|_| Mode::Exec).collect());
                    (false, param_modes, Mode::Exec, Mode::Exec)
                };

            if !is_proof && (typing.block_ghostness != Ghost::Exec || outer_mode != Mode::Exec) {
                return Err(error(
                    &expr.span,
                    "closure in ghost code must be marked as a `spec_fn` by wrapping it in `closure_to_fn_spec` (this should happen automatically in the Verus syntax macro)",
                ));
            }
            if is_proof && (typing.block_ghostness == Ghost::Exec || outer_mode != Mode::Proof) {
                return Err(error(&expr.span, "proof closure can only appear in proof mode"));
            }
            let mut typing = typing.push_var_scope();
            assert!(param_modes.len() == params.len());
            for (param_mode, binder) in param_modes.iter().zip(params.iter()) {
                typing.insert(&binder.name, *param_mode, Some(ProphVar::No));
            }
            let mut typing = typing.push_atomic_insts(None);
            let mut typing = typing.push_ret_mode(Some(ret_mode));

            {
                let mut ghost_typing = typing.push_block_ghostness(Ghost::Ghost);
                let mut ghost_typing = ghost_typing.push_in_pure(true);
                for req in requires.iter() {
                    check_expr_has_mode(
                        ctxt,
                        record,
                        &mut ghost_typing,
                        Mode::Spec,
                        req,
                        Mode::Spec,
                        &Proph::No,
                    )?;
                }

                if let Some(mask_spec) = &mask_spec {
                    for expr in mask_spec.exprs().iter() {
                        check_expr_has_mode(
                            ctxt,
                            record,
                            &mut ghost_typing,
                            Mode::Spec,
                            expr,
                            Mode::Spec,
                            &Proph::No,
                        )?;
                    }
                }

                let mut ens_typing = ghost_typing.push_var_scope();
                ens_typing.insert(&ret.name, Mode::Spec, Some(ProphVar::No));
                for ens in ensures.iter() {
                    check_expr_has_mode(
                        ctxt,
                        record,
                        &mut ens_typing,
                        Mode::Spec,
                        ens,
                        Mode::Spec,
                        &Proph::No,
                    )?;
                }
            }

            let mut body_typing = if is_proof {
                typing.push_unbounded_ghost_context(UnboundedGhostContext::Closure, &expr.span)
            } else {
                typing
            };
            let p = check_expr_has_mode(
                ctxt,
                record,
                &mut body_typing,
                outer_mode,
                body,
                ret_mode,
                &Proph::No,
            )?;
            p.check(&expr.span, NoProphReason::Return)?;

            Ok((closure_mode, Proph::No))
        }
        ExprX::ExecFnByName(fun) => {
            let function = ctxt.funs.get(fun).unwrap();
            if function.x.mode != Mode::Exec {
                // Could probably support 'proof' functions (in ghost code) as well
                return Err(error(
                    &expr.span,
                    "cannot use a function as a value unless it has mode `exec`",
                ));
            }

            Ok((outer_mode, Proph::No))
        }
        ExprX::Choose { params, cond, body } => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use choose in exec mode"));
            }
            let mut typing = typing.push_var_scope();
            for binder in params.iter() {
                typing.insert(&binder.name, Mode::Spec, Some(ProphVar::No));
            }
            let mut typing = typing.push_in_pure(true);
            let proph1 = check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                Mode::Spec,
                cond,
                Mode::Spec,
                &outer_proph,
            )?;
            let proph2 = check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                Mode::Spec,
                body,
                Mode::Spec,
                &outer_proph,
            )?;
            let proph = proph1.join(proph2);
            Ok((Mode::Spec, proph))
        }
        ExprX::WithTriggers { triggers, body } => {
            for trigger in triggers.iter() {
                for term in trigger.iter() {
                    check_expr_has_mode(
                        ctxt,
                        record,
                        typing,
                        Mode::Spec,
                        term,
                        Mode::Spec,
                        outer_proph,
                    )?;
                }
            }
            let proph = check_expr_has_mode(
                ctxt,
                record,
                typing,
                Mode::Spec,
                body,
                Mode::Spec,
                outer_proph,
            )?;
            Ok((Mode::Spec, proph))
        }
        ExprX::Assign { place, rhs, op: _, resolve: _, typ } => {
            if typing.in_assert_by_body {
                return Err(error(
                    &expr.span,
                    "assignment is not allowed in `assert ... by` statement",
                ));
            }
            if typing.in_proof_in_spec {
                return Err(error(&expr.span, "assignment is not allowed inside spec"));
            }
            if typing.in_pure {
                return Err(error(&expr.span, "assignment is not allowed inside pure context"));
            }
            if let (PlaceX::Local(xl), ExprX::ReadPlace(pr, _)) = (&place.x, &rhs.x) {
                if let PlaceX::Local(xr) = &pr.x {
                    // Special case mode inference just for our encoding of "let tracked pat = ..."
                    // in Rust as "let xl; ... { let pat ... xl = xr; }".
                    if let Some(span) = typing.to_be_inferred(xl) {
                        let (mode, pv) = typing.get(xr, &rhs.span)?;
                        typing.infer_as(xl, mode, pv.clone());
                        record.var_modes.insert(xl.clone(), mode);
                        record.erasure_modes.binder_modes.push((span, mode));
                    }
                }
            }

            let (lhs_mode, lhs_proph, rhs_proph) = match &place.x {
                PlaceX::Local(xl) if typing.proph_to_be_inferred(xl) => {
                    // Special case the delayed inference of a variable's propheticness
                    let rhs_proph = check_expr_has_mode(
                        ctxt,
                        record,
                        typing,
                        outer_mode,
                        rhs,
                        Mode::Spec,
                        outer_proph,
                    )?;
                    let pv = rhs_proph.to_inferred_proph_var();
                    typing.infer_proph_as(xl, pv);
                    let (lhs_mode, lhs_proph) = check_place(
                        ctxt,
                        record,
                        typing,
                        outer_mode,
                        place,
                        PlaceAccess::MutAssign(typ.clone()),
                        Expect::none(),
                        outer_proph,
                    )?;
                    (lhs_mode, lhs_proph, rhs_proph)
                }
                _ => {
                    let (lhs_mode, lhs_proph) = check_place(
                        ctxt,
                        record,
                        typing,
                        outer_mode,
                        place,
                        PlaceAccess::MutAssign(typ.clone()),
                        Expect::none(),
                        outer_proph,
                    )?;
                    let rhs_proph = check_expr_has_mode(
                        ctxt,
                        record,
                        typing,
                        outer_mode,
                        rhs,
                        lhs_mode,
                        outer_proph,
                    )?;
                    (lhs_mode, lhs_proph, rhs_proph)
                }
            };

            if matches!(lhs_proph, Proph::No) {
                outer_proph.outer_check(&expr.span, OuterProphReason::AssignToNonProphPlace)?;
                rhs_proph.check(&expr.span, NoProphReason::AssignToNonProphPlace)?;
            }

            Ok((lhs_mode, Proph::No))
        }
        ExprX::Fuel(_, _, _) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use `reveal`/`hide` in exec mode")
                    .help("wrap the reveal call in a `proof` block"));
            }
            Ok((outer_mode, Proph::No))
        }
        ExprX::RevealString(_) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use `reveal_strlit` in exec mode")
                    .help("wrap the `reveal_strlit` call in a `proof` block"));
            }
            Ok((outer_mode, Proph::No))
        }
        ExprX::RevealByteString(_) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use `reveal_byteslit` in exec mode")
                    .help("wrap the `reveal_byteslit` call in a `proof` block"));
            }
            Ok((outer_mode, Proph::No))
        }
        ExprX::Header(_) => panic!("internal error: Header shouldn't exist here"),
        ExprX::AssertAssumeUserDefinedTypeInvariant { is_assume: true, expr, fun: _ } => {
            check_expr_has_mode(ctxt, record, typing, outer_mode, expr, Mode::Proof, outer_proph)?;
            Ok((outer_mode, Proph::No))
        }
        ExprX::AssertAssumeUserDefinedTypeInvariant { .. } => {
            panic!("internal error: AssertAssumeUserDefinedTypeInvariant shouldn't exist here")
        }
        ExprX::AssertAssume { is_assume: _, expr: e, msg: _ } => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use assert or assume in exec mode"));
            }
            let mut typing = typing.push_in_pure(true);
            check_expr_has_mode(ctxt, record, &mut typing, Mode::Spec, e, Mode::Spec, outer_proph)?;
            Ok((outer_mode, Proph::No))
        }
        ExprX::AssertBy { vars, require, ensure, proof } => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use `assert ... by` in exec mode")
                    .help("use a `proof` block"));
            }
            // REVIEW: we could allow proof vars when vars.len() == 0,
            // but we'd have to implement the proper lifetime checking in erase.rs
            let mut typing = typing.push_var_scope();
            for var in vars.iter() {
                typing.insert(&var.name, Mode::Spec, Some(ProphVar::No));
            }
            {
                let mut typing0 = typing.push_in_pure(true);
                check_expr_has_mode(
                    ctxt,
                    record,
                    &mut typing0,
                    Mode::Spec,
                    require,
                    Mode::Spec,
                    outer_proph,
                )?;
                check_expr_has_mode(
                    ctxt,
                    record,
                    &mut typing0,
                    Mode::Spec,
                    ensure,
                    Mode::Spec,
                    outer_proph,
                )?;
            }
            let mut typing = typing.push_in_assert_by_body(true);
            check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                Mode::Proof,
                proof,
                Mode::Proof,
                outer_proph,
            )?;
            Ok((Mode::Proof, Proph::No))
        }
        ExprX::AssertQuery { requires, ensures, proof, mode } => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use assert in exec mode"));
            }
            {
                let mut typing0 = typing.push_in_pure(true);
                let mut typing0 = typing0.push_in_assert_query(Some(*mode));
                for req in requires.iter() {
                    check_expr_has_mode(
                        ctxt,
                        record,
                        &mut typing0,
                        Mode::Spec,
                        req,
                        Mode::Spec,
                        outer_proph,
                    )?;
                }
                for ens in ensures.iter() {
                    check_expr_has_mode(
                        ctxt,
                        record,
                        &mut typing0,
                        Mode::Spec,
                        ens,
                        Mode::Spec,
                        outer_proph,
                    )?;
                }
            }
            let mut typing = typing.push_in_assert_by_body(true);
            check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                Mode::Proof,
                proof,
                Mode::Proof,
                outer_proph,
            )?;
            Ok((Mode::Proof, Proph::No))
        }
        ExprX::AssertCompute(e, _) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use assert in exec mode"));
            }
            let mut typing = typing.push_in_pure(true);
            check_expr_has_mode(ctxt, record, &mut typing, Mode::Spec, e, Mode::Spec, outer_proph)?;
            Ok((Mode::Proof, Proph::No))
        }
        ExprX::If(e1, e2, e3) => {
            let condition_expect = match typing.block_ghostness {
                Ghost::Exec => Expect(Mode::Exec),
                Ghost::Ghost => Expect(Mode::Spec),
            };
            let (mode1, cond_proph) =
                check_expr(ctxt, record, typing, outer_mode, condition_expect, e1, outer_proph)?;
            if typing.block_ghostness == Ghost::Exec && mode1 != Mode::Exec {
                return Err(error(&expr.span, "condition must have mode exec"));
            }

            let mode_branch = match (outer_mode, mode1) {
                (Mode::Exec, Mode::Spec) => Mode::Proof,
                _ => outer_mode,
            };
            let outer_proph_branch = outer_proph.clone().join(cond_proph.clone());
            let (mode2, proph2) =
                check_expr(ctxt, record, typing, mode_branch, expect, e2, &outer_proph_branch)?;
            match e3 {
                None => Ok((mode2, cond_proph.join(proph2))),
                Some(e3) => {
                    let (mode3, proph3) = check_expr(
                        ctxt,
                        record,
                        typing,
                        mode_branch,
                        expect,
                        e3,
                        &outer_proph_branch,
                    )?;
                    Ok((mode_join(mode2, mode3), cond_proph.join(proph2).join(proph3)))
                }
            }
        }
        ExprX::Match(e1, arms, _assert_irrefutable) => {
            if matches!(typing.block_ghostness, Ghost::Ghost) && !typing.in_pure {
                record.assert_irrefutable.insert(expr.span.id);
            }

            let scrutinee_expect = Expect::none();
            let guard_condition_expect = match typing.block_ghostness {
                Ghost::Exec => Expect(Mode::Exec),
                Ghost::Ghost => Expect(Mode::Spec),
            };

            let (mode1, proph1) = check_place(
                ctxt,
                record,
                typing,
                outer_mode,
                e1,
                PlaceAccess::Read,
                scrutinee_expect,
                outer_proph,
            )?;
            if typing.block_ghostness == Ghost::Exec && mode1 != Mode::Exec {
                return Err(error(&expr.span, "exec code cannot match on non-exec value"));
            }

            match (mode1, arms.len()) {
                (Mode::Spec, 0) => {
                    // We treat spec types as inhabited,
                    // so empty matches on spec values would be unsound.
                    return Err(error(&expr.span, "match must have at least one arm"));
                }
                _ => {}
            }
            let mut final_mode = outer_mode;
            let mut final_proph = proph1.clone();
            let mut arm_outer_proph = outer_proph.clone().join(proph1);
            let proph_for_binders = match &arm_outer_proph {
                Proph::No => ProphVar::No,
                Proph::Yes(reason) => {
                    ProphVar::Yes(ProphVarReason::Inferred(Rc::new(reason.clone())))
                }
            };
            for arm in arms.iter() {
                let mut typing = typing.push_var_scope();
                add_pattern(
                    ctxt,
                    record,
                    &mut typing,
                    outer_mode,
                    mode1,
                    Some(proph_for_binders.clone()),
                    &arm.x.pattern,
                    mode1 == Mode::Exec,
                )?;
                let arm_outer_mode = match (outer_mode, mode1) {
                    (Mode::Exec, Mode::Spec | Mode::Proof) => Mode::Proof,
                    (m, _) => m,
                };
                let (guard_mode, guard_proph) = check_expr(
                    ctxt,
                    record,
                    &mut typing,
                    arm_outer_mode,
                    guard_condition_expect,
                    &arm.x.guard,
                    &arm_outer_proph,
                )?;

                if typing.block_ghostness == Ghost::Exec
                    && arm.x.has_guard()
                    && guard_mode != Mode::Exec
                {
                    return Err(error(&expr.span, "pattern guard must have mode exec"));
                }

                arm_outer_proph = arm_outer_proph.join(guard_proph.clone());
                // REVIEW: does this need to accumulate modes from previous guards?
                // By the formalism, yes, but right now it seems to be redundant with
                // the ghost-blocks check.
                let arm_outer_mode = match (arm_outer_mode, guard_mode) {
                    (Mode::Exec, Mode::Spec | Mode::Proof) => Mode::Proof,
                    (m, _) => m,
                };
                let (arm_mode, arm_proph) = check_expr(
                    ctxt,
                    record,
                    &mut typing,
                    arm_outer_mode,
                    expect,
                    &arm.x.body,
                    &arm_outer_proph,
                )?;
                final_mode = mode_join(final_mode, arm_mode);
                final_proph = final_proph.join(guard_proph).join(arm_proph);
            }
            Ok((final_mode, final_proph))
        }
        ExprX::Loop {
            cond,
            body,
            invs,
            decrease,
            loop_isolation: _,
            allow_complex_invariants: _,
            is_for_loop: _,
            label,
            assume_termination: _,
            atomic_call: _,
            known_no_back_edge: _,
            source,
        } => {
            let mut typing = typing.push_loop(label.clone(), Loop { ghost_loop: false });

            // We could also allow this for proof, if we check it for termination
            if typing.block_ghostness != Ghost::Exec {
                return Err(error(
                    &expr.span,
                    format!("cannot use {source:#} in proof or spec mode"),
                ));
            }
            if let Some(collector) = typing.update_atomic_insts() {
                collector.add_loop(&expr.span)
            }
            if let Some(cond) = cond {
                let cond_proph = check_expr_has_mode(
                    ctxt,
                    record,
                    &mut typing,
                    outer_mode,
                    cond,
                    Mode::Exec,
                    &Proph::No,
                )?;
                cond_proph.check(&cond.span, NoProphReason::LoopCondition)?;
            }
            check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                outer_mode,
                body,
                Mode::Exec,
                &Proph::No,
            )?;
            for inv in invs.iter() {
                let mut typing = typing.push_block_ghostness(Ghost::Ghost);
                let mut typing = typing.push_in_pure(true);
                check_expr_has_mode(
                    ctxt,
                    record,
                    &mut typing,
                    Mode::Spec,
                    &inv.inv,
                    Mode::Spec,
                    outer_proph,
                )?;
            }
            for dec in decrease.iter() {
                let mut typing = typing.push_block_ghostness(Ghost::Ghost);
                let mut typing = typing.push_in_pure(true);
                let dec_proph = check_expr_has_mode(
                    ctxt,
                    record,
                    &mut typing,
                    Mode::Spec,
                    dec,
                    Mode::Spec,
                    outer_proph,
                )?;
                dec_proph.check(&dec.span, NoProphReason::DecreasesClause)?;
            }
            Ok((Mode::Exec, Proph::No))
        }
        ExprX::Return(e1) => {
            match (ctxt.fun_mode, typing.block_ghostness) {
                (Mode::Exec, Ghost::Exec) => {}
                (Mode::Proof, _) => {}
                (Mode::Spec, _) => {}
                (Mode::Exec, _) => {
                    return Err(error(
                        &expr.span,
                        "cannot return from non-exec code in exec function",
                    ));
                }
            }
            if typing.in_assert_by_body {
                return Err(error(
                    &expr.span,
                    "return is not allowed in `assert ... by` statements",
                ));
            }
            if typing.in_proof_in_spec {
                return Err(error(&expr.span, "return is not allowed inside spec"));
            }
            if typing.in_pure {
                return Err(error(&expr.span, "return is not allowed in pure context"));
            }
            if let Some(e1) = e1 {
                let expect = match typing.ret_mode {
                    Some(mode) => Expect(mode),
                    None => Expect::none(),
                };
                let (mode, proph) =
                    check_expr(ctxt, record, typing, outer_mode, expect, e1, outer_proph)?;
                if is_unit(&e1.typ) {
                    return Ok((Mode::Exec, Proph::No));
                }
                match typing.ret_mode {
                    None => return Err(internal_error(&expr.span, "missing return type")),
                    Some(ret_mode) => {
                        if !mode_le(mode, ret_mode) {
                            return Err(error(
                                &expr.span,
                                format!("expression has mode {}, expected mode {}", mode, ret_mode),
                            ));
                        }
                    }
                }
                proph.check(&expr.span, NoProphReason::Return)?;
            }
            Ok((Mode::Exec, Proph::No))
        }
        ExprX::BreakOrContinue { label, is_break: _, value } => {
            if outer_mode != Mode::Exec && !typing.get_loop(label).ghost_loop {
                return Err(error(
                    &expr.span,
                    "`break`/`continue` is not allowed outside executable context",
                ));
            }
            if typing.in_assert_by_body {
                return Err(error(
                    &expr.span,
                    "`break`/`continue` is not allowed in `assert ... by` statements",
                ));
            }
            if typing.in_proof_in_spec {
                return Err(error(&expr.span, "`break`/`continue` is not allowed inside spec"));
            }
            if typing.in_pure {
                return Err(error(&expr.span, "`break`/`continue` is not allowed in pure context"));
            }
            if let Some(value) = value {
                check_expr_has_mode(
                    ctxt,
                    record,
                    typing,
                    outer_mode,
                    value,
                    Mode::Exec,
                    &Proph::No,
                )?;
            }
            Ok((Mode::Exec, Proph::No))
        }
        ExprX::Ghost { alloc_wrapper, tracked, expr: e1 } => {
            let block_ghostness = match (typing.block_ghostness, alloc_wrapper, tracked) {
                (Ghost::Exec, false, false) => {
                    if !is_unit(&e1.typ) {
                        return Err(error(&expr.span, "proof block must have type ()"));
                    }
                    Ghost::Ghost
                }
                (_, false, false) => {
                    return Err(error(&expr.span, "already in proof mode"));
                }
                (Ghost::Exec, false, true) => {
                    return Err(error(
                        &expr.span,
                        "cannot mark expression as tracked in exec mode",
                    ));
                }
                (Ghost::Ghost, false, true) => Ghost::Ghost,
                (Ghost::Exec, true, _) => Ghost::Ghost,
                (Ghost::Ghost, true, _) => {
                    return Err(error(
                        &expr.span,
                        "`Ghost(...)` or `Tracked(...)` can only be used in exec mode",
                    ));
                }
            };
            let mut typing = typing.push_block_ghostness(block_ghostness);
            let outer_mode = match (outer_mode, block_ghostness) {
                (Mode::Exec, Ghost::Ghost) => Mode::Proof,
                _ => outer_mode,
            };
            let m = if *tracked { Mode::Proof } else { Mode::Spec };
            let inner_mode = check_expr(
                ctxt,
                record,
                &mut typing,
                outer_mode,
                Expect(expect.join(m)),
                e1,
                outer_proph,
            )?;
            let mode = if *alloc_wrapper {
                let (inner_read, inner_proph) = inner_mode;
                let target_mode = if *tracked { Mode::Proof } else { Mode::Spec };
                if !mode_le(inner_read, target_mode) {
                    return Err(error(
                        &expr.span,
                        format!(
                            "expression has mode {}, expected mode {}",
                            inner_read, target_mode
                        ),
                    ));
                }
                (Mode::Exec, inner_proph)
            } else {
                inner_mode
            };
            if is_unit(&e1.typ) {
                // A unit-valued Ghost/Tracked block (e.g. a proof block) carries no information
                // in its value, so it can't leak a prophetic value.
                // (Any effects that depend on prophetic values, such as assignments
                // or calls to proof functions with tracked parameters, are checked
                // separately via outer_proph.)
                return Ok((mode.0, Proph::No));
            }
            if mode.0 != Mode::Spec {
                mode.1.check(
                    &expr.span,
                    if *tracked { NoProphReason::TrackedWrap } else { NoProphReason::GhostWrap },
                )?;
            }
            return Ok(mode);
        }
        ExprX::ProofInSpec(e1) => {
            match (typing.block_ghostness, outer_mode) {
                (Ghost::Ghost, Mode::Spec) => {}
                (Ghost::Ghost, Mode::Proof) => {
                    return Err(error(&expr.span, "already in proof mode"));
                }
                _ => {
                    // The syntax macro should never lead us to this case
                    return Err(error(&expr.span, "unexpected proof block"));
                }
            }
            if !is_unit(&e1.typ) {
                return Err(error(&expr.span, "proof block must have type ()"));
            }
            let mut typing = typing.push_in_proof_in_spec(true);
            check_expr(ctxt, record, &mut typing, Mode::Proof, Expect(Mode::Spec), e1, outer_proph)
        }
        ExprX::Block(ss, Some(e1)) if ss.len() == 0 => {
            return check_expr(ctxt, record, typing, outer_mode, expect, e1, outer_proph);
        }
        ExprX::Block(ss, e1) => {
            check_block(ctxt, record, typing, outer_mode, expect, ss, e1, outer_proph)
        }
        ExprX::OpenInvariantBegin(credit, inv, _atomicity) => {
            if !typing.take_allowed_open_inv_op(expr) {
                return Err(error(
                    &expr.span,
                    "the result of opening an invariant must be bound directly \
                    by a statement `let tracked pat = ...;` or `x = ...;` \
                    (in a block, or in a `proof` block that is a statement of a block)",
                ));
            }
            if outer_mode == Mode::Spec {
                return Err(error(&expr.span, "cannot open invariant in spec mode"));
            }

            let mut ghost_typing = typing.push_block_ghostness(Ghost::Ghost);
            let (mode0, proph0) = check_expr(
                ctxt,
                record,
                &mut ghost_typing,
                outer_mode,
                Expect(Mode::Proof),
                credit,
                outer_proph,
            )?;
            proph0.check(&expr.span, NoProphReason::OpenInvariantArg)?;
            let (mode1, proph1) = check_expr(
                ctxt,
                record,
                &mut ghost_typing,
                outer_mode,
                Expect(Mode::Proof),
                inv,
                outer_proph,
            )?;
            proph1.check(&expr.span, NoProphReason::OpenInvariantArg)?;
            drop(ghost_typing);

            if mode0 != Mode::Proof {
                return Err(error(&credit.span, "Credit must be Proof mode."));
            }
            if mode1 != Mode::Proof {
                return Err(error(&inv.span, "invariant must be proof mode"));
            }
            Ok((Mode::Proof, Proph::No))
        }
        ExprX::OpenInvariantEnd(guard, value) => {
            if !typing.take_allowed_open_inv_op(expr) {
                return Err(error(
                    &expr.span,
                    "`open_invariant_end` must be a statement in the same block as the \
                    statement that opened the invariant \
                    (or in a `proof` block that is a statement of that block)",
                ));
            }
            if outer_mode == Mode::Spec {
                return Err(error(&expr.span, "cannot close invariant in spec mode"));
            }

            let mut ghost_typing = typing.push_block_ghostness(Ghost::Ghost);
            let (mode0, _proph0) = check_expr(
                ctxt,
                record,
                &mut ghost_typing,
                outer_mode,
                Expect(Mode::Proof),
                guard,
                outer_proph,
            )?;
            let (mode1, proph1) = check_expr(
                ctxt,
                record,
                &mut ghost_typing,
                outer_mode,
                Expect(Mode::Proof),
                value,
                outer_proph,
            )?;
            proph1.check(&value.span, NoProphReason::OpenInvariantArg)?;
            drop(ghost_typing);

            if mode0 != Mode::Proof {
                return Err(error(&guard.span, "invariant guard must be proof mode"));
            }
            if mode1 != Mode::Proof {
                return Err(error(&value.span, "value returned to invariant must be proof mode"));
            }
            Ok((Mode::Exec, Proph::No))
        }
        ExprX::TryOpenAtomicUpdate(au, x_bind, body) => {
            if outer_mode == Mode::Spec {
                return Err(error(&expr.span, "cannot open atomic update in spec mode"));
            }

            record.var_modes.insert(x_bind.name.clone(), Mode::Proof);

            let (au_mode, _au_proph) = {
                let mut ghost_typing = typing.push_block_ghostness(Ghost::Ghost);
                check_expr(
                    ctxt,
                    record,
                    &mut ghost_typing,
                    outer_mode,
                    Expect::none(),
                    au,
                    outer_proph,
                )?
            };

            if au_mode != Mode::Proof {
                return Err(error(&au.span, "atomic update must be proof mode"));
            }

            let mut typing = typing.push_var_scope();
            typing.insert(&x_bind.name, Mode::Proof, Some(ProphVar::No));

            if typing.atomic_insts.is_some() || outer_mode != Mode::Exec {
                check_expr(
                    ctxt,
                    record,
                    &mut typing,
                    outer_mode,
                    Expect::none(),
                    body,
                    outer_proph,
                )?;
            } else {
                let mut typing = typing.push_atomic_insts(Some(AtomicInstCollector::new()));
                check_expr(
                    ctxt,
                    record,
                    &mut typing,
                    outer_mode,
                    Expect::none(),
                    body,
                    outer_proph,
                )?;
                typing
                    .atomic_insts
                    .as_ref()
                    .unwrap()
                    .validate(&body.span, ValidateCtx::OpenAtomicUpdate)?;
            }

            Ok((Mode::Exec, Proph::No))
        }
        ExprX::AtomicUpdateInitDummy => {
            // Nothing to do here.
            Ok((Mode::Exec, Proph::No))
        }
        ExprX::Atomically(_kind, au, e) => {
            // REVIEW: This is rather complicated since the atomic function call is encoded
            // using a loop in proof mode, which is currently not allowed in Verus.
            // We get around this by partially destructing the body of the atomic function call,
            // finding the loop and mode checking it manually.

            let ExprX::Block(stmts, Some(e)) = &e.x else {
                return Err(error(
                    &expr.span,
                    "malformed atomic function call; please do not use `vstd::atomic::atomically` directly",
                ));
            };

            record.var_modes.insert(au.clone(), Mode::Proof);

            typing.insert_var_mode(au, VarMode::Mode(Mode::Spec, ProphVar::No));
            let mut typing = typing.push_block_ghostness(Ghost::Ghost);
            let mut typing = typing.push_var_multi_scope();

            for stmt in stmts.iter() {
                typing.add_var_multi_scope();
                check_stmt(ctxt, record, &mut typing, outer_mode, stmt, outer_proph)?;
            }

            let (e, loop_is_infinite) = match &e.x {
                ExprX::NeverToAny(e) => (e, true),
                _ => (e, false),
            };

            if let ExprX::Loop { body, invs, label, .. } = &e.x {
                let mut typing = typing.push_loop(label.clone(), Loop { ghost_loop: true });

                {
                    let mut typing = typing.push_block_ghostness(Ghost::Ghost);
                    let mut typing = typing.push_unbounded_ghost_context(
                        UnboundedGhostContext::AtomicallyLoop,
                        &e.span,
                    );
                    check_expr_has_mode(
                        ctxt,
                        record,
                        &mut typing,
                        Mode::Proof,
                        body,
                        Mode::Proof,
                        outer_proph,
                    )?;
                }

                for inv in invs.iter() {
                    let mut typing = typing.push_block_ghostness(Ghost::Ghost);
                    let mut typing = typing.push_in_pure(true);
                    check_expr_has_mode(
                        ctxt,
                        record,
                        &mut typing,
                        Mode::Spec,
                        &inv.inv,
                        Mode::Spec,
                        outer_proph,
                    )?;
                }

                if loop_is_infinite {
                    let err = error(&expr.span, "atomic function call forms an infinite loop")
                        .help("make sure to `break` this loop if the update function succeeded");

                    return Err(err);
                }
            } else {
                let mut typing = typing.push_block_ghostness(Ghost::Ghost);
                check_expr_has_mode(
                    ctxt,
                    record,
                    &mut typing,
                    Mode::Proof,
                    e,
                    Mode::Proof,
                    outer_proph,
                )?;
            }

            Ok((Mode::Proof, Proph::No))
        }
        ExprX::Update(e) => {
            if outer_mode != Mode::Proof {
                return Err(error(&expr.span, "update function must be called in proof mode"));
            }

            check_expr_has_mode(ctxt, record, typing, Mode::Proof, e, Mode::Proof, outer_proph)?;
            Ok((Mode::Proof, Proph::No))
        }
        ExprX::InvMask(mask_spec) => {
            let proph = mask_spec
                .exprs()
                .iter()
                .map(|expr| {
                    let mut typing = typing.push_block_ghostness(Ghost::Ghost);
                    let mut typing = typing.push_in_pure(true);
                    check_expr_has_mode(
                        ctxt,
                        record,
                        &mut typing,
                        Mode::Spec,
                        expr,
                        Mode::Spec,
                        outer_proph,
                    )
                })
                .try_fold(Proph::No, |acc, res| res.map(|p| acc.join(p)))?;

            Ok((Mode::Spec, proph))
        }
        ExprX::AirStmt(_) => Ok((Mode::Exec, Proph::No)),
        ExprX::NeverToAny(e) => {
            let expect = Expect(expect.meet(Mode::Proof));
            let (mode, _p) = check_expr(ctxt, record, typing, outer_mode, expect, e, outer_proph)?;
            if mode == Mode::Spec {
                return Err(error(&expr.span, "never-to-any coercion is not allowed in spec mode"));
            }
            Ok((mode, Proph::No))
        }
        ExprX::Nondeterministic => {
            panic!("Nondeterministic is not created by user code right now");
        }
        ExprX::ImplicitReborrowOrSpecRead(place, _, _)
            if expect.0 == Mode::Spec || outer_mode == Mode::Spec || typing.in_pure =>
        {
            if let Some(m) = &mut record.infer_spec_for_implicit_reborrows {
                let found = m.insert(expr.span.id, true);
                assert!(found.is_none());
            }

            let (_mode, proph) = check_place(
                ctxt,
                record,
                typing,
                outer_mode,
                place,
                PlaceAccess::Read,
                Expect(Mode::Spec),
                outer_proph,
            )?;
            Ok((Mode::Spec, proph))
        }
        ExprX::BorrowMut(place)
        | ExprX::TwoPhaseBorrowMut(place)
        | ExprX::BorrowMutTracked(place)
        | ExprX::ImplicitReborrowOrSpecRead(place, _, _) => {
            let borrow_mut_tracked = matches!(&expr.x, ExprX::BorrowMutTracked(_));
            if borrow_mut_tracked && typing.block_ghostness != Ghost::Ghost {
                return Err(error(&expr.span, "`mut_ref_tracked` not allowed in exec context"));
            }
            let borrow_mut_tracked_typ = if borrow_mut_tracked {
                Some(unwrap_mut_ref_tracked_typ(&expr.span, &expr.typ)?)
            } else {
                None
            };

            if matches!(&expr.x, ExprX::ImplicitReborrowOrSpecRead(..)) {
                if let Some(m) = &mut record.infer_spec_for_implicit_reborrows {
                    let found = m.insert(expr.span.id, false);
                    assert!(found.is_none());
                } else {
                    panic!("non-spec code expected infer_spec_for_implicit_reborrows");
                }
            }

            if typing.in_assert_by_body {
                return Err(error(
                    &expr.span,
                    "mutable borrow is not allowed in `assert ... by` statement",
                ));
            }
            if typing.in_proof_in_spec || outer_mode == Mode::Spec {
                return Err(error(&expr.span, "mutable borrow is not allowed in spec context"));
            }
            if typing.in_pure {
                return Err(error(&expr.span, "assignment is not allowed inside pure context"));
            }

            outer_proph.outer_check(&expr.span, OuterProphReason::MutBorrow)?;

            let (mode, proph) = check_place(
                ctxt,
                record,
                typing,
                outer_mode,
                place,
                PlaceAccess::MutBorrow(borrow_mut_tracked_typ),
                Expect::none(),
                outer_proph,
            )?;

            match mode {
                Mode::Exec => {}
                Mode::Proof => {}
                Mode::Spec => {
                    return Err(error(&place.span, "cannot mutably borrow a ghost-mode place"));
                }
            }
            proph.check(&expr.span, NoProphReason::MutBorrow)?;

            let mut ref_mode = mode_join(mode, typing.block_ghostness.join_mode(outer_mode));
            if borrow_mut_tracked {
                ref_mode = mode_join(ref_mode, Mode::Proof);
            }
            Ok((ref_mode, Proph::No))
        }
        ExprX::UnaryOpr(UnaryOpr::HasResolved(_t), e) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(&expr.span, "cannot use `has_resolved` in exec mode"));
            }
            let mut typing = typing.push_in_pure(true);
            check_expr_has_mode(ctxt, record, &mut typing, Mode::Spec, e, Mode::Spec, outer_proph)?;
            let proph = Proph::Yes(ProphReason {
                span: expr.span.clone(),
                kind: ProphReasonKind::HasResolved,
            });
            Ok((Mode::Spec, proph))
        }
        ExprX::ReadPlace(place, read_kind) => {
            let expect =
                if matches!(read_kind.preliminary_kind, ReadKind::SpecAfterBorrow | ReadKind::Spec)
                {
                    Expect(Mode::Spec)
                } else {
                    expect
                };

            let (mode, proph) = check_place(
                ctxt,
                record,
                typing,
                outer_mode,
                place,
                PlaceAccess::Read,
                expect,
                outer_proph,
            )?;

            let final_read_kind = match mode {
                Mode::Spec => ReadKind::Spec,
                _ => read_kind.preliminary_kind,
            };
            record.read_kind_finals.insert(read_kind.id, final_read_kind);

            if mode == Mode::Exec
                && typing.block_ghostness == Ghost::Ghost
                && matches!(final_read_kind, ReadKind::Move(MoveExecToProofOkay::No))
            {
                return Err(move_exec_to_proof_error(
                    &expr.span,
                    &format!("(`{:}`)", place_to_friendly_string(place)),
                ));
            }

            let p = if matches!(read_kind.preliminary_kind, ReadKind::SpecAfterBorrow) {
                Proph::Yes(ProphReason {
                    span: expr.span.clone(),
                    kind: ProphReasonKind::AfterBorrow,
                })
            } else {
                proph
            };

            let mode =
                if matches!(read_kind.preliminary_kind, ReadKind::SpecAfterBorrow | ReadKind::Spec)
                {
                    Mode::Spec
                } else {
                    mode
                };

            Ok((mode, p))
        }
        ExprX::EvalAndResolve(..) => {
            panic!("EvalAndResolve shouldn't be created yet");
        }
        ExprX::MatchGuardFreeze(..) => {
            panic!("MatchGuardFreeze shouldn't be created yet");
        }
        ExprX::Old(e) => {
            let mut typing = typing.push_in_pure(true);
            let proph = check_expr_has_mode(
                ctxt,
                record,
                &mut typing,
                Mode::Spec,
                e,
                Mode::Spec,
                outer_proph,
            )?;
            Ok((Mode::Spec, proph))
        }
        ExprX::ForcePureAndNonProphetic(reason, e) => {
            if typing.block_ghostness == Ghost::Exec {
                return Err(error(
                    &expr.span,
                    "cannot use `force_pure_and_nonprophetic` in exec mode",
                ));
            }
            let mut typing = typing.push_in_pure(true);
            let (_mode, proph) = check_expr(
                ctxt,
                record,
                &mut typing,
                outer_mode,
                Expect(Mode::Spec),
                e,
                outer_proph,
            )?;
            if let Proph::Yes(proph_reason) = &proph {
                let err = error_with_label(
                    &e.span,
                    format!("prophetic expression not allowed in {:}", reason),
                    "this expression is expected to be non-prophetic",
                );
                return Err(proph_reason.annotate_err(err));
            }
            Ok((Mode::Spec, proph))
        }
        ExprX::Await(e) => {
            match (ctxt.fun_mode, outer_mode) {
                (Mode::Proof, _) | (Mode::Spec, _) => {
                    return Err(error(&expr.span, "cannot await from non-exec code"));
                }
                (_, Mode::Proof) | (_, Mode::Spec) => {
                    return Err(error(&expr.span, "cannot await in non-exec code"));
                }
                (_, _) => {}
            }
            let mut typing = typing.push_var_multi_scope();
            Ok(check_expr(ctxt, record, &mut typing, outer_mode, expect, e, outer_proph)?)
        }
        ExprX::ShrRefStructWrap(e1, e2, ..) => {
            if matches!(typing.block_ghostness, Ghost::Exec) {
                return Err(error(
                    &expr.span,
                    format!("cannot use `shr_ref_struct_wrap` in executable context"),
                ));
            }
            if outer_mode == Mode::Spec {
                return Err(error(
                    &expr.span,
                    "cannot use `shr_ref_struct_wrap` which has mode proof here",
                ));
            }
            if typing.in_assert_by_body {
                return Err(error(
                    &expr.span,
                    "`shr_ref_struct_wrap` is not allowed in `assert ... by` statement",
                ));
            }
            if typing.in_proof_in_spec {
                return Err(error(&expr.span, "`shr_ref_struct_wrap` is not allowed inside spec"));
            }
            if typing.in_pure {
                return Err(error(
                    &expr.span,
                    "`shr_ref_struct_wrap` is not allowed inside pure context",
                ));
            }
            let proph1 = check_expr_has_mode(
                ctxt,
                record,
                typing,
                outer_mode,
                e1,
                Mode::Proof,
                outer_proph,
            )?;
            proph1.check(&expr.span, NoProphReason::ShrRefStructWrap)?;
            let proph2 =
                check_expr_has_mode(ctxt, record, typing, outer_mode, e2, Mode::Spec, outer_proph)?;
            proph2.check(&expr.span, NoProphReason::ShrRefStructWrap)?;
            Ok((Mode::Proof, Proph::No))
        }
    }
}

fn unwrap_mut_ref_tracked_typ(span: &Span, typ: &Typ) -> Result<Typ, VirErr> {
    match &*crate::ast_util::undecorate_typ(typ) {
        TypX::MutRef(t) => match &**t {
            TypX::Decorate(TypDecoration::Tracked, _, t) => Ok(t.clone()),
            _ => Err(crate::messages::internal_error(
                span,
                "`mut_ref_tracked` should be `&mut Tracked<T>`",
            )),
        },
        _ => Err(crate::messages::internal_error(
            span,
            "`mut_ref_tracked` should be `&mut Tracked<T>`",
        )),
    }
}

/// An invariant opened by a statement in the current block, which has not been closed yet
struct OpenInvFrame {
    /// Unique (within the block) id for the frame
    id: usize,
    /// Span of the expression that opened the invariant
    span: Span,
    /// If we installed a new AtomicInstCollector for an atomic invariant,
    /// this holds the previous one (to be restored when the invariant is closed)
    saved_atomic_insts: Option<Option<AtomicInstCollector>>,
}

/// What a variable holds, for a variable that holds the result of an OpenInvariantBegin,
/// or the guard from such a result
#[derive(Clone, Copy, PartialEq, Eq)]
enum InvHolding {
    /// The (guard, value) pair returned by the OpenInvariantBegin for the given frame
    Pair(usize),
    /// The guard for the given frame
    Guard(usize),
}

/// Where a value (the result of OpenInvariantBegin, or a value moved from a holder variable)
/// is bound to
enum InvBind<'a> {
    Pattern(&'a Pattern),
    Var(&'a VarIdent),
}

/// An operation involving the opening and closing of invariants
enum InvOp<'a> {
    /// `let pat = OpenInvariantBegin(..);` or `x = OpenInvariantBegin(..);`
    Begin { begin: &'a Expr, atomicity: InvAtomicity, bind: InvBind<'a> },
    /// `let pat = x;` or `y = x;` where `x` holds an open invariant's pair or guard
    Move { from: InvHolding, bind: InvBind<'a> },
    /// `OpenInvariantEnd(guard, value)`
    End { end: &'a Expr, guard: Option<&'a VarIdent> },
}

/// The variable read by `e`, if `e` is a read of a local variable
fn expr_as_var(e: &Expr) -> Option<&VarIdent> {
    match &e.x {
        ExprX::Var(x) => Some(x),
        ExprX::ReadPlace(p, _) => match &p.x {
            PlaceX::Local(x) => Some(x),
            _ => None,
        },
        _ => None,
    }
}

/// Classify a statement of a block (or a statement of a proof block that is a statement
/// of the block) as an InvOp, if possible.
fn stmt_as_inv_op<'a>(
    holders: &HashMap<VarIdent, InvHolding>,
    stmt: &'a Stmt,
) -> Option<InvOp<'a>> {
    match &stmt.x {
        StmtX::Expr(e) => expr_as_inv_op(holders, e),
        StmtX::Decl { pattern, init: Some(init), .. } => match &init.x {
            PlaceX::Temporary(e) => match &e.x {
                ExprX::OpenInvariantBegin(_, _, atomicity) => Some(InvOp::Begin {
                    begin: e,
                    atomicity: *atomicity,
                    bind: InvBind::Pattern(pattern),
                }),
                _ => {
                    let from = holders.get(expr_as_var(e)?)?;
                    Some(InvOp::Move { from: *from, bind: InvBind::Pattern(pattern) })
                }
            },
            PlaceX::Local(x) => {
                let from = holders.get(x)?;
                Some(InvOp::Move { from: *from, bind: InvBind::Pattern(pattern) })
            }
            _ => None,
        },
        StmtX::Decl { init: None, .. } => None,
    }
}

/// Like `stmt_as_inv_op`, for an expression statement (or a tail expression)
fn expr_as_inv_op<'a>(holders: &HashMap<VarIdent, InvHolding>, e: &'a Expr) -> Option<InvOp<'a>> {
    match &e.x {
        ExprX::OpenInvariantEnd(guard, _) => Some(InvOp::End { end: e, guard: expr_as_var(guard) }),
        ExprX::Assign { place, rhs, op: None, .. } => {
            let PlaceX::Local(y) = &place.x else {
                return None;
            };
            match &rhs.x {
                ExprX::OpenInvariantBegin(_, _, atomicity) => {
                    Some(InvOp::Begin { begin: rhs, atomicity: *atomicity, bind: InvBind::Var(y) })
                }
                _ => {
                    let from = holders.get(expr_as_var(rhs)?)?;
                    Some(InvOp::Move { from: *from, bind: InvBind::Var(y) })
                }
            }
        }
        _ => None,
    }
}

/// The items of a statement (or tail expression) `e` of a block that may contain InvOps:
/// `e` itself, or, if `e` is a proof block, the statements and tail of the proof block.
enum InvItem<'a> {
    Stmt(&'a Stmt),
    Expr(&'a Expr),
}

fn inv_items_of_expr<'a>(e: &'a Expr, items: &mut Vec<InvItem<'a>>) {
    if let ExprX::Ghost { alloc_wrapper: false, tracked: false, expr: body } = &e.x
        && let ExprX::Block(ss, tail) = &body.x
    {
        for s in ss.iter() {
            items.push(InvItem::Stmt(s));
        }
        if let Some(t) = tail {
            items.push(InvItem::Expr(t));
        }
    } else {
        items.push(InvItem::Expr(e));
    }
}

/// Bind a value that holds `holding` to a pattern or variable
fn bind_inv_holding(
    holders: &mut HashMap<VarIdent, InvHolding>,
    bind: &InvBind,
    holding: InvHolding,
) -> Result<(), VirErr> {
    match bind {
        InvBind::Var(x) => {
            holders.insert((*x).clone(), holding);
        }
        InvBind::Pattern(pattern) => match (&pattern.x, holding) {
            (PatternX::Var(PatternBinding { name, by_ref: ByRef::No, .. }), _) => {
                holders.insert(name.clone(), holding);
            }
            (PatternX::Constructor(Dt::Tuple(2), _, binders), InvHolding::Pair(id)) => {
                if let Some(b) =
                    binders.iter().find(|b| b.name == crate::def::positional_field_ident(0))
                {
                    match &b.a.x {
                        PatternX::Var(PatternBinding {
                            name,
                            by_ref: ByRef::No,
                            user_mut: None | Some(false),
                            ..
                        }) => {
                            holders.insert(name.clone(), InvHolding::Guard(id));
                        }
                        _ => {
                            return Err(error(
                                &b.a.span,
                                "the guard obtained by opening an invariant \
                                must be bound to a non-`mut` variable",
                            ));
                        }
                    }
                }
            }
            _ => {}
        },
    }
    Ok(())
}

/// Check a block, including the pairing of the statements that open and close invariants.
///
/// An invariant is opened by `let tracked (guard, x) = open_*_invariant_begin(..);`
/// and closed by `open_invariant_end(guard, y);`.
/// More generally:
///  - the result of `open_*_invariant_begin(..)` may be bound by a `let` statement
///    (`let pat = ...;`) or assigned to a local variable (`x = ...;`),
///  - the result, or its guard, may then be moved to other variables
///    by `let pat = x;` or `y = x;`,
///  - `open_invariant_end` must be called on a variable holding the guard.
/// Each of these must be a statement (or the tail) of the block,
/// or a statement (or the tail) of a `proof { ... }` block that is a statement
/// (or the tail) of the block.
/// We require:
///  - the begin/end pairs are properly nested
///    (each end closes the most recently opened invariant that is still open);
///  - every invariant opened in a block is closed in that block;
///  - for an atomic invariant, the code between the begin and end satisfies the
///    atomicity constraint.
///  (well_formed.rs checks that the code between the begin and end does not exit early.)
/// (ast_to_sst relies on these properties.)
fn check_block(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    outer_mode: Mode,
    expect: Expect,
    ss: &Arc<Vec<Stmt>>,
    e1: &Option<Expr>,
    outer_proph: &Proph,
) -> Result<(Mode, Proph), VirErr> {
    let mut typing = typing.push_var_multi_scope();
    let mut opens: Vec<OpenInvFrame> = Vec::new();
    let mut holders: HashMap<VarIdent, InvHolding> = HashMap::new();
    let mut next_id: usize = 0;

    // Find the InvOps for a statement or tail expression of the block,
    // skipping any that belong to an enclosing block (because we are a proof block
    // that is a statement of the enclosing block).
    // To recognize moves, we simulate the changes to `holders`.
    fn find_ops<'a>(
        typing: &Typing,
        holders: &HashMap<VarIdent, InvHolding>,
        next_id: usize,
        items: &Vec<InvItem<'a>>,
    ) -> Result<Vec<InvOp<'a>>, VirErr> {
        let mut holders = holders.clone();
        let mut next_id = next_id;
        let mut ops = vec![];
        for item in items.iter() {
            let op = match item {
                InvItem::Stmt(s) => stmt_as_inv_op(&holders, s),
                InvItem::Expr(e) => expr_as_inv_op(&holders, e),
            };
            let Some(op) = op else { continue };
            match &op {
                InvOp::Begin { begin, bind, .. } => {
                    if typing.is_allowed_open_inv_op(begin) {
                        continue;
                    }
                    bind_inv_holding(&mut holders, bind, InvHolding::Pair(next_id))?;
                    next_id += 1;
                }
                InvOp::Move { from, bind } => {
                    bind_inv_holding(&mut holders, bind, *from)?;
                }
                InvOp::End { end, .. } => {
                    if typing.is_allowed_open_inv_op(end) {
                        continue;
                    }
                }
            }
            ops.push(op);
        }
        Ok(ops)
    }

    let mut check_item = |typing: &mut Typing,
                          opens: &mut Vec<OpenInvFrame>,
                          holders: &mut HashMap<VarIdent, InvHolding>,
                          next_id: &mut usize,
                          stmt_or_expr: InvItem|
     -> Result<(Mode, Proph), VirErr> {
        let mut items = vec![];
        match &stmt_or_expr {
            InvItem::Stmt(s) => match &s.x {
                StmtX::Expr(e) => inv_items_of_expr(e, &mut items),
                StmtX::Decl { .. } => items.push(InvItem::Stmt(s)),
            },
            InvItem::Expr(e) => inv_items_of_expr(e, &mut items),
        }
        let ops = find_ops(typing, holders, *next_id, &items)?;

        let allowed: Vec<Expr> = ops
            .iter()
            .filter_map(|op| match op {
                InvOp::Begin { begin, .. } => Some((*begin).clone()),
                InvOp::End { end, .. } => Some((*end).clone()),
                InvOp::Move { .. } => None,
            })
            .collect();
        let direct_begin_decl = matches!(&stmt_or_expr, InvItem::Stmt(s) if matches!(&s.x, StmtX::Decl { .. }))
            && matches!(ops.first(), Some(InvOp::Begin { .. }));
        let mode = {
            let mut typing = typing.push_allowed_open_inv_ops(allowed);
            if direct_begin_decl {
                let InvItem::Stmt(stmt) = &stmt_or_expr else { unreachable!() };
                let StmtX::Decl { mode, .. } = &stmt.x else { unreachable!() };
                if outer_mode == Mode::Spec {
                    let Some(InvOp::Begin { begin, .. }) = ops.first() else { unreachable!() };
                    return Err(error(&begin.span, "cannot open invariant in spec mode"));
                }
                if !matches!(mode, Some((Mode::Proof, _))) {
                    return Err(error(
                        &stmt.span,
                        "the guard and value obtained by opening an invariant must be `tracked`",
                    ));
                }
                // A begin statement directly in the block is ghost code (like a proof block),
                // even though it doesn't appear inside a proof block
                let mut typing = typing.push_block_ghostness(Ghost::Ghost);
                let ghost_mode = if outer_mode == Mode::Exec { Mode::Proof } else { outer_mode };
                check_stmt(ctxt, record, &mut typing, ghost_mode, stmt, outer_proph)?;
                (outer_mode, Proph::No)
            } else {
                match &stmt_or_expr {
                    InvItem::Stmt(stmt) => {
                        check_stmt(ctxt, record, &mut typing, outer_mode, stmt, outer_proph)?;
                        (outer_mode, Proph::No)
                    }
                    InvItem::Expr(e) => {
                        check_expr(ctxt, record, &mut typing, outer_mode, expect, e, outer_proph)?
                    }
                }
            }
        };

        for op in ops.into_iter() {
            match op {
                InvOp::Begin { begin, atomicity, bind } => {
                    let id = *next_id;
                    *next_id += 1;
                    bind_inv_holding(holders, &bind, InvHolding::Pair(id))?;
                    let saved_atomic_insts = if atomicity == InvAtomicity::Atomic
                        && typing.atomic_insts.is_none()
                        && outer_mode == Mode::Exec
                    {
                        // If we're a nested atomic block, we don't need to create a new
                        // AtomicInstCollector. We just rely on the outer one.
                        // Also, if we're already in Proof mode, then we don't need to do the
                        // atomicity check at all.
                        // And of course, we don't do atomicity checks for the 'NonAtomic'
                        // invariant type.
                        let mut a = Some(AtomicInstCollector::new());
                        swap(&mut a, typing.update_atomic_insts());
                        Some(a)
                    } else {
                        None
                    };
                    opens.push(OpenInvFrame { id, span: begin.span.clone(), saved_atomic_insts });
                }
                InvOp::Move { from, bind } => {
                    bind_inv_holding(holders, &bind, from)?;
                }
                InvOp::End { end, guard } => {
                    let Some(frame) = opens.pop() else {
                        return Err(error(
                            &end.span,
                            "`open_invariant_end` has no matching statement opening the invariant \
                            in the same block",
                        ));
                    };
                    let holding = guard.and_then(|g| holders.get(g));
                    if holding != Some(&InvHolding::Guard(frame.id)) {
                        let msg = if holding.is_some() {
                            "`open_invariant_end` does not close the most recently opened \
                            invariant; invariants must be closed in the reverse order that \
                            they were opened"
                        } else {
                            "the first argument to `open_invariant_end` must be a variable \
                            holding the guard obtained when opening the invariant"
                        };
                        return Err(error(&end.span, msg)
                            .secondary_label(&frame.span, "most recently opened invariant"));
                    }
                    if let Some(mut saved) = frame.saved_atomic_insts {
                        swap(&mut saved, typing.update_atomic_insts());
                        saved
                            .expect("saved_atomic_insts")
                            .validate(&frame.span, ValidateCtx::OpenAtomicInvariant)?;
                    }
                }
            }
        }
        Ok(mode)
    };

    for stmt in ss.iter() {
        typing.add_var_multi_scope();
        check_item(&mut typing, &mut opens, &mut holders, &mut next_id, InvItem::Stmt(stmt))?;
    }
    let mode = match e1 {
        None => (outer_mode, Proph::No),
        Some(expr) => {
            check_item(&mut typing, &mut opens, &mut holders, &mut next_id, InvItem::Expr(expr))?
        }
    };
    if let Some(frame) = opens.last() {
        return Err(error(
            &frame.span,
            "invariant opened here is not closed in the same block \
            (use `open_invariant_end` to close it)",
        ));
    }
    Ok(mode)
}

fn check_stmt(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    outer_mode: Mode,
    stmt: &Stmt,
    outer_proph: &Proph,
) -> Result<(), VirErr> {
    if matches!(typing.block_ghostness, Ghost::Ghost)
        && !typing.in_pure
        && let StmtX::Decl { pattern, mode: _, init: Some(_), els: None, assert_irrefutable: _ } =
            &stmt.x
        && !crate::patterns::definitely_irrefutable(pattern, &ctxt.lookup.dts)
    {
        record.assert_irrefutable.insert(stmt.span.id);
    }

    match &stmt.x {
        StmtX::Expr(e) => {
            let expect = match typing.block_ghostness {
                Ghost::Exec => Expect(Mode::Exec),
                Ghost::Ghost => Expect(Mode::Spec),
            };
            let _ = check_expr(ctxt, record, typing, outer_mode, expect, e, outer_proph)?;
            Ok(())
        }
        StmtX::Decl { pattern, mode: None, init, els: _, assert_irrefutable: _ } => {
            // Special case mode inference just for our encoding of "let tracked pat = ..."
            // in Rust as "let xl; ... { let pat ... xl = xr; }".
            match (&pattern.x, init) {
                (
                    PatternX::Var(PatternBinding {
                        name: x,
                        user_mut: _,
                        by_ref: _,
                        typ: _,
                        copy: _,
                        move_exec_to_proof_okay: _,
                    }),
                    None,
                ) => {
                    typing.insert_var_mode(x, VarMode::Infer(pattern.span.clone()));
                }
                _ => panic!("internal error: unexpected mode = None"),
            }
            Ok(())
        }
        StmtX::Decl {
            pattern,
            mode: Some((mode, proph_marker)),
            init,
            els,
            assert_irrefutable: _,
        } => {
            match proph_marker {
                DeclProph::Default => {}
                DeclProph::Prophetic | DeclProph::DelayedInfer => {
                    if *mode != Mode::Spec {
                        return Err(error(&stmt.span, "only a ghost variable can be prophetic"));
                    }
                }
            };
            let mode = if typing.block_ghostness != Ghost::Exec && *mode == Mode::Exec {
                Mode::Spec
            } else {
                *mode
            };
            if typing.block_ghostness == Ghost::Exec && mode != Mode::Exec && init.is_some() {
                return Err(error(&stmt.span, "exec code cannot initialize non-exec variables"));
            }
            if !mode_le(outer_mode, mode) {
                return Err(error(&stmt.span, format!("pattern cannot have mode {}", mode)));
            }
            let (scrutinee_mode, proph) = match init.as_ref() {
                None => (Mode::Spec, Proph::No),
                Some(place) => check_place_has_mode(
                    ctxt,
                    record,
                    typing,
                    outer_mode,
                    place,
                    mode,
                    PlaceAccess::Read,
                    outer_proph,
                )?,
            };
            if mode != Mode::Spec {
                if let Some(init) = init {
                    // Probably unreachable because we already checked mode
                    proph.check(&init.span, NoProphReason::NonSpecDecl)?;
                }
            }
            let proph_var = match proph_marker {
                DeclProph::DelayedInfer if init.is_none() => None,
                DeclProph::Default | DeclProph::DelayedInfer => {
                    match proph.clone().join(outer_proph.clone()) {
                        Proph::Yes(reason) => {
                            Some(ProphVar::Yes(ProphVarReason::Inferred(Rc::new(reason))))
                        }
                        Proph::No => Some(ProphVar::No),
                    }
                }
                DeclProph::Prophetic => {
                    Some(ProphVar::Yes(ProphVarReason::Explicit(stmt.span.clone())))
                }
            };
            add_pattern(
                ctxt,
                record,
                typing,
                outer_mode,
                mode,
                proph_var,
                pattern,
                scrutinee_mode == Mode::Exec,
            )?;
            match els.as_ref() {
                None => {}
                Some(expr) => {
                    if mode != Mode::Exec {
                        return Err(error(&stmt.span, "let-else only works in exec mode"));
                    }
                    proph.check(&stmt.span, NoProphReason::LetElse)?;
                    outer_proph.outer_check(&stmt.span, OuterProphReason::LetElse)?;
                    check_expr_has_mode(ctxt, record, typing, outer_mode, expr, mode, outer_proph)?;
                }
            }
            Ok(())
        }
    }
}

fn check_function_inner(
    ctxt: &Ctxt,
    record: &mut Record,
    typing: &mut Typing,
    function: &mut Function,
    demote_trait_lookup: &DemoteTraitLookup,
) -> Result<bool, VirErr> {
    let Record {
        // Global fields
        erasure_modes: _,
        // Per-function fields
        type_inv_info,
        read_kind_finals,
        var_modes,
        temporary_modes,
        infer_spec_for_implicit_reborrows,
        mut_bor_place_modes,
        assert_irrefutable,
        has_pin_new_unchecked,
    } = record;
    // Reset the fields that are per-function
    *type_inv_info = TypeInvInfo { ctor_needs_check: HashMap::new() };
    *read_kind_finals = HashMap::new();
    *var_modes = HashMap::new();
    *temporary_modes = HashMap::new();
    *infer_spec_for_implicit_reborrows = None;
    *mut_bor_place_modes = HashMap::new();
    *assert_irrefutable = HashSet::new();
    *has_pin_new_unchecked = false;

    let mut fun_typing = typing.push_var_scope();

    if function.x.attrs.prophecy_dependent {
        if function.x.mode != Mode::Spec {
            return Err(error(
                &function.span,
                "prophetic attribute can only be applied to `spec` functions",
            ));
        }
    }

    if let Some(method) = method_if_not_demoted(demote_trait_lookup, function) {
        let trait_path = match &function.x.kind {
            FunctionKind::TraitMethodImpl { trait_path, .. }
            | FunctionKind::ForeignTraitMethodImpl { trait_path, .. } => trait_path,
            _ => unreachable!(),
        };
        let our_trait = ctxt.lookup.merged_traits.trait_map.contains_key(trait_path);
        let (expected_params, expected_ret_mode, expected_proph): (Vec<Mode>, Mode, bool) =
            if our_trait {
                let trait_method = &ctxt.funs[&method];
                let expect_mode = trait_method.x.mode;
                let expect_proph = trait_method.x.attrs.prophecy_dependent;
                if function.x.mode != expect_mode {
                    return Err(error(
                        &function.span,
                        format!("function must have mode {}", expect_mode),
                    ));
                }
                (
                    trait_method.x.params.iter().map(|f| f.x.mode).collect(),
                    trait_method.x.outer_ret.x.mode,
                    expect_proph,
                )
            } else {
                (function.x.params.iter().map(|_| Mode::Exec).collect(), Mode::Exec, false)
            };
        assert!(expected_params.len() == function.x.params.len());
        for (param, expect) in function.x.params.iter().zip(expected_params.iter()) {
            let expect_mode = *expect;
            if param.x.mode != expect_mode {
                return Err(error(
                    &param.span,
                    format!("parameter must have mode {}", expect_mode),
                ));
            }
        }
        if function.x.outer_ret.x.mode != expected_ret_mode {
            return Err(error(
                &function.span,
                format!("function return value must have mode {}", expected_ret_mode),
            ));
        }
        if function.x.attrs.prophecy_dependent && !expected_proph {
            return Err(error(
                &function.span,
                format!(
                    "trait method implementation cannot be marked prophetic if the trait method is not"
                ),
            ));
        }
    }

    for param in function.x.params.iter() {
        if !mode_le(function.x.mode, param.x.mode) {
            return Err(error(
                &function.span,
                format!("parameter {} cannot have mode {}", param.x.name, param.x.mode),
            ));
        }
        let inner_param_mode =
            if let Some((mode, _)) = param.x.unwrapped_info { mode } else { param.x.mode };
        fun_typing.insert(&param.x.name, inner_param_mode, Some(ProphVar::No));
    }

    for expr in function.x.require.iter() {
        let mut req_typing = fun_typing.push_block_ghostness(Ghost::Ghost);
        let mut req_typing = req_typing.push_in_pure(true);
        check_expr_has_mode(
            ctxt,
            record,
            &mut req_typing,
            Mode::Spec,
            expr,
            Mode::Spec,
            &Proph::No,
        )?;
    }

    let mut ens_typing = fun_typing.push_var_scope();
    ens_typing.insert(&function.x.inner_ret.x.name, Mode::Spec, Some(ProphVar::No));

    for expr in function.x.ensure.0.iter().chain(function.x.ensure.1.iter()) {
        let mut ens_typing = ens_typing.push_block_ghostness(Ghost::Ghost);
        let mut ens_typing = ens_typing.push_in_pure(true);
        check_expr_has_mode(
            ctxt,
            record,
            &mut ens_typing,
            Mode::Spec,
            expr,
            Mode::Spec,
            &Proph::No,
        )?;
    }
    drop(ens_typing);

    if let Some(expr) = &function.x.returns {
        let mut ret_typing = fun_typing.push_block_ghostness(Ghost::Ghost);
        let mut ret_typing = ret_typing.push_in_pure(true);
        check_expr_has_mode(
            ctxt,
            record,
            &mut ret_typing,
            Mode::Spec,
            expr,
            Mode::Spec,
            &Proph::No,
        )?;
    }

    for expr in function.x.decrease.iter() {
        let mut dec_typing = fun_typing.push_block_ghostness(Ghost::Ghost);
        let mut dec_typing = dec_typing.push_in_pure(true);
        let proph = check_expr_has_mode(
            ctxt,
            record,
            &mut dec_typing,
            Mode::Spec,
            expr,
            Mode::Spec,
            &Proph::No,
        )?;
        proph.check(&expr.span, NoProphReason::DecreasesClause)?;
    }
    if let Some(mask_spec) = &function.x.mask_spec {
        for expr in mask_spec.exprs().iter() {
            let mut mask_typing = fun_typing.push_block_ghostness(Ghost::Ghost);
            let mut mask_typing = mask_typing.push_in_pure(true);
            check_expr_has_mode(
                ctxt,
                record,
                &mut mask_typing,
                Mode::Spec,
                expr,
                Mode::Spec,
                &Proph::No,
            )?;
        }
    }
    match &function.x.unwind_spec {
        None | Some(UnwindSpec::MayUnwind | UnwindSpec::NoUnwind) => {}
        Some(UnwindSpec::NoUnwindWhen(expr)) => {
            let mut unw_typing = fun_typing.push_block_ghostness(Ghost::Ghost);
            let mut unw_typing = unw_typing.push_in_pure(true);
            check_expr_has_mode(
                ctxt,
                record,
                &mut unw_typing,
                Mode::Spec,
                expr,
                Mode::Spec,
                &Proph::No,
            )?;
        }
    }

    let ret_mode = if !is_unit(&function.x.outer_ret.x.typ) {
        let ret_mode = function.x.outer_ret.x.mode;
        if !matches!(function.x.item_kind, ItemKind::Const) && !mode_le(function.x.mode, ret_mode) {
            return Err(error(
                &function.span,
                format!("return type cannot have mode {}", ret_mode),
            ));
        }
        if function.x.body.is_none()
            && !matches!(&function.x.kind, FunctionKind::TraitMethodDecl { .. })
        {
            // can't erase return values in external_body functions, so:
            // (note: proof functions that are external_body are usually implemented
            // as `unimplemented!()` and don't actually return anything, so it should
            // be fine.)
            if function.x.mode == Mode::Exec && function.x.mode != ret_mode {
                return Err(error(
                    &function.span,
                    format!(
                        "because function has no body, return type cannot have mode {}",
                        ret_mode
                    ),
                ));
            }
        }
        Some(ret_mode)
    } else {
        None
    };

    let dual_mode_fn = function.x.mode == Mode::Spec && function.x.outer_ret.x.mode == Mode::Exec;
    let pure_spec_fn = function.x.mode == Mode::Spec && function.x.outer_ret.x.mode == Mode::Spec;

    if let Some(body) = &function.x.body {
        let mut body_typing = fun_typing.push_ret_mode(ret_mode);
        let body_ghostness =
            if dual_mode_fn { Ghost::Exec } else { Ghost::of_mode(function.x.mode) };
        let mut body_typing = body_typing.push_block_ghostness(body_ghostness);
        let mut body_typing = body_typing.push_in_pure(pure_spec_fn);
        let mut body_typing = if function.x.attrs.atomic {
            body_typing.push_atomic_insts(Some(AtomicInstCollector::new()))
        } else {
            body_typing
        };
        let mut body_typing = if function.x.mode == Mode::Proof {
            body_typing.push_unbounded_ghost_context(UnboundedGhostContext::ProofFn, &function.span)
        } else {
            body_typing
        };

        assert!(record.infer_spec_for_implicit_reborrows.is_none());
        record.infer_spec_for_implicit_reborrows = Some(HashMap::new());

        let proph = check_expr_has_mode(
            ctxt,
            record,
            &mut body_typing,
            function.x.mode,
            body,
            function.x.outer_ret.x.mode,
            &Proph::No,
        )?;

        if !function.x.attrs.prophecy_dependent {
            proph.check(
                &body.span,
                if function.x.mode == Mode::Spec {
                    NoProphReason::NonPropheticSpecFnBody
                } else {
                    NoProphReason::Return
                },
            )?;
        }

        if function.x.attrs.atomic {
            body_typing
                .atomic_insts
                .as_ref()
                .expect("atomic_insts")
                .validate(&function.span, ValidateCtx::AtomicFunction)?;
        }

        let borrow_spec = record.infer_spec_for_implicit_reborrows.as_ref().expect("borrow_spec");
        if borrow_spec.len() > 0 || !record.assert_irrefutable.is_empty() {
            let mut functionx = function.x.clone();
            functionx.body = Some(crate::ast_visitor::map_expr_stmt_visitor(
                body,
                &|expr: &Expr| {
                    match &expr.x {
                        ExprX::ImplicitReborrowOrSpecRead(place, two_phase, inner_span) => {
                            let is_spec = *borrow_spec.get(&expr.span.id).unwrap();
                            if is_spec {
                                Ok(expr.new_x(ExprX::ReadPlace(
                                    place.clone(),
                                    UnfinalizedReadKind {
                                        preliminary_kind: ReadKind::Spec,
                                        id: u64::MAX,
                                    },
                                )))
                            } else {
                                match &place.x {
                                    PlaceX::Temporary(e) if !*two_phase => {
                                        // &mut * Temporary(e) simplifies to e
                                        Ok(e.clone())
                                    }
                                    _ => {
                                        let dtyp = match &*place.typ {
                                            TypX::MutRef(t) => t,
                                            _ => panic!("expected MutRef type"),
                                        };
                                        let deref_e = match &place.x {
                                            PlaceX::Temporary(e)
                                                if matches!(&e.x, ExprX::BorrowMut(_)) =>
                                            {
                                                // * &mut P simplifies to P
                                                let ExprX::BorrowMut(inner) = &e.x else {
                                                    unreachable!();
                                                };
                                                inner.clone()
                                            }
                                            _ => SpannedTyped::new(
                                                &inner_span,
                                                dtyp,
                                                PlaceX::DerefMut(place.clone()),
                                            ),
                                        };
                                        let borrowx = if *two_phase {
                                            ExprX::TwoPhaseBorrowMut(deref_e)
                                        } else {
                                            ExprX::BorrowMut(deref_e)
                                        };
                                        Ok(expr.new_x(borrowx))
                                    }
                                }
                            }
                        }
                        ExprX::Match(scrutinee, arms, _)
                            if record.assert_irrefutable.contains(&expr.span.id) =>
                        {
                            Ok(SpannedTyped::new(
                                &expr.span,
                                &expr.typ,
                                ExprX::Match(scrutinee.clone(), arms.clone(), true),
                            ))
                        }
                        _ => Ok(expr.clone()),
                    }
                },
                &|stmt: &Stmt| {
                    match &stmt.x {
                        StmtX::Decl { pattern, mode, init, els, assert_irrefutable: _ } => {
                            if record.assert_irrefutable.contains(&stmt.span.id) {
                                return Ok(Spanned::new(
                                    stmt.span.clone(),
                                    StmtX::Decl {
                                        pattern: pattern.clone(),
                                        mode: *mode,
                                        init: init.clone(),
                                        els: els.clone(),
                                        assert_irrefutable: true,
                                    },
                                ));
                            }
                        }
                        _ => {}
                    }
                    Ok(stmt.clone())
                },
            )?);
            *function = function.new_x(functionx);
        }
        record.infer_spec_for_implicit_reborrows = None;
    }
    drop(fun_typing);
    typing.assert_zero_scopes();
    Ok(dual_mode_fn)
}

pub fn check_function(
    funs: Arc<HashMap<Fun, FunctionStub>>,
    lookup: Arc<WfLookup>,
    function: &Function,
    demote_trait_lookup: &DemoteTraitLookup,
) -> Result<(Function, ErasureModes, Option<ResolutionInfo>), Vec<VirErr>> {
    let erasure_modes =
        ErasureModes { local_modes: vec![], binder_modes: vec![], ctor_modes: vec![] };
    let special_paths = SpecialPaths::new();
    let ctxt = Ctxt { funs, lookup, fun_mode: function.x.mode, special_paths };
    let type_inv_info = TypeInvInfo { ctor_needs_check: HashMap::new() };
    let mut record = Record {
        erasure_modes,
        type_inv_info,
        read_kind_finals: HashMap::new(),
        var_modes: HashMap::new(),
        temporary_modes: HashMap::new(),
        infer_spec_for_implicit_reborrows: None,
        mut_bor_place_modes: HashMap::new(),
        assert_irrefutable: HashSet::new(),
        has_pin_new_unchecked: false,
    };
    let mut state = State {
        vars: ScopeMap::new(),
        in_assert_by_body: false,
        in_proof_in_spec: false,
        block_ghostness: Ghost::Exec,
        ret_mode: None,
        atomic_insts: None,
        in_pure: false,
        in_assert_query: None,
        loops: HashMap::new(),
        unbounded_ghost_context: None,
        allowed_open_inv_ops: Vec::new(),
    };
    let mut typing = Typing::new(&mut state);
    let mut function = function.clone();
    let dual_mode =
        check_function_inner(&ctxt, &mut record, &mut typing, &mut function, demote_trait_lookup)
            .map_err(|e| vec![e])?;

    let mut resolution_info = None;
    if function.x.mode != Mode::Spec || function.x.outer_ret.x.mode != Mode::Spec {
        // For dual mode we _could_ probably skip entirely, but
        // resolution_inference does some extra (soundness-related) checks
        // besides resolution inference that would not be good to skip
        if function.x.body.is_some() {
            resolution_info = Some(crate::resolution_inference::ResolutionInfo {
                read_kind_finals: record.read_kind_finals,
                var_modes: record.var_modes,
                temporary_modes: record.temporary_modes,
                typ_inv_info: record.type_inv_info,
                dual_mode,
                has_pin_new_unchecked: record.has_pin_new_unchecked,
            });
        }
    }

    Ok((function, record.erasure_modes, resolution_info))
}

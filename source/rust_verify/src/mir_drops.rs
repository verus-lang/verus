//! Check the implicit `drop` calls of verified exec functions against what Verus assumes about
//! them, on the monomorphized instances of the functions that the crate runs.
//!
//! Verus's encoding does not see implicit drops: a value that goes out of scope runs its `Drop`
//! impl (and the impls in its drop glue) at a point rustc decides. Verus assumes about each such
//! drop what it knows about the `Drop` impls that Verus checks: they are `no_unwind` and
//! `opens_invariants none`. Unchecked code can break those assumptions in three ways:
//!
//! - (a) a drop that unwinds, where Verus relies on no unwinding;
//! - (b) a drop that unwinds, in an invariant block (atomic or local), which then exits early
//!   with the invariant not restored;
//! - (c) any drop that is not one atomic step, in an atomic function or an atomic invariant
//!   block.
//!
//! For (a) and (b), we require drops of unverified types to not unwind:
//! [https://verus-lang.github.io/verus/guide/call-from-unverified-code.html#requirements-on-the-drop-trait]
//!
//! # Where Verus relies on no unwinding (the reliance points)
//!
//! Verus relies on a call not unwinding, or on a step being atomic, at these places. The check
//! looks at exactly these, in the MIR that rustc builds for the verified function (the MIR that
//! Verus builds for lifetime checking, before drop elaboration's results are optimized away):
//!
//! 1. The body of a `no_unwind` function, also `no_unwind when e` (conservatively as if the
//!    condition held), and of a function that implements a trait method that is `no_unwind`
//!    (the impl's spec is the trait method's, `unwind_spec_or_default`). VIR: the function's
//!    `unwind_spec` (SST `UnwindSst::NoUnwind`, assertion at each call in `sst_to_air.rs`).
//!    MIR: every block of the function's own body (not the bodies of its closures: Verus
//!    assumes that closures unwind, `StmX::Closure`).
//! 2. The body of an atomic function (`#[verifier::atomic]`), also through a trait method. Here
//!    every `Drop` impl that runs is a step of its own, not only one that may unwind (c).
//! 3. An invariant block, `open_atomic_invariant!` or `open_local_invariant!` (SST
//!    `StmX::OpenInvariant`, `ReasonForNoUnwind::OpenInvariant`). MIR: the blocks between the
//!    calls to `open_*_invariant_begin` and `open_invariant_end`, which this pass finds in the
//!    pre-optimization MIR of the function, and of its closures (an atomic block counts for (c)).
//! 4. A call that takes a mutable reference to a field of a datatype with a user-defined type
//!    invariant (`TypInv::Call` and `TypInv::UnwindError` in `ast_to_sst.rs`): Verus checks the
//!    invariant after the call and relies on the call not unwinding, in any function, not only
//!    in `no_unwind` ones. MIR: a call terminator with an argument that comes from a `&mut` or
//!    `&raw mut` of a place that projects a field out of such a datatype (followed through
//!    assignments and calls, without regard to the order of the statements).
//!
//! Where a reliance point calls a function that Verus verifies, that function's own reliance is
//! checked in its own instance: Verus requires the callee to be `no_unwind` (or atomic), and
//! the instance of such a function is one of the instances checked here. Where it calls a
//! function that Verus does not verify (std's, `external_body`, `assume_specification`, any
//! other crate's), the check follows the code of the callee instance, with its concrete type
//! arguments, through its MIR (and that of its callees) for drops of types whose `Drop` impl may
//! unwind. A closure is followed too: Verus does not check its body against the reliance of
//! the place that calls it.
//!
//! The body of an `atomically` block is erased, but the closure that holds it is made in the
//! lifetime MIR and moves the exec variables that the body names by value. The compiled program
//! never moves them: it drops them where their scope ends. The check therefore treats the
//! by-move captures of that closure as dropped where the closure is made.
//!
//! A callee that Verus does not verify keeps what its specification says about unwinding (it is
//! trusted, as before the check followed callees) if it cannot be given a value of a type with a
//! distrusted `Drop` impl, nor code to run: its type arguments and the types in its signature are
//! all inert (`Cx::inert`). It can then drop only values that its own code made, of types that the
//! author of its specification knew. This does not apply in an atomic context. A callee that is
//! generic over a type that the caller chooses, or is given a `dyn` value, a function or a closure,
//! or a type with an unverified `Drop`, is followed as before.
//!
//! # Instances
//!
//! The types in the MIR of a generic function are not known, so each function is checked as the
//! instances that rustc's mono item collector lists (a function with its type arguments, and the
//! instances that MIR inlining removed from the list, `mono_items.rs`). In an instance the
//! drops have concrete types, and `Instance::try_resolve` finds the function that a trait method
//! call runs. Every function of this crate that is not generic is a root too, with the
//! instances that it uses (as `-C link-dead-code` would list them): a verified function is
//! checked also where nothing in the crate reaches it.
//!
//! A verified generic function of this crate is checked too, as an instance with its own type
//! parameters as the arguments (`identity` in `check_drops`), even if nothing in the crate
//! instantiates it. It is read by the code that reads the instances that rustc's collector lists:
//! what its body, and the body of every function that it reaches (verified or not), makes the
//! program use is listed as the collector lists it (`used_in_env`: the callees, also the shims of
//! the compiler that call the same code in every instance (`walkable_shim`), the closures that the
//! code makes, the methods and the drop glue of the vtables of coercions to `dyn`, the drop glue of
//! the values that are dropped), and the places that rely on no unwinding are read with the same code as in any
//! instance (`follow`, `glue_problems`, `resolve`, the recorded findings and the facts that
//! importing crates get). The one difference is that whatever does not resolve without the
//! parameters is skipped (`Cx::env`): a callee or an impl that only a parameter selects, the
//! drop glue of the value of a parameter, a vtable whose impl only a parameter selects.
//!
//! Why a finding there is a finding of every instance: what resolves without a parameter is the
//! same in every instance (the answer depends on the arguments that do not mention the parameter,
//! and on the impls of the crates, not on the parameter), with the same code, the same drop glue
//! and the same callees. In everything that is asked about a type, the parameter is taken as the
//! most favourable type (no drop glue, no type of the user inside, no code to run, inert) and a
//! question about the other types of a mixed value has the same answer in every instance; a
//! parameter that stands for some other type can only add findings (a callee is trusted only if
//! the arguments are inert, and so on). The one exception is an array whose length is a const
//! parameter (`[P; N]`): its values are taken as there, though the instance with `N = 0` has
//! none, as the length is not known. A callee that is trusted in some instance because its
//! arguments are inert is not read for the parameter either. The place that is relied on is a
//! property of the function. A callee that does not mention a parameter, and a vtable that does
//! not, are roots of the check as the callees of a function that is not generic are, with what
//! they use. A verified callee that the reading reaches with arguments that mention a parameter,
//! together with a type of the user or a `dyn` type (alone or in the same argument), is checked
//! as an instance of its own, in the environment of the function (`all` in `check_drops`); one
//! that gets only parameters is the function's own check. The methods of the vtable of a `dyn`
//! value that the function makes from a type that mentions a parameter (`&Sd<T>` as `&dyn Tr`)
//! are read in its environment, where the impl is selected without the parameter
//! (`param_vtable`): such an impl method is in the vtable of every instance that makes the
//! coercion, and a call through a `dyn` value of the trait method may reach it, so it is a callee
//! of every such call, read with the parameter kept (`Scan::env_calls`; the environment is that
//! of the function that makes the coercion, which another function's reading does not have). A
//! call through a `dyn` value whose trait arguments mention a parameter is such a call too
//! (`virtual_call`). A finding of an identity instance is a finding of the function, not
//! conditional on a reliance point that reaches it (as for the body check), and is reported once
//! with that of a real instance of the same function that shows the same drop.
//!
//! A chain of calls that reaches a generic function again with arguments that each hold the
//! earlier ones, and more (`grows`: `rec::<T>` calling `rec::<(T, P)>`), has endless instances,
//! and rustc cannot build an instance of such a function. The chain is cut there. Where the code
//! that stays unread is relied on (a verified function with a place that relies on no unwinding,
//! or the code of a function that a place that relies on it calls) the check fails and says that
//! it cannot follow the recursion; elsewhere nothing is left that could be relied on. A chain
//! that repeats the same instances (`sw<A, B>` calling `sw<B, A>`, or a call of a base instance)
//! is read once for each instance. The compiler's recursion limit counts how often one function is
//! on the chain (`MAX_DEPTH`), not the length of the chain, and so does the check: a chain of
//! more than `MAX_DEPTH` different functions is read to its end.
//!
//! The values of the constants that the code uses are listed as the compiler's collector lists
//! them (`used_in_env`: the function pointers and vtables that the evaluated value holds). A
//! constant whose value depends on a parameter cannot be evaluated: the code that computes it is
//! read instead (`list_body`, `const_body`), with the parameter kept, since every vtable or
//! function pointer in the value comes from that code.
//!
//! The reading has limits and fails closed at each. `follow` reads at most `MAX_FOLLOWED`
//! functions and instances for each place that relies on no unwinding (the callee is rejected).
//! The walk of a generic function reads at most `MAX_WALKED`, and constants to a depth of
//! `MAX_CONST_DEPTH`. Where the walk stops, what it would have listed is missing: the vtables
//! (the crate's `dyn` facts are incomplete, for every trait at `MAX_WALKED` and at a constant that
//! is not read, whatever its type: the allocation that it points to may hold a vtable that the
//! type does not show; so a call through `dyn` at a place that relies on no unwinding fails
//! closed, here and in the importing crates: `Cx::unread`, `Cx::unread_all`,
//! `DynFacts::unknown`), and the verified functions reached with arguments that it would have
//! listed, which have places that rely of their own: the function is rejected where the unread
//! part may reach code of the user, or where an unread constant may hold a function pointer.
//!
//! What the reading leaves out for a reason other than a limit: where a callee is selected by the
//! parameter, the code that it runs. This includes an impl of the standard library that is
//! specialized on a property of the parameter (`Copy`, `TrustedLen`): `Instance::try_resolve`
//! does not select it without the parameter, so for a function that only crates that Verus does
//! not build instantiate, neither it nor the methods of a type of the user that it calls are read
//! (`Iterator::next` under `collect`, `PartialEq::eq` under `==`, `Clone::clone` under
//! `to_vec`). A crate that Verus builds and that instantiates the function checks them.
//!
//! # What fails closed
//!
//! An instance or a followed callee whose MIR is not available (`mono_items::instance_mir`
//! answers `None`) counts as may-unwind where it is relied on, except a non-generic function of
//! `core`, `alloc` or `std` whose signature cannot carry a value of the user (see
//! `std_signature_is_closed`). So does a call that cannot be resolved to a function, a call
//! through a function pointer or a `dyn Fn*` object, an intrinsic that is given a function, an
//! inlined callee that cannot be resolved (a verified one), and a chain of calls that is too
//! long to follow.
//!
//! # Drop glue
//!
//! For each dropped value, the pass walks its drop glue for the `Drop` impls it can run:
//!
//! - in an atomic context (c), running any `Drop` impl is a step of its own, so every impl in
//!   the drop glue is reported, whoever wrote it (`Drop` impls cannot be marked
//!   `#[verifier::atomic]`, as no trait method can);
//! - otherwise (a, b), an impl of this crate that Verus knows (verified, or `external_body`) is
//!   fine: Verus requires `Drop` impls to be `no_unwind`. An impl of this crate that Verus
//!   doesn't know (an unverified impl, or the impl of a type given an
//!   `external_type_specification`) may unwind, and so may such an impl of an imported crate that
//!   Verus built (its facts list them). Impls of other crates (std's, a dependency that Verus did
//!   not build) are trusted not to unwind, as before; they are listed with
//!   `VERUS_CHECK_DROPS_VERBOSE=1`. A verified impl of an imported crate that did not run every
//!   check (`is_verified`) is followed through its code, like any function of such a crate; a
//!   verified impl of an imported crate that did is checked in its instance, which the drop
//!   relies on;
//! - drop glue the pass cannot see is reported (that of a `dyn` type, an unnormalized
//!   projection, or a coroutine: it may run any `Drop` impl).
//!
//! The MIR this pass reads is the one Verus builds for lifetime checking. It has no drops of
//! tracked or ghost variables, of ghost temporaries, or of the shadow copies time-travel
//! prevention makes of exec variables, none of which the compiled program has. Its drops are the
//! compiled program's.
//!
//! # Other crates
//!
//! A function of another crate is checked here as the instances of it that this crate lists (the
//! generic ones; a non-generic function was checked in its own crate). It counts as verified only
//! if its crate was built with the lifetime checks, the drop check and the verification of function
//! bodies (`is_verified`); otherwise it is followed like an `external_body` function. Its compiled
//! MIR has no markers of the invariant blocks: the crate exports the source spans of their bodies,
//! and a place of the MIR counts as inside a block if its span (at the call, for code that MIR
//! inlining put there) lies in one (`block_context`); where a span cannot be found, it counts as
//! inside. A crate that is exported keeps the MIR of all its functions in its metadata, so that
//! an importing crate can follow the non-generic ones.
//!
//! A call through a `dyn` value may run a vtable method that another crate made, and the vtable
//! may be made in a non-generic function of that crate, which this crate's list does not see.
//! Each crate therefore exports, from its own check, the vtable methods of its list that would
//! break a reliance point (`DynFacts::problems`) and the trait methods that it calls through `dyn`
//! at a reliance point (`DynFacts::relied`), with those of the crates that it imported. A call
//! through `dyn` here fails if an imported crate has a problem for the trait method (whatever the
//! type arguments of the `dyn` type), and every implementation in this crate's list of a trait
//! method that an imported crate relies on is checked as if a reliance point called it. If the
//! check did not run on an imported crate (or on one that it imported), its vtables are not known
//! and a call through `dyn` at a reliance point fails.
//!
//! `--no-check-drops` turns the check off, except for a crate that is exported (and verified): that
//! crate runs it as well, and records its findings in the export (`DropCheckMode::Record`) instead
//! of reporting them. A crate that imports it and runs the check reports each recorded finding as
//! an error. The crate's own check covers every function of the crate that is not generic,
//! also those that nothing in the crate calls and that other crates reach by a function pointer, a
//! vtable, drop glue or a plain call (the roots above). A crate built with `--no-check-drops` that
//! is exported passes on the findings of the crates that it imported, and exports the `dyn` facts
//! above as a crate with the check does, so that the crates that import it check their vtables
//! against the trait methods that it calls through `dyn` where Verus relies on no unwinding. A
//! problem that the importing crate's own walk reaches again is reported once. The facts keep saying that
//! the check did not run on the crate (`ChecksRun::drops`), so the importing crate still follows
//! the code of such a crate as described above; the recorded findings only add rejections.

use crate::fun_facts::{
    DynFacts, FunFacts, FunFactsTable, InvariantBlock, NoUnwindFact, RecordedFinding, VtableProblem,
};
use crate::mono_items::MonoItems;
use crate::verus_items::{OpenInvariantBlockItem, VerusItem, VerusItems};
use rustc_hir::def::DefKind;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{
    BasicBlock, Body, BorrowKind, Local, LocalDecl, Operand, Rvalue, START_BLOCK, SourceInfo,
    StatementKind, TerminatorKind,
};
use rustc_middle::ty::{
    ClauseKind, EarlyBinder, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TyKind, TypingEnv,
    Unnormalized,
};
use rustc_span::Span;
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::{HashMap, HashSet};
use vir::ast::{Krate, Path};

/// What dropping a value can run, as far as this pass can tell
enum DropGlue<'tcx> {
    /// the `Drop` impl of `ty` (its `drop` method)
    Impl(Ty<'tcx>, DefId),
    /// drop glue of `ty` that this pass cannot see
    Unknown(Ty<'tcx>),
}

/// Whether `ty` is a projection (an associated type) that mentions a type parameter
fn is_param_projection(ty: Ty<'_>) -> bool {
    use rustc_middle::ty::TypeVisitableExt;
    matches!(ty.kind(), TyKind::Alias(_, a) if matches!(a.kind, rustc_middle::ty::AliasTyKind::Projection { .. }))
        && ty.has_param()
}

/// The drop glue of `ty` (`lenient`: a type parameter, and a projection of one, has no drop glue,
/// see `Cx::env`)
fn drop_glue_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    lenient: bool,
    seen: &mut HashSet<Ty<'tcx>>,
    out: &mut Vec<DropGlue<'tcx>>,
) {
    if !seen.insert(ty) || !ty.needs_drop(tcx, typing_env) {
        return;
    }
    let mut walk = |t: Ty<'tcx>, out: &mut Vec<DropGlue<'tcx>>| {
        drop_glue_of(tcx, typing_env, t, lenient, seen, out)
    };
    match ty.kind() {
        // no drop glue (`needs_drop` is false for these; listed for exhaustiveness)
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Never
        | TyKind::Foreign(_)
        | TyKind::FnDef(..)
        | TyKind::FnPtr(..)
        | TyKind::RawPtr(..)
        | TyKind::Ref(..) => {}
        TyKind::Adt(adt, args) => {
            if let Some(d) = tcx.adt_destructor(adt.did()) {
                out.push(DropGlue::Impl(ty, d.did));
            }
            for v in adt.variants() {
                for f in v.fields.iter() {
                    match tcx.try_normalize_erasing_regions(typing_env, f.ty(tcx, args)) {
                        Ok(t) => walk(t, out),
                        Err(_) => out.push(DropGlue::Unknown(f.ty(tcx, args).skip_normalization())),
                    }
                }
            }
            // container types (`Vec<T>`, `Box<T>`, ...) drop their elements through raw
            // pointers, which the field walk does not see: walk the type arguments too
            for a in args.types() {
                walk(a, out);
            }
        }
        TyKind::Tuple(ts) => {
            for t in ts.iter() {
                walk(t, out);
            }
        }
        TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => walk(*t, out),
        TyKind::Closure(_, args) => {
            for t in args.as_closure().upvar_tys() {
                walk(t, out);
            }
        }
        TyKind::CoroutineClosure(_, args) => {
            for t in args.as_coroutine_closure().upvar_tys() {
                walk(t, out);
            }
        }
        TyKind::Alias(..) => {
            match tcx.try_normalize_erasing_regions(typing_env, Unnormalized::new_wip(ty)) {
                Ok(t) if t != ty && !matches!(t.kind(), TyKind::Alias(..)) => walk(t, out),
                // (a projection of a type parameter: the part that depends on the parameter)
                _ if lenient && is_param_projection(ty) => {}
                _ => out.push(DropGlue::Unknown(ty)),
            }
        }
        // (the part that depends on the parameter: see `Cx::env`)
        TyKind::Param(_) if lenient => {}
        // the drop glue depends on a type this pass does not know (a type parameter, the type
        // behind a `dyn`), or on state it does not model (a coroutine's saved locals)
        TyKind::Param(_)
        | TyKind::Dynamic(..)
        | TyKind::Coroutine(..)
        | TyKind::CoroutineWitness(..)
        | TyKind::UnsafeBinder(_)
        | TyKind::Bound(..)
        | TyKind::Placeholder(_)
        | TyKind::Infer(_)
        | TyKind::Error(_) => out.push(DropGlue::Unknown(ty)),
    }
}

/// The finding of a check: the error, and notes (the place that used the instance)
pub(crate) struct DropFinding {
    pub span: Span,
    pub msg: String,
    pub notes: Vec<(Span, String)>,
    /// the instance with the problem
    pub function: String,
    /// what is relied on there (for example "an invariant block"), if it is a place of a function
    pub context: String,
}

/// How the check is used
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DropCheckMode {
    /// the findings are errors, and the problems that imported crates recorded are reported
    Enforce,
    /// the crate was built with `--no-check-drops` and exports: the findings are recorded in
    /// the export for the crates that import it
    Record,
}

/// `s` without the prefix `krate::` of the paths that name an item of that crate (the crate's own
/// build prints its items without it)
fn without_crate_prefix(s: &str, krate: &str) -> String {
    let prefix = format!("{krate}::");
    let mut out = String::new();
    let mut rest = s;
    while let Some(i) = rest.find(&prefix) {
        let (before, after) = rest.split_at(i);
        out.push_str(before);
        let boundary = !before
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == ':');
        if boundary {
            rest = &after[prefix.len()..];
        } else {
            out.push_str(&prefix);
            rest = &after[prefix.len()..];
        }
    }
    out.push_str(rest);
    out
}

/// `s` without its generic arguments (`Holder::<u8>::go::<T>` is `Holder::go`)
fn without_generic_args(s: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '<' => depth += 1,
            '>' if depth > 0 => depth -= 1,
            ':' if depth == 0 => {
                // (the `::` before a list of arguments goes with it)
                let mut rest = chars.clone();
                if rest.next() == Some(':') && rest.next() == Some('<') {
                    chars.next();
                } else {
                    out.push(c);
                }
            }
            _ if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out
}

/// `msg` without the note " (in the instance `...`)" of a finding in an instance
pub(crate) fn without_instance_note(msg: &str) -> String {
    const NOTE: &str = " (in the instance `";
    match msg.find(NOTE).and_then(|i| msg[i..].find("`)").map(|j| (i, i + j + 2))) {
        Some((i, j)) => format!("{}{}", &msg[..i], &msg[j..]),
        None => msg.to_string(),
    }
}

/// The findings of the check of the bodies as facts for the export
pub(crate) fn recorded_body_findings(
    tcx: TyCtxt<'_>,
    findings: &[crate::mir_drops_body::IntraFinding],
) -> Vec<RecordedFinding> {
    let krate = tcx.crate_name(rustc_span::def_id::LOCAL_CRATE).to_string();
    let sm = tcx.sess.source_map();
    findings
        .iter()
        .map(|f| RecordedFinding {
            krate: krate.clone(),
            function: f.function.clone(),
            context: f.context.clone(),
            reason: f.msg.clone(),
            location: sm.span_to_diagnostic_string(f.span),
        })
        .collect()
}

/// The findings as facts for the export (`location` is the text of the source location)
pub(crate) fn recorded_findings(tcx: TyCtxt<'_>, findings: &[DropFinding]) -> Vec<RecordedFinding> {
    let krate = tcx.crate_name(rustc_span::def_id::LOCAL_CRATE).to_string();
    let sm = tcx.sess.source_map();
    findings
        .iter()
        .map(|f| RecordedFinding {
            krate: krate.clone(),
            function: f.function.clone(),
            context: f.context.clone(),
            reason: std::iter::once(f.msg.clone())
                .chain(
                    f.notes
                        .iter()
                        .map(|(sp, n)| format!("; {n} (at {})", sm.span_to_diagnostic_string(*sp))),
                )
                .collect::<Vec<_>>()
                .concat(),
            location: sm.span_to_diagnostic_string(f.span),
        })
        .collect()
}

/// For each basic block that is not on a cleanup path, the invariant blocks open when it runs
/// (innermost last; `true` for an atomic invariant). `None` for blocks not reached, and for
/// every block if the begin and end calls do not nest properly, in which case the caller
/// must assume the worst.
fn open_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    verus_items: &VerusItems,
) -> Option<HashMap<BasicBlock, Vec<bool>>> {
    let item = |func: &Operand<'tcx>| match func.ty(body, tcx).kind() {
        TyKind::FnDef(d, _) => match verus_items.id_to_name.get(d) {
            Some(VerusItem::OpenInvariantBlock(i)) => Some(*i),
            _ => None,
        },
        _ => None,
    };
    let mut state: HashMap<BasicBlock, Vec<bool>> = HashMap::new();
    let mut work = vec![(START_BLOCK, vec![])];
    while let Some((bb, open)) = work.pop() {
        if body.basic_blocks[bb].is_cleanup {
            continue; // already unwinding
        }
        match state.get(&bb) {
            Some(prev) if *prev == open => continue,
            Some(_) => return None, // reached with different invariants open
            None => {}
        }
        state.insert(bb, open.clone());
        let term = body.basic_blocks[bb].terminator();
        let mut after = open;
        if let TerminatorKind::Call { func, .. } = &term.kind {
            match item(func) {
                Some(OpenInvariantBlockItem::OpenAtomicInvariantBegin) => after.push(true),
                Some(OpenInvariantBlockItem::OpenLocalInvariantBegin) => after.push(false),
                Some(OpenInvariantBlockItem::OpenInvariantEnd) => {
                    after.pop()?;
                }
                None => {}
            }
        }
        for s in term.successors() {
            work.push((s, after.clone()));
        }
    }
    Some(state)
}

/// The MIR of a verified function of this crate as it is before optimization (it has the markers
/// of the invariant blocks, and the calls that optimization would inline), kept before the
/// collector takes it, and what is known about its reliance points.
pub(crate) struct BodyCopy<'tcx> {
    body: Body<'tcx>,
    /// the call terminators that take a mutable reference to a field of a datatype with a
    /// type invariant (reliance point 4)
    invariant_calls: HashSet<BasicBlock>,
}

pub(crate) struct BodyCopies<'tcx> {
    copies: HashMap<LocalDefId, BodyCopy<'tcx>>,
    /// functions whose MIR had been taken already
    missing: HashSet<LocalDefId>,
}

fn path_of<'tcx>(tcx: TyCtxt<'tcx>, verus_items: &VerusItems, def: DefId) -> Option<Path> {
    crate::rust_to_vir_path::def_id_to_vir_path_option(tcx, verus_items, def)
}

/// The facts of a function (of its enclosing function if it is a closure)
fn facts_of<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    table: &'a FunFactsTable,
    def: DefId,
) -> Option<&'a FunFacts> {
    let root = tcx.typeck_root_def_id(def);
    table.get(&path_of(tcx, verus_items, root)?)
}

/// Whether Verus verified the function: an executable function with a body that it verifies, and,
/// for a function of another crate, one whose crate was built with the lifetime checks, the
/// check of drops and the verification of function bodies (the facts record the checks that
/// ran). Otherwise it is trusted as an `external_body` function is, and followed where verified
/// code relies on it.
fn is_verified(def: DefId, f: &FunFacts) -> bool {
    f.verified_exec()
        && (def.is_local() || (f.checks.verify && f.checks.lifetime && f.checks.drops))
}

/// The `Drop::drop` methods of this crate's impls of `Drop` that Verus does not know: the facts
/// have no entry for them (they are neither verified nor given a specification). The drop check
/// of a crate that imports this one distrusts them, as it does those of its own crate.
pub(crate) fn unverified_drop_impls(
    tcx: TyCtxt<'_>,
    verus_items: &VerusItems,
    table: &FunFactsTable,
) -> Vec<Path> {
    let Some(drop_trait) = tcx.lang_items().drop_trait() else { return vec![] };
    let mut out = vec![];
    for imp in tcx.all_impls(drop_trait) {
        if !imp.is_local() {
            continue;
        }
        for item in tcx.associated_item_def_ids(imp) {
            if tcx.def_kind(*item) == DefKind::AssocFn
                && facts_of(tcx, verus_items, table, *item).is_none()
            {
                if let Some(p) = path_of(tcx, verus_items, *item) {
                    out.push(p);
                }
            }
        }
    }
    out
}

/// The file and the byte range in it of the source that `span` comes from (the call site of a
/// macro, if it comes from one), or `None` if there is none
pub(crate) fn source_range(tcx: TyCtxt<'_>, span: Span) -> Option<(String, u32, u32)> {
    let span = span.source_callsite();
    if span.is_dummy() {
        return None;
    }
    let sm = tcx.sess.source_map();
    let lo = sm.lookup_byte_offset(span.lo());
    let hi = sm.lookup_byte_offset(span.hi());
    if lo.sf.start_pos != hi.sf.start_pos {
        return None;
    }
    Some((lo.sf.name.prefer_local_unconditionally().to_string(), lo.pos.0, hi.pos.0))
}

/// Whether the terminator or statement with `info`, in the compiled (optimized) MIR of a function
/// of another crate, is inside an invariant block of that function, and inside an atomic one.
/// That MIR has no markers, so this goes by the spans of the blocks that the crate exported. An
/// inlined callee's code counts at the call. Where the position cannot be found, it counts as
/// inside (fail closed).
fn block_context<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    info: SourceInfo,
    blocks: &[InvariantBlock],
) -> (bool, bool) {
    let (mut span, mut scope) = (info.span, info.scope);
    for _ in 0..=body.source_scopes.len() {
        let data = &body.source_scopes[scope];
        let inlined_in =
            if data.inlined.is_some() { Some(scope) } else { data.inlined_parent_scope };
        let Some(s) = inlined_in else { break };
        let d = &body.source_scopes[s];
        let (Some((_, call_span)), Some(parent)) = (d.inlined, d.parent_scope) else {
            return (true, true);
        };
        span = call_span;
        scope = parent;
    }
    let Some((file, lo, hi)) = source_range(tcx, span) else { return (true, true) };
    if !blocks.iter().any(|b| b.file == file) {
        return (true, true);
    }
    let inside = |atomic_only: bool| {
        blocks
            .iter()
            .any(|b| b.file == file && b.lo <= lo && hi <= b.hi && (!atomic_only || b.atomic))
    };
    (inside(false), inside(true))
}

fn is_fn_like(tcx: TyCtxt<'_>, def: DefId) -> bool {
    matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
}

/// What a verified function relies on (see the reliance points in the module documentation)
#[derive(Clone, Copy, Default, Debug)]
struct Reliance {
    /// reliance point 1: the whole body
    no_unwind: bool,
    /// reliance point 2: the whole body
    atomic: bool,
    /// reliance point 3: the function (or one of its closures) has an invariant block
    block: bool,
}

impl Reliance {
    fn any(&self) -> bool {
        self.no_unwind || self.atomic || self.block
    }
}

/// The reliance of a verified exec function; `None` for a function that Verus does not verify
fn reliance_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    table: &FunFactsTable,
    def: DefId,
) -> Option<Reliance> {
    let f = facts_of(tcx, verus_items, table, def)?;
    // (a function of another crate counts also if its crate did not run every check: its blocks and
    // specifications are relied on here, and its own crate did not check them, so its instances
    // are checked where this crate lists them)
    if !f.verified_exec() {
        return None;
    }
    // (Verus assumes that closures unwind: only their invariant blocks count)
    if tcx.is_closure_like(def) {
        return Some(Reliance { block: f.has_invariant_block, ..Default::default() });
    }
    let r = Reliance {
        no_unwind: f.no_unwind != NoUnwindFact::MayUnwind,
        atomic: f.atomic,
        block: f.has_invariant_block,
    };
    // (a method of a trait impl has the `no_unwind` of the trait method in its facts: callers
    // through a type parameter or a `dyn` assume it)
    Some(r)
}

/// The locals of `body` that may hold, or hold something made from, a mutable reference to a
/// field of a datatype with a type invariant
fn invariant_borrow_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    inv_types: &HashSet<Path>,
    body: &Body<'tcx>,
) -> HashSet<Local> {
    struct Locals(Vec<Local>);
    impl<'tcx> Visitor<'tcx> for Locals {
        fn visit_local(
            &mut self,
            local: Local,
            _: rustc_middle::mir::visit::PlaceContext,
            _: rustc_middle::mir::Location,
        ) {
            self.0.push(local);
        }
    }
    let field_of_invariant_type = |place: &rustc_middle::mir::Place<'tcx>| {
        place.iter_projections().any(|(base, elem)| {
            if !matches!(elem, rustc_middle::mir::ProjectionElem::Field(..)) {
                return false;
            }
            match base.ty(body, tcx).ty.kind() {
                TyKind::Adt(adt, _) => {
                    path_of(tcx, verus_items, adt.did()).is_some_and(|p| inv_types.contains(&p))
                }
                _ => false,
            }
        })
    };
    let mut tainted: HashSet<Local> = HashSet::new();
    loop {
        let before = tainted.len();
        for data in body.basic_blocks.iter() {
            for stmt in data.statements.iter() {
                let StatementKind::Assign(assign) = &stmt.kind else { continue };
                let (dest, rvalue) = &**assign;
                let mut ls = Locals(vec![]);
                ls.visit_rvalue(rvalue, rustc_middle::mir::Location::START);
                let borrows_field = match rvalue {
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, p) | Rvalue::RawPtr(_, p) => {
                        field_of_invariant_type(p)
                    }
                    _ => false,
                };
                if borrows_field || ls.0.iter().any(|l| tainted.contains(l)) {
                    tainted.insert(dest.local);
                }
            }
            if let TerminatorKind::Call { args, destination, .. } = &data.terminator().kind {
                let uses = args.iter().any(|a| {
                    matches!(&a.node, Operand::Move(p) | Operand::Copy(p) if tainted.contains(&p.local))
                });
                if uses {
                    tainted.insert(destination.local);
                }
            }
        }
        if tainted.len() == before {
            return tainted;
        }
    }
}

fn invariant_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    inv_types: &HashSet<Path>,
    body: &Body<'tcx>,
) -> HashSet<BasicBlock> {
    if inv_types.is_empty() {
        return HashSet::new();
    }
    let tainted = invariant_borrow_locals(tcx, verus_items, inv_types, body);
    let mut out = HashSet::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if let TerminatorKind::Call { args, .. } = &data.terminator().kind {
            if args.iter().any(|a| {
                matches!(&a.node, Operand::Move(p) | Operand::Copy(p) if tainted.contains(&p.local))
            }) {
                out.insert(bb);
            }
        }
    }
    out
}

/// The datatypes of this crate and of the crates it imports that have a user-defined type
/// invariant
pub(crate) fn datatypes_with_invariant(krate: &Krate, others: &[Krate]) -> HashSet<Path> {
    let mut out = HashSet::new();
    for k in others.iter().chain(std::iter::once(krate)) {
        for d in k.datatypes.iter() {
            if d.x.user_defined_invariant_fn.is_some() {
                if let vir::ast::Dt::Path(p) = &d.x.name {
                    out.insert(p.clone());
                }
            }
        }
    }
    out
}

/// Builds the MIR for the evaluation of constants of each `const fn` that has a promoted
/// constant (`const fn f() -> &'static [u8] { &[1] }`), before anything asks for the drop-elaborated
/// MIR of such a function (`copy_bodies`, the mono item collector). Elaborating the drops of a
/// `const fn` evaluates its promoted constants, and the evaluator builds its own MIR of the
/// function, whose lint evaluates them again: without this MIR in place, the evaluation of a
/// promoted constant waits for itself (rustc's error E0391, a cycle). (rustc's own evaluator
/// reads the MIR of a promoted constant from a query that does not elaborate the drops of the
/// function, so plain rustc has no such cycle.)
pub(crate) fn prepare_const_fns(tcx: TyCtxt<'_>) {
    for local in tcx.hir_body_owners() {
        let def = local.to_def_id();
        if !is_fn_like(tcx, def) || tcx.is_constructor(def) {
            continue;
        }
        if tcx.hir_body_const_context(local).is_none() {
            continue;
        }
        let (_, promoted) = tcx.mir_promoted(local);
        if promoted.is_stolen() || promoted.borrow().is_empty() {
            continue;
        }
        rustc_const_eval_verus::verus::ensure_mir_for_ctfe(tcx, local);
    }
}

/// Takes copies of the pre-optimization MIR of the verified functions of this crate that have
/// reliance points. This has to come before the mono item collector runs, which takes the MIR.
pub(crate) fn copy_bodies<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    table: &FunFactsTable,
    inv_types: &HashSet<Path>,
) -> BodyCopies<'tcx> {
    let mut copies = HashMap::new();
    let mut missing = HashSet::new();
    for local in tcx.hir_body_owners() {
        let def = local.to_def_id();
        if !is_fn_like(tcx, def) {
            continue;
        }
        let Some(rel) = reliance_of(tcx, verus_items, table, def) else { continue };
        let steal = tcx.mir_drops_elaborated_and_const_checked(local);
        if steal.is_stolen() {
            missing.insert(local);
            continue;
        }
        let body = steal.borrow().clone();
        let invariant_calls = invariant_calls(tcx, verus_items, inv_types, &body);
        if rel.any() || !invariant_calls.is_empty() {
            copies.insert(local, BodyCopy { body, invariant_calls });
        }
    }
    BodyCopies { copies, missing }
}

/// Whether `def` is the closure that holds the body of an `atomically` block
/// (`f(..) atomically |update| { .. }`). Its body is a proof block, and the compiled program has
/// no such closure (the macro passes `Tracked::assume_new_fallback(..)` instead), so its code
/// never runs.
fn is_atomically_body<'tcx>(tcx: TyCtxt<'tcx>, verus_items: &VerusItems, def: DefId) -> bool {
    let Some(local) = def.as_local() else { return false };
    if !tcx.is_closure_like(def) {
        return false;
    }
    let hir_id = tcx.local_def_id_to_hir_id(local);
    let rustc_hir::Node::Expr(call) = tcx.parent_hir_node(hir_id) else { return false };
    let rustc_hir::ExprKind::Call(fun, _) = call.kind else { return false };
    let rustc_hir::ExprKind::Path(qpath) = &fun.kind else { return false };
    let typeck = tcx.typeck(tcx.typeck_root_def_id(def).expect_local());
    let rustc_hir::def::Res::Def(_, fdef) = typeck.qpath_res(qpath, fun.hir_id) else {
        return false;
    };
    matches!(
        verus_items.id_to_name.get(&fdef),
        Some(VerusItem::Spec(crate::verus_items::SpecItem::Atomically))
    )
}

/// A function of `core`, `alloc` or `std`
fn in_std(tcx: TyCtxt<'_>, def: DefId) -> bool {
    !def.is_local() && matches!(tcx.crate_name(def.krate).as_str(), "core" | "alloc" | "std")
}

/// `in_std`, or a function of `hashbrown` as the standard library builds it (the code of `HashMap`
/// and `HashSet` is there; a crate of the user that has that name is not). Only for what the
/// walk of a generic function leaves unread at its limit (`holds_user_type_with`): elsewhere
/// the code of `hashbrown` is read as the code of any crate (`in_std` does not hold), and a
/// function of it that is given a type of the user is followed.
fn in_std_crates(tcx: TyCtxt<'_>, def: DefId) -> bool {
    in_std(tcx, def)
        || (!def.is_local()
            && tcx.crate_name(def.krate).as_str() == "hashbrown"
            && tcx
                .used_crate_source(def.krate)
                .paths()
                .any(|p| p.starts_with(tcx.sess.opts.sysroot.path())))
}

/// Whether no value of a user's type can be passed to, or returned from, a function with these
/// types, through them: scalars, references, pointers, slices, arrays and tuples of such types,
/// and the datatypes of `core`, `alloc` and `std` whose fields (to any depth) are such types and
/// that have no type argument. A type parameter, a `dyn` type, a function or closure type, an
/// opaque type and the datatype of another crate are not.
fn closed_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
    if !seen.insert(ty) {
        return true;
    }
    match ty.kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Str
        | TyKind::Never => true,
        TyKind::Ref(_, t, _)
        | TyKind::RawPtr(t, _)
        | TyKind::Slice(t)
        | TyKind::Array(t, _)
        | TyKind::Pat(t, _) => closed_type(tcx, *t, seen),
        TyKind::Tuple(ts) => ts.iter().all(|t| closed_type(tcx, t, seen)),
        TyKind::Adt(adt, args) => {
            in_std(tcx, adt.did())
                && args.types().all(|t| closed_type(tcx, t, seen))
                && adt.all_fields().all(|f| {
                    match tcx.try_normalize_erasing_regions(
                        TypingEnv::fully_monomorphized(),
                        f.ty(tcx, args),
                    ) {
                        Ok(t) => closed_type(tcx, t, seen),
                        Err(_) => false,
                    }
                })
        }
        _ => false,
    }
}

/// The signature of a function of `core`, `alloc` or `std` that has no type parameter
fn std_signature_is_closed<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> bool {
    if !in_std(tcx, def)
        || !is_fn_like(tcx, def)
        || tcx.generics_of(def).requires_monomorphization(tcx)
    {
        return false;
    }
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    let mut seen = HashSet::new();
    sig.inputs_and_output.iter().all(|t| closed_type(tcx, t, &mut seen))
}

/// Why an intrinsic may run code of the user: its signature has a function or `dyn` type, or a
/// type parameter that is one
fn intrinsic_problem<'tcx>(
    tcx: TyCtxt<'tcx>,
    inst: Instance<'tcx>,
    lenient: bool,
) -> Option<String> {
    let def = inst.def_id();
    let sig = tcx.fn_sig(def).instantiate(tcx, inst.args).skip_binder();
    let runs_code = |t: Ty<'tcx>| {
        t.walk().filter_map(|a| a.as_type()).any(|t| {
            // (see `Cx::env`)
            if lenient && (matches!(t.kind(), TyKind::Param(_)) || is_param_projection(t)) {
                return false;
            }
            matches!(
                t.kind(),
                TyKind::FnDef(..)
                    | TyKind::FnPtr(..)
                    | TyKind::Closure(..)
                    | TyKind::CoroutineClosure(..)
                    | TyKind::Dynamic(..)
                    | TyKind::Alias(..)
                    | TyKind::Param(_)
            )
        })
    };
    if sig.inputs_and_output.iter().any(runs_code) || inst.args.types().any(runs_code) {
        Some(format!("the intrinsic `{}` may run a function", tcx.item_name(def)))
    } else {
        None
    }
}

const MAX_FOLLOWED: usize = 4000;

/// How many functions and instances the reading of a verified generic function (the walk of
/// `check_drops` for an identity instance) reads. It reads each once, in the environment of the
/// function; std-heavy code reaches some thousands (each use of a `HashMap`, a `BTreeMap`,
/// `format!` or a sort over another type adds a hundred or so).
const MAX_WALKED: usize = 32000;

/// How often one function may be on a chain of calls that is read in the environment of a generic
/// function (`Cx::env`) before the check gives up on it, where `grows` has not found a repeat
/// that grows. This is rustc's recursion limit, which counts for each definition how often it is
/// on the chain (an instantiation that goes deeper is an error of the compiler), not the length
/// of the chain: a chain of many different functions is read to its end.
const MAX_DEPTH: usize = 128;

/// Whether `later` is the same generic definition as `earlier`, reached again with arguments that
/// each hold the argument of `earlier` at that place, and not the same ones: a type that grows
/// with each round (`rec::<T>` calls `rec::<(T, P)>`). A chain of calls that does this has no
/// end. One that repeats the same instances (`sw<A, B>` and `sw<B, A>`, or a call of a base
/// instance), or reaches the same function with a type that holds less in one place (the code of
/// `Vec<Vec<T>>` that calls that of `Vec<T>`), does not grow, and is read once for each instance.
fn grows<'tcx>(later: Instance<'tcx>, earlier: Instance<'tcx>) -> bool {
    later.def_id() == earlier.def_id()
        && later.args != earlier.args
        && later.args.len() == earlier.args.len()
        && later.args.iter().zip(earlier.args.iter()).all(|(l, e)| l.walk().any(|w| w == e))
}

/// ` (`a` calls `b`)`, or nothing for a chain of one
fn via(chain: &[String]) -> String {
    if chain.len() > 1 { format!(" (`{}`)", chain.join("` calls `")) } else { String::new() }
}

/// Whether the arguments of an instance that the walk read hold a type of the user
/// (`holds_user_type_with`). The arguments of a closure that `core`, `alloc`, `std` or `hashbrown`
/// defines are those of its parent, the types of its captured values, and its signature, which holds
/// no value.
fn instance_holds_user_type<'tcx>(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>) -> bool {
    let user = |t: Ty<'tcx>| holds_user_type_with(tcx, t, true, true);
    if let InstanceKind::Item(def) = inst.def
        && in_std_crates(tcx, def)
        && matches!(tcx.def_kind(def), DefKind::Closure)
    {
        let c = inst.args.as_closure();
        return c.upvar_tys().iter().any(user)
            || c.parent_args().iter().filter_map(|a| a.as_type()).any(user);
    }
    inst.args.types().any(user)
}

/// Whether a type holds a type that the user wrote, or that can run code of the user: a datatype
/// that is not std's, a closure, a function, a type parameter, an opaque type. (A `dyn` type is not
/// listed: the walk of the drop glue reports it already.)
fn holds_user_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, lenient: bool) -> bool {
    holds_user_type_with(tcx, ty, lenient, false)
}

/// `holds_user_type`; with `std_fns`, `hashbrown` counts as std (`in_std_crates`), and a closure or
/// function item that `core`, `alloc`, `std` or `hashbrown` defines counts for what its own
/// arguments hold (the captured values and the arguments of its
/// parent), and not as a closure or function: such a closure is part of the std code that uses it
fn holds_user_type_with<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    lenient: bool,
    std_fns: bool,
) -> bool {
    let std = |d: DefId| if std_fns { in_std_crates(tcx, d) } else { in_std(tcx, d) };
    let mut walker = ty.walk();
    while let Some(a) = walker.next() {
        let Some(t) = a.as_type() else { continue };
        let user = match t.kind() {
            TyKind::Closure(d, args) if std_fns && std(*d) => {
                walker.skip_current_subtree();
                let c = args.as_closure();
                c.upvar_tys().iter().any(|u| holds_user_type_with(tcx, u, lenient, std_fns))
                    || c.parent_args()
                        .iter()
                        .filter_map(|a| a.as_type())
                        .any(|u| holds_user_type_with(tcx, u, lenient, std_fns))
            }
            TyKind::FnDef(d, _) if std_fns && std(*d) => false,
            TyKind::Adt(adt, _) => !std(adt.did()),
            // (see `Cx::env`)
            TyKind::Param(_) => !lenient,
            TyKind::Alias(..) if lenient && is_param_projection(t) => false,
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never
            | TyKind::Ref(..)
            | TyKind::RawPtr(..)
            | TyKind::Slice(_)
            | TyKind::Array(..)
            | TyKind::Pat(..)
            | TyKind::Tuple(_)
            | TyKind::Dynamic(..) => false,
            _ => true,
        };
        if user {
            return true;
        }
    }
    false
}

/// Whether a bound `T: tr` lets a function call code of `T`: the trait has an associated item
/// (a method, a constant or a type, which may carry bounds of its own), or a supertrait that
/// has one (`Copy` gives `Clone`). A trait with no associated item and no such supertrait
/// (`Sized`, `Send`, `Sync`, `Unpin`, `UnwindSafe` and the user's own marker traits) gives
/// nothing to call.
fn trait_gives_code(tcx: TyCtxt<'_>, tr: DefId, seen: &mut HashSet<DefId>) -> bool {
    if !seen.insert(tr) {
        return false;
    }
    // (a trait alias, such as `core::ptr::Thin` in the bound of `ptr::null`, has no items of its
    // own, and rustc has none to give for it: count it as giving code, which only makes the
    // callee be read)
    if tcx.def_kind(tr) == DefKind::TraitAlias {
        return true;
    }
    if !tcx.associated_item_def_ids(tr).is_empty() {
        return true;
    }
    tcx.explicit_super_clauses_of(tr).iter_identity_copied().any(|u| {
        let (c, _) = u.skip_norm_wip();
        match c.kind().skip_binder() {
            ClauseKind::Trait(p) => trait_gives_code(tcx, p.def_id(), seen),
            ClauseKind::RegionOutlives(_)
            | ClauseKind::TypeOutlives(_)
            | ClauseKind::ConstArgHasType(..)
            | ClauseKind::WellFormed(_) => false,
            // (a projection bound, or a kind that this pass does not know: it counts)
            _ => true,
        }
    })
}

/// The indices of the type parameters of the function `def` (and of the impl or trait around
/// it) that its bounds let it call code of: a parameter that occurs in a bound whose trait
/// `trait_gives_code`, or in a projection bound, or in a bound of a kind that is not known
fn params_with_code<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> HashSet<u32> {
    let mut out = HashSet::new();
    let mut add = |args: &mut dyn Iterator<Item = rustc_middle::ty::GenericArg<'tcx>>| {
        for a in args {
            for w in a.walk() {
                if let Some(t) = w.as_type() {
                    if let TyKind::Param(p) = t.kind() {
                        out.insert(p.index);
                    }
                }
            }
        }
    };
    let mut cur = Some(def);
    while let Some(d) = cur {
        let preds = tcx.clauses_of(d);
        for (c, _) in preds.clauses {
            match c.kind().skip_binder() {
                ClauseKind::Trait(p) => {
                    if trait_gives_code(tcx, p.def_id(), &mut HashSet::new()) {
                        add(&mut p.trait_ref.args.iter());
                    }
                }
                ClauseKind::RegionOutlives(_)
                | ClauseKind::TypeOutlives(_)
                | ClauseKind::ConstArgHasType(..)
                | ClauseKind::WellFormed(_) => {}
                other => {
                    // (a projection bound or a kind that this pass does not know: it counts,
                    // with every parameter that the bound mentions)
                    let mut v: Vec<rustc_middle::ty::GenericArg<'tcx>> = vec![];
                    if let ClauseKind::Projection(p) = other {
                        v.extend(p.projection_term.args.iter());
                        v.push(p.term.into_arg());
                    }
                    add(&mut v.into_iter());
                }
            }
        }
        cur = preds.parent;
    }
    out
}

/// `holds_user_type`, or a `dyn` type somewhere in it (which can hide a user's type)
fn may_run_user_code<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, lenient: bool) -> bool {
    holds_user_type(tcx, ty, lenient)
        || ty.walk().filter_map(|a| a.as_type()).any(|t| matches!(t.kind(), TyKind::Dynamic(..)))
}

/// What is wrong with a drop where Verus relies on no unwinding or on one atomic step
enum GlueProblem<'tcx> {
    /// a `Drop` impl runs in an atomic context
    Atomic(Ty<'tcx>),
    /// the `Drop` impl of this crate is not known to Verus
    Unverified(Ty<'tcx>),
    /// drop glue that this pass cannot see (in an atomic context, if the flag is set)
    Unknown(Ty<'tcx>, bool),
    /// the code of a `Drop` impl of the standard library, which runs methods of the user's types
    /// (what is wrong with it, and the chain of calls to it)
    Std(Ty<'tcx>, String, Vec<String>),
}

impl<'tcx> GlueProblem<'tcx> {
    /// The problem of a drop in the body that relies on it
    fn direct(&self, context: &str) -> String {
        match self {
            GlueProblem::Atomic(t) => format!(
                "this may drop a `{t}` in {context}, but running its `Drop` impl is not one \
                 atomic step (move the value out)"
            ),
            GlueProblem::Unverified(t) => format!(
                "this may drop a `{t}`, whose `Drop` impl is not verified, in {context}; the \
                 impl may unwind or open invariants (verify the `Drop` impl, or move the value \
                 out)"
            ),
            GlueProblem::Unknown(t, atomic) => format!(
                "this may drop a `{t}` in {context}, whose drop glue is not known here: it may \
                 run a `Drop` impl that unwinds{} (move the value out, or drop it outside)",
                if *atomic { " or is not one atomic step" } else { "" }
            ),
            GlueProblem::Std(t, what, chain) => format!(
                "this may drop a `{t}`, whose `Drop` impl runs code of the user's types that {what}{}, in {context} (move the value out, or drop it outside)",
                via(chain)
            ),
        }
    }

    /// The problem of a drop in a callee
    fn in_callee(&self) -> String {
        match self {
            GlueProblem::Atomic(t) => {
                format!("may drop a `{t}`, but running its `Drop` impl is not one atomic step")
            }
            GlueProblem::Unverified(t) => {
                format!(
                    "may drop a `{t}`, whose `Drop` impl is not verified (it may unwind or open invariants)"
                )
            }
            GlueProblem::Unknown(t, _) => {
                format!(
                    "may drop a `{t}`, whose drop glue is not known here (it may run a `Drop` impl that unwinds)"
                )
            }
            GlueProblem::Std(t, what, chain) => {
                format!(
                    "may drop a `{t}`, whose `Drop` impl runs code of the user's types that {what}{}",
                    via(chain)
                )
            }
        }
    }
}

/// The call through a vtable that a call of the trait method `m` is, if its `Self` type is a `dyn`
/// type of that trait (or of a trait that has it as a supertrait): `Instance::try_resolve` gives
/// `None` for such a call where the trait's arguments mention a type parameter, as it resolves
/// only vtable calls that have none. `None` here: the call is not such a call. (The index in the
/// vtable is not used by this pass.)
fn virtual_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    m: DefId,
    args: rustc_middle::ty::GenericArgsRef<'tcx>,
) -> Option<Instance<'tcx>> {
    let tr = tcx.trait_of_assoc(m)?;
    let TyKind::Dynamic(preds, ..) = args.types().next()?.kind() else { return None };
    let principal = preds.principal()?.def_id();
    if !rustc_type_ir::Interner::supertrait_def_ids(tcx, principal).any(|s| s == tr) {
        return None;
    }
    Some(Instance { def: InstanceKind::Virtual(m, 0), args })
}

struct Cx<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    verus_items: &'a VerusItems,
    table: &'a FunFactsTable,
    mono: &'a MonoItems<'tcx>,
    /// the method implementations among the mono items, by the trait method they implement
    impls_of: HashMap<DefId, Vec<Instance<'tcx>>>,
    /// instances whose code, followed from a reliance point, has no problem
    clean: HashMap<(Instance<'tcx>, bool), Vec<Instance<'tcx>>>,
    /// instances whose code has a problem: what it is, and the chain of calls to it
    bad: HashMap<(Instance<'tcx>, bool), (String, Vec<String>)>,
    trusted: HashSet<String>,
    /// the instances of verified `Drop` impls that the drop glue walked since the last look
    glue_reached: Vec<Instance<'tcx>>,
    /// the instances of `Drop` impls of the standard library whose type arguments hold a type of
    /// the user, which the drop glue walked since the last look: their code runs the user's
    /// methods, so it is followed like a callee
    glue_followed: Vec<Instance<'tcx>>,
    /// following the code of a std `Drop` impl (see `glue_problems_deep`): a function that is not
    /// std's and that Verus does not verify may unwind. The caches below are for this mode.
    in_drop: bool,
    /// `inert` asks for types that have no `Drop` impl at all (for an atomic context)
    inert_atomic: bool,
    clean_drop: HashMap<(Instance<'tcx>, bool), Vec<Instance<'tcx>>>,
    bad_drop: HashMap<(Instance<'tcx>, bool), (String, Vec<String>)>,
    followed: usize,
    /// the callee of a call in verified code that `follow` is asked about: Verus checks the
    /// condition of a `no_unwind when` claim of this one at the call, so the claim counts as
    /// unconditional for it (and only for it; its verdict is not kept for other uses)
    when_checked: Option<Instance<'tcx>>,
    /// the trait methods that code which relies on no unwinding calls through a `dyn` value
    /// (second: in an atomic context), where this crate looks at them
    virtual_relied: HashSet<(DefId, bool)>,
    /// Set while the code of a generic function is read with its own type parameters as the
    /// arguments (the identity instance of `check_drops`): the environment of that function.
    /// What depends on a parameter is the part that the instances differ in, and is left out:
    /// a type parameter (and a projection of one) has no drop glue, holds no type of the user,
    /// runs no code and is inert, which is the most favourable type for every question that
    /// this pass asks about a type (more of any of these only gives more findings). A call
    /// whose callee cannot be selected without the parameter is not seen. So what is found
    /// here is found in every instance (see `check_drops`; an array with a const parameter as its
    /// length counts as holding its elements, also for the length 0). A type, a call or a followed
    /// instance that does not mention a parameter is read as in any instance, in the fully
    /// monomorphized environment (`follow`, `glue_problems`, `resolve`), so its verdict is the
    /// one that every instance has.
    env: Option<TypingEnv<'tcx>>,
    /// the verdicts of `follow` for instances whose arguments mention a parameter (they hold for
    /// the function whose parameters they are, `env`; second: in the mode for std `Drop` code)
    param_clean:
        HashMap<(Instance<'tcx>, bool, bool, Option<TypingEnv<'tcx>>), Vec<Instance<'tcx>>>,
    param_bad:
        HashMap<(Instance<'tcx>, bool, bool, Option<TypingEnv<'tcx>>), (String, Vec<String>)>,
    /// The vtable methods that a verified generic function's own instance makes from a type that
    /// mentions a parameter (`param_vtable_entries`), by the trait method that a call through
    /// the `dyn` value names: the method of the impl with the parameters as they are, and the
    /// environment of the function that makes it (the only one in which it is read)
    param_vtable: HashMap<DefId, Vec<(Instance<'tcx>, TypingEnv<'tcx>)>>,
    /// The trait methods whose vtables this crate's reading could not list (the key; the value
    /// says where): a constant that depends on a parameter and may hold a `dyn` value of the
    /// trait. A call of one through a `dyn` value where Verus relies on no unwinding fails closed.
    unread: HashMap<DefId, String>,
    /// The same for every trait method: the walk of a generic function stopped at its limit, or
    /// a constant may hold a `dyn` value of a trait that its type does not name
    unread_all: Option<String>,
}

/// What a followed function does: the problem in its own code, and the instances it calls
#[derive(Default)]
struct Scan<'tcx> {
    problem: Option<String>,
    calls: Vec<Instance<'tcx>>,
    /// the function is one that Verus verifies (its code is checked as an instance of its own)
    verified: bool,
    /// the code that was read is covered by a `no_unwind` claim (see `covered` in `scan`)
    covered: bool,
    /// the callees in `calls` that the code names itself (every call of them, not through a
    /// `dyn` value or a trait method that the caller's type decides)
    direct: HashSet<Instance<'tcx>>,
    /// callees that are read in another function's environment (the vtable methods that a
    /// generic function makes from a type that mentions its parameter, `Cx::param_vtable`)
    env_calls: Vec<(Instance<'tcx>, TypingEnv<'tcx>)>,
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// The environment in which types are normalized and instances are resolved
    fn tenv(&self) -> TypingEnv<'tcx> {
        self.env.unwrap_or_else(TypingEnv::fully_monomorphized)
    }

    fn lenient(&self) -> bool {
        self.env.is_some()
    }

    /// Whether the verdict about `inst` depends on the parameters that `env` is the environment of
    fn is_param_inst(&self, inst: Instance<'tcx>) -> bool {
        self.lenient() && rustc_middle::ty::TypeVisitableExt::has_param(&inst.args)
    }

    fn known_bad(&self, inst: Instance<'tcx>, atomic: bool) -> Option<(String, Vec<String>)> {
        if self.is_param_inst(inst) {
            self.param_bad.get(&(inst, atomic, self.in_drop, self.env)).cloned()
        } else {
            self.bad.get(&(inst, atomic)).cloned()
        }
    }

    fn known_clean(&self, inst: Instance<'tcx>, atomic: bool) -> Option<Vec<Instance<'tcx>>> {
        if self.is_param_inst(inst) {
            self.param_clean.get(&(inst, atomic, self.in_drop, self.env)).cloned()
        } else {
            self.clean.get(&(inst, atomic)).cloned()
        }
    }

    /// `keep_bad` in the environment `env`
    fn keep_bad_at(
        &mut self,
        env: Option<TypingEnv<'tcx>>,
        inst: Instance<'tcx>,
        atomic: bool,
        p: (String, Vec<String>),
    ) {
        let saved = std::mem::replace(&mut self.env, env);
        self.keep_bad(inst, atomic, p);
        self.env = saved;
    }

    /// `keep_clean` in the environment `env`
    fn keep_clean_at(
        &mut self,
        env: Option<TypingEnv<'tcx>>,
        inst: Instance<'tcx>,
        atomic: bool,
        r: Vec<Instance<'tcx>>,
    ) {
        let saved = std::mem::replace(&mut self.env, env);
        self.keep_clean(inst, atomic, r);
        self.env = saved;
    }

    fn keep_bad(&mut self, inst: Instance<'tcx>, atomic: bool, p: (String, Vec<String>)) {
        if self.is_param_inst(inst) {
            self.param_bad.insert((inst, atomic, self.in_drop, self.env), p);
        } else {
            self.bad.insert((inst, atomic), p);
        }
    }

    fn keep_clean(&mut self, inst: Instance<'tcx>, atomic: bool, r: Vec<Instance<'tcx>>) {
        if self.is_param_inst(inst) {
            self.param_clean.insert((inst, atomic, self.in_drop, self.env), r);
        } else {
            self.clean.insert((inst, atomic), r);
        }
    }

    /// Problems with running the drop glue of `ty` where no unwinding (and, if `atomic`, one atomic
    /// step) is needed
    fn glue_problems(&mut self, ty: Ty<'tcx>, atomic: bool) -> Vec<GlueProblem<'tcx>> {
        // (a type that does not mention a parameter is walked as in any instance: see `env`)
        let saved = self.env;
        if !rustc_middle::ty::TypeVisitableExt::has_param(&ty) {
            self.env = None;
        }
        let r = self.glue_problems_in_env(ty, atomic);
        self.env = saved;
        r
    }

    fn glue_problems_in_env(&mut self, ty: Ty<'tcx>, atomic: bool) -> Vec<GlueProblem<'tcx>> {
        let tcx = self.tcx;
        let mut glue = vec![];
        drop_glue_of(tcx, self.tenv(), ty, self.lenient(), &mut HashSet::new(), &mut glue);
        let mut out = vec![];
        for g in glue {
            match g {
                DropGlue::Impl(dty, drop_fn) => {
                    if atomic {
                        // whatever the impl does, running it is a step of its own
                        out.push(GlueProblem::Atomic(dty));
                    } else if !drop_fn.is_local() {
                        // (an impl of a crate that Verus built and does not know: it may unwind;
                        // impls of other crates, std's and a dependency's, are trusted, except
                        // that the code of a std impl is followed where its type arguments hold
                        // a type of the user: it may call the user's methods, as `BufWriter`
                        // calls `write`)
                        if path_of(tcx, self.verus_items, drop_fn)
                            .is_some_and(|p| self.table.is_unverified_drop(&p))
                        {
                            out.push(GlueProblem::Unverified(dty));
                        } else if in_std(tcx, drop_fn)
                            && matches!(dty.kind(), TyKind::Adt(_, args)
                                if args.types().any(|t| holds_user_type(tcx, t, self.lenient())))
                        {
                            let TyKind::Adt(_, args) = dty.kind() else { unreachable!() };
                            match Instance::try_resolve(tcx, self.tenv(), drop_fn, args) {
                                Ok(Some(i)) => self.glue_followed.push(i),
                                _ => out.push(GlueProblem::Unknown(dty, atomic)),
                            }
                        } else if let Some(f) = facts_of(tcx, self.verus_items, self.table, drop_fn)
                            .filter(|f| f.verified_exec())
                        {
                            // (a verified impl of another crate: if that crate ran every check,
                            // its code is checked in the instance that this crate lists, which
                            // this drop relies on. If not, nobody checked its code: it is
                            // followed like any function of such a crate, where verified code
                            // relies on it)
                            let verified = is_verified(drop_fn, f);
                            let TyKind::Adt(_, args) = dty.kind() else {
                                out.push(GlueProblem::Unknown(dty, atomic));
                                continue;
                            };
                            match Instance::try_resolve(tcx, self.tenv(), drop_fn, args) {
                                Ok(Some(i)) if verified => self.glue_reached.push(i),
                                Ok(Some(i)) => self.glue_followed.push(i),
                                _ => out.push(GlueProblem::Unknown(dty, atomic)),
                            }
                        } else {
                            self.trusted.insert(format!("{dty}"));
                        }
                    } else if facts_of(tcx, self.verus_items, self.table, drop_fn).is_none() {
                        out.push(GlueProblem::Unverified(dty));
                    } else if let TyKind::Adt(_, args) = dty.kind() {
                        // a verified `Drop` impl: its code is checked in its instance, which
                        // this drop relies on
                        match Instance::try_resolve(tcx, self.tenv(), drop_fn, args) {
                            Ok(Some(i)) => self.glue_reached.push(i),
                            _ => out.push(GlueProblem::Unknown(dty, atomic)),
                        }
                    }
                }
                DropGlue::Unknown(uty) => out.push(GlueProblem::Unknown(uty, atomic)),
            }
        }
        out
    }

    /// `glue_problems`, and the code of the std `Drop` impls that run the user's methods, followed
    /// (for a drop in code that relies on no unwinding). The verified instances that it reaches
    /// are added to `glue_reached`.
    fn glue_problems_deep(&mut self, ty: Ty<'tcx>, atomic: bool) -> Vec<GlueProblem<'tcx>> {
        let mut out = self.glue_problems(ty, atomic);
        for i in std::mem::take(&mut self.glue_followed) {
            // (the code of a std impl is read in the mode for std `Drop` code; that of an
            // impl of another crate, like any function of that crate)
            let std_impl = in_std(self.tcx, i.def_id());
            if std_impl {
                self.in_drop = true;
                std::mem::swap(&mut self.clean, &mut self.clean_drop);
                std::mem::swap(&mut self.bad, &mut self.bad_drop);
            }
            let r = self.follow(i, atomic);
            if std_impl {
                std::mem::swap(&mut self.clean, &mut self.clean_drop);
                std::mem::swap(&mut self.bad, &mut self.bad_drop);
                self.in_drop = false;
            }
            match r {
                Ok(reached) => self.glue_reached.extend(reached),
                Err((what, chain)) => out.push(GlueProblem::Std(ty, what, chain)),
            }
        }
        out
    }

    /// Whether a value of `ty` cannot be, or hold, a value that has a `Drop` impl that this pass
    /// distrusts (see `GlueProblem`), and cannot run code that its holder did not write: scalars,
    /// `str`, references, pointers, slices, arrays, tuples and datatypes of such types, whose own
    /// drop glue has no problem. A type parameter, a `dyn` type, a function or closure type, an
    /// opaque type, a foreign type or a type that cannot be normalized is not inert.
    fn inert(&mut self, ty: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        if !seen.insert(ty) {
            return true;
        }
        let tcx = self.tcx;
        match ty.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never => true,
            TyKind::Param(_) => self.lenient(),
            TyKind::Alias(..) if self.lenient() && is_param_projection(ty) => true,
            TyKind::Ref(_, t, _)
            | TyKind::RawPtr(t, _)
            | TyKind::Slice(t)
            | TyKind::Array(t, _)
            | TyKind::Pat(t, _) => self.inert(*t, seen),
            TyKind::Tuple(ts) => ts.iter().all(|t| self.inert(t, seen)),
            TyKind::Adt(adt, args) => {
                let mark = (self.glue_reached.len(), self.glue_followed.len());
                let clean = self.glue_problems(ty, self.inert_atomic).is_empty()
                    && mark.1 == self.glue_followed.len();
                self.glue_reached.truncate(mark.0);
                self.glue_followed.truncate(mark.1);
                clean
                    && args.types().all(|t| self.inert(t, seen))
                    && adt.all_fields().all(|f| {
                        match tcx.try_normalize_erasing_regions(self.tenv(), f.ty(tcx, args)) {
                            Ok(t) => self.inert(t, seen),
                            Err(_) => false,
                        }
                    })
            }
            _ => false,
        }
    }

    /// Whether the function instance `inst` cannot be given a value that has a distrusted `Drop`
    /// impl, nor code to run: its type arguments and the types of its parameters and result are
    /// all inert. Such a function that Verus does not verify keeps what its specification says
    /// about unwinding (it is trusted, as on main): the only values that it can drop are ones
    /// that its own code made, from types that the author of the specification knew, and
    /// following its body would check the author's code, not what the caller gave it.
    fn gets_nothing_from_caller(&mut self, inst: Instance<'tcx>, atomic: bool) -> bool {
        self.inert_atomic = atomic;
        let r = self.gets_nothing_inner(inst);
        self.inert_atomic = false;
        r
    }

    /// Whether a type argument or a type in the signature of `inst` is, or holds, a type that is
    /// not std's (`holds_user_type`)
    fn holds_user_type_in(&self, inst: Instance<'tcx>) -> bool {
        let tcx = self.tcx;
        if inst.args.types().any(|t| holds_user_type(tcx, t, self.lenient())) {
            return true;
        }
        let sig = tcx.instantiate_bound_regions_with_erased(
            tcx.fn_sig(inst.def_id()).instantiate(tcx, inst.args).skip_norm_wip(),
        );
        match tcx.try_normalize_erasing_regions(self.tenv(), Unnormalized::new_wip(sig)) {
            Ok(sig) => {
                sig.inputs_and_output.iter().any(|t| holds_user_type(tcx, t, self.lenient()))
            }
            Err(_) => true,
        }
    }

    /// Whether `inst`, a function of `core`, `alloc` or `std`, is given a type that can run code
    /// of the user (`may_run_user_code`) for a type parameter that it can call code of through
    /// its bounds (`params_with_code`, which counts the parameters of the trait of a trait
    /// method, `Self` and the trait's own arguments, as `<u8 as Into<W>>::into` has `W`): code
    /// that the caller's types decide, which std's signature does not cover. A parameter that
    /// has only bounds without methods (`Sized`, `Send`, a user's marker trait) is not such a
    /// parameter.
    ///
    /// Complete for the code of the user that std can select: std code cannot name a trait of
    /// the user's, so an impl that it selects and that the user wrote is an impl of a trait of
    /// std (or of another library) for a type, and by the orphan rules its trait reference
    /// names a type of the user's, a closure, or a fundamental wrapper of one (`&W`, `&mut W`,
    /// `Box<W>`, `Pin<W>`), or has a user's `dyn` trait. The instance gets every type of that
    /// trait reference, `Self` and the trait's arguments, as generic arguments of the callee
    /// or as arguments of the caller's bound on it (the whole trait reference is in the
    /// predicates of `params_with_code`), and an associated type that a user impl sets is
    /// normalized to its value, a type that is again in the arguments. A `dyn` of std's trait
    /// can hide a type of the user's (the unsizing coercion happens in the user's code), so
    /// every `dyn` type counts.
    fn user_type_gets_code(&self, inst: Instance<'tcx>) -> bool {
        let tcx = self.tcx;
        let with_code = params_with_code(tcx, inst.def_id());
        inst.args.iter().enumerate().any(|(i, a)| {
            a.as_type().is_some_and(|t| may_run_user_code(tcx, t, self.lenient()))
                && with_code.contains(&(i as u32))
        })
    }

    fn gets_nothing_inner(&mut self, inst: Instance<'tcx>) -> bool {
        let tcx = self.tcx;
        let def = inst.def_id();
        let mut seen = HashSet::new();
        if !inst.args.types().all(|t| self.inert(t, &mut seen)) {
            return false;
        }
        let sig = tcx.instantiate_bound_regions_with_erased(
            tcx.fn_sig(def).instantiate(tcx, inst.args).skip_norm_wip(),
        );
        match tcx.try_normalize_erasing_regions(self.tenv(), Unnormalized::new_wip(sig)) {
            Ok(sig) => sig.inputs_and_output.iter().all(|t| self.inert(t, &mut seen)),
            Err(_) => false,
        }
    }

    /// The body of `generic` (the MIR of `inst`) with the arguments of `inst`. `None`: it cannot
    /// be normalized, which is possible only where the arguments mention a type parameter (see
    /// `env`): the code is not seen.
    fn instantiate(&self, inst: Instance<'tcx>, generic: &Body<'tcx>) -> Option<Body<'tcx>> {
        let tcx = self.tcx;
        if self.is_param_inst(inst) {
            inst.try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                self.tenv(),
                EarlyBinder::bind(tcx, generic.clone()),
            )
            .ok()
        } else {
            Some(inst.instantiate_mir_and_normalize_erasing_regions(
                tcx,
                self.tenv(),
                EarlyBinder::bind(tcx, generic.clone()),
            ))
        }
    }

    /// The instance that the call terminator's function operand runs. `Ok(None)`: the callee
    /// cannot be selected without a type parameter (see `env`): the call is not seen.
    fn resolve(
        &self,
        body: &Body<'tcx>,
        func: &Operand<'tcx>,
    ) -> Result<Option<Instance<'tcx>>, String> {
        let tcx = self.tcx;
        match func.ty(body, tcx).kind() {
            TyKind::FnDef(d, args) => {
                if !matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn) {
                    // (a constructor: no code)
                    return Ok(Some(Instance::new_raw(*d, tcx.mk_args(&[]))));
                }
                let args = tcx.erase_and_anonymize_regions(args.skip_binder());
                // (arguments that do not mention a parameter are resolved as in any instance)
                let env = if rustc_middle::ty::TypeVisitableExt::has_param(&args) {
                    self.tenv()
                } else {
                    TypingEnv::fully_monomorphized()
                };
                match Instance::try_resolve(tcx, env, *d, args) {
                    Ok(Some(i)) => Ok(Some(i)),
                    _ if self.lenient() && rustc_middle::ty::TypeVisitableExt::has_param(&args) => {
                        // (`try_resolve` leaves a call through `dyn` whose trait arguments mention a
                        // parameter unresolved, but the call is a call through the vtable)
                        Ok(virtual_call(tcx, *d, args))
                    }
                    _ => {
                        Err(format!("`{}` cannot be resolved to a function", tcx.def_path_str(*d)))
                    }
                }
            }
            TyKind::FnPtr(..) => Err("a call through a function pointer".to_string()),
            _ => Err("a call that is not of a function".to_string()),
        }
    }

    /// The code of `inst`, a function that Verus does not verify
    ///
    /// `covered_by_parent`: the body that names `inst` is covered by a `no_unwind` claim (the claim
    /// of the trusted function whose code it is, or of the function that names that one, and so
    /// on), and names `inst` itself. A trusted function's claim says that what its own code does
    /// does not unwind, so a plain callee that this code names is covered by it. A callee that the
    /// code reaches through a value of its caller (a `dyn` vtable entry, a trait method resolved
    /// with the caller's type) is not the author's code and is covered only by its own claim.
    /// Not used in an atomic walk, where only the callee's own claim counts.
    /// `when_checked`: Verus checks the condition of a `no_unwind when` claim of `inst` (it is
    /// the callee of a call in verified code).
    fn scan(
        &mut self,
        inst: Instance<'tcx>,
        atomic: bool,
        covered_by_parent: bool,
        when_checked: bool,
    ) -> Scan<'tcx> {
        let tcx = self.tcx;
        let none = Scan::default();
        let mir_of = |inst: Instance<'tcx>| crate::mono_items::instance_mir(tcx, inst);
        let problem = |p: String| Scan { problem: Some(p), ..Scan::default() };
        match inst.def {
            InstanceKind::Item(def) => {
                if matches!(tcx.def_kind(def), DefKind::Ctor(..)) {
                    return none;
                }
                if tcx.intrinsic(def).is_some() {
                    return match intrinsic_problem(tcx, inst, self.lenient()) {
                        Some(p) => problem(p),
                        None => none,
                    };
                }
                if !is_fn_like(tcx, def) {
                    return none;
                }
                // a closure is followed also if the function around it is verified: Verus does
                // not check its body against the place that calls it
                if !tcx.is_closure_like(def) {
                    if let Some(f) = facts_of(tcx, self.verus_items, self.table, def) {
                        if !f.exec {
                            // ghost code does not run
                            return none;
                        }
                        if is_verified(def, f) {
                            // a verified function is an instance of its own
                            return Scan { verified: true, ..Scan::default() };
                        }
                    }
                }
                // the code of a std `Drop` impl runs the user's methods, which nothing checks
                // against what the drop needs, unless a specification says that they do not
                // unwind (a verified function was returned above)
                if self.in_drop
                    && !in_std(tcx, def)
                    && !facts_of(tcx, self.verus_items, self.table, def)
                        .is_some_and(|f| f.no_unwind == NoUnwindFact::NoUnwind)
                {
                    return problem(format!(
                        "runs `{}`, which Verus does not verify and which may unwind",
                        tcx.def_path_str(def)
                    ));
                }
                // (in an atomic context, running any `Drop` impl is a step of its own: such a callee
                // is trusted only if its specification says that it is atomic, which is the
                // author's claim about the drops of the values that its own code makes)
                let facts = facts_of(tcx, self.verus_items, self.table, def);
                let spec_atomic = facts.is_some_and(|f| f.atomic);
                // (the same for unwinding, outside an atomic context: the trust is in the claim
                // `no_unwind` of the specification. A function of `core`, `alloc` or `std` is
                // trusted by the argument of its signature alone, as before: nothing in it can
                // carry a value of a user's type that has an unverified `Drop` impl, and what
                // std's own code does is not checked here)
                // (`no_unwind when e` is a claim only where the condition is checked: at the
                // call in verified code. Elsewhere nothing checks it, and the claim of the
                // enclosing body covers the callee or the callee is read)
                let own_claim = facts.is_some_and(|f| match f.no_unwind {
                    NoUnwindFact::MayUnwind => false,
                    NoUnwindFact::NoUnwind => true,
                    NoUnwindFact::NoUnwindWhen => when_checked,
                });
                let trusted_claim = if atomic {
                    spec_atomic
                } else {
                    own_claim || in_std(tcx, def) || covered_by_parent
                };
                let covered = !atomic && (own_claim || covered_by_parent);
                // (in the code of a std `Drop` impl a user's type is not inert even if it has no
                // `Drop` impl: std's code may call its trait impls, as `PeekMut`'s does `Ord::cmp`,
                // and no specification author made a claim about those calls: such a callee is
                // followed)
                if trusted_claim
                    && !tcx.is_closure_like(def)
                    && !(self.in_drop && self.holds_user_type_in(inst))
                    // (a function that is not from std and has a type argument is read: the
                    // code that its bounds select is decided by the arguments, so the claim,
                    // which is about the author's code, cannot stand for it. A function of
                    // std is read if it is given a type of the user's, or a `dyn`, for a
                    // parameter that its bounds let it call code of)
                    && if in_std(tcx, def) {
                        !self.user_type_gets_code(inst)
                    } else {
                        inst.args.types().next().is_none()
                    }
                    && self.gets_nothing_from_caller(inst, atomic)
                {
                    return none;
                }
                match mir_of(inst) {
                    Ok(generic) => {
                        let Some(body) = self.instantiate(inst, generic) else { return none };
                        let mut sc = self.scan_body(&body, Some(generic), atomic);
                        sc.covered = covered;
                        sc
                    }
                    Err(crate::mono_items::NoMir::MissingMir)
                        if std_signature_is_closed(tcx, def) =>
                    {
                        none
                    }
                    Err(r) => problem(format!(
                        "the code of `{}` is not available (its MIR is {})",
                        tcx.def_path_str(def),
                        r.describe()
                    )),
                }
            }
            InstanceKind::Intrinsic(_) => match intrinsic_problem(tcx, inst, self.lenient()) {
                Some(p) => problem(p),
                None => none,
            },
            // (an LLVM intrinsic is a machine operation: it cannot run code of the user)
            InstanceKind::LlvmIntrinsic(_) => none,
            InstanceKind::Shim(ShimKind::DropGlue(_, Some(ty))) => {
                match self.glue_problems(ty, atomic).into_iter().next() {
                    Some(p) => problem(p.in_callee()),
                    None => none,
                }
            }
            InstanceKind::Shim(ShimKind::DropGlue(_, None)) => none,
            InstanceKind::Virtual(m, _) => {
                let tr = tcx.trait_of_assoc(m);
                if tr.is_some_and(|t| tcx.fn_trait_kind_from_def_id(t).is_some()) {
                    return problem("a call of a closure through a `dyn Fn*` object".to_string());
                }
                self.virtual_relied.insert((m, atomic));
                // The `dyn` value may have been made in a crate that this crate imports: that
                // crate's drop check says which of its vtable methods a call may not rely on
                let dynf = self.table.dyn_facts();
                if !dynf.complete {
                    return problem(
                        "calls a method through a `dyn` value, which an imported crate may have made; the drop check did not run on that crate (or on a crate that it imported), or could not read all of it, so its vtables are not known"
                            .to_string(),
                    );
                }
                if let Some(why) = self.unread_all.as_ref().or_else(|| self.unread.get(&m)) {
                    return problem(format!(
                        "calls `{}` through a `dyn` value, which {why} may have made; the drop check could not read it, so its vtables are not known",
                        tcx.def_path_str(m)
                    ));
                }
                match path_of(tcx, self.verus_items, m) {
                    Some(k) => {
                        if dynf.unknown.contains(&k) {
                            return problem(format!(
                                "calls `{}` through a `dyn` value, which an imported crate may have made; the drop check of that crate (or of a crate that it imported) could not read a constant that may hold one, so its vtables are not known",
                                tcx.def_path_str(m)
                            ));
                        }
                        if let Some(p) = dynf
                            .problems
                            .iter()
                            .find(|p| p.trait_method == k && (atomic || !p.atomic_only))
                        {
                            return problem(format!(
                                "calls `{}` through a `dyn` value, which an imported crate may have made, and the method `{}` of a vtable of that crate is not safe here ({})",
                                tcx.def_path_str(m),
                                p.instance,
                                p.problem
                            ));
                        }
                    }
                    None => {
                        return problem(format!(
                            "calls `{}` through a `dyn` value, which an imported crate may have made, and the method has no path that the imported crates' facts can name",
                            tcx.def_path_str(m)
                        ));
                    }
                }
                Scan {
                    calls: self.impls_of.get(&m).cloned().unwrap_or_default(),
                    env_calls: self.param_vtable.get(&m).cloned().unwrap_or_default(),
                    ..Scan::default()
                }
            }
            InstanceKind::Shim(_) => match mir_of(inst) {
                Ok(body) => {
                    let Some(body) = self.instantiate(inst, body) else { return none };
                    self.scan_body(&body, None, atomic)
                }
                Err(r) => problem(format!(
                    "the code of the shim `{inst}` is not available (its MIR is {})",
                    r.describe()
                )),
            },
        }
    }

    /// `generic` is the body before instantiation: a call of a trait method whose arguments
    /// mention a type parameter of the function is resolved with the caller's types, so it is not
    /// named by the code (without `generic`, no call is)
    fn scan_body(
        &mut self,
        body: &Body<'tcx>,
        generic: Option<&Body<'tcx>>,
        atomic: bool,
    ) -> Scan<'tcx> {
        let tcx = self.tcx;
        let mut calls = vec![];
        let mut direct = HashSet::new();
        let mut indirect = HashSet::new();
        let named = |bb: rustc_middle::mir::BasicBlock, func: &Operand<'tcx>| -> bool {
            let Some(g) = generic else { return false };
            let _ = func;
            match g.basic_blocks[bb].terminator().kind {
                TerminatorKind::Call { ref func, .. }
                | TerminatorKind::TailCall { ref func, .. } => match func.ty(g, tcx).kind() {
                    TyKind::FnDef(d, args) => {
                        tcx.trait_of_assoc(*d).is_none()
                            || !args
                                .skip_binder()
                                .iter()
                                .any(|a| rustc_middle::ty::TypeVisitableExt::has_param(&a))
                    }
                    _ => false,
                },
                _ => false,
            }
        };
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if data.is_cleanup {
                continue;
            }
            match &data.terminator().kind {
                TerminatorKind::Drop { place, .. } => {
                    let ty = place.ty(body, tcx).ty;
                    if let Some(p) = self.glue_problems(ty, atomic).into_iter().next() {
                        return Scan { problem: Some(p.in_callee()), calls, ..Scan::default() };
                    }
                }
                TerminatorKind::Call { func, target, .. } => match self.resolve(body, func) {
                    Ok(None) => {}
                    Ok(Some(i)) => {
                        // (a call that does not return, to the code that panics, is not a drop;
                        // what a callee that Verus calls `no_unwind` does when it panics is
                        // what its specification says)
                        let diverges_in_std = target.is_none() && in_std(tcx, i.def_id());
                        if !diverges_in_std {
                            calls.push(i);
                            if named(bb, func) {
                                direct.insert(i);
                            } else {
                                indirect.insert(i);
                            }
                        }
                    }
                    Err(e) => return Scan { problem: Some(e), calls, ..Scan::default() },
                },
                TerminatorKind::TailCall { func, .. } => match self.resolve(body, func) {
                    Ok(None) => {}
                    Ok(Some(i)) => {
                        calls.push(i);
                        if named(bb, func) {
                            direct.insert(i);
                        } else {
                            indirect.insert(i);
                        }
                    }
                    Err(e) => return Scan { problem: Some(e), calls, ..Scan::default() },
                },
                _ => {}
            }
        }
        direct.retain(|i| !indirect.contains(i));
        Scan { calls, direct, ..Scan::default() }
    }

    /// `follow` for an impl method that a call through a `dyn` value of another crate may reach
    /// (an entry of `relied`, or an impl method whose problem is exported). In one crate the
    /// impl method is a callee of the code that makes the `dyn` call (the root is that code),
    /// where a verified function must be `no_unwind` (atomic) itself, as nothing checks it
    /// against the place that relies on it; the same holds for it here.
    fn follow_impl(
        &mut self,
        root: Instance<'tcx>,
        atomic: bool,
    ) -> Result<Vec<Instance<'tcx>>, (String, Vec<String>)> {
        let tcx = self.tcx;
        let def = root.def_id();
        if matches!(root.def, InstanceKind::Item(_))
            && !tcx.is_closure_like(def)
            && facts_of(tcx, self.verus_items, self.table, def)
                .is_some_and(|f| f.exec && is_verified(def, f))
        {
            let r = reliance_of(tcx, self.verus_items, self.table, def).unwrap_or_default();
            if !(if atomic { r.atomic } else { r.no_unwind }) {
                let what = if atomic {
                    "calls a verified function that is not atomic".to_string()
                } else {
                    "calls a verified function that may unwind".to_string()
                };
                return Err((what, vec![format!("{root}")]));
            }
        }
        self.follow(root, atomic)
    }

    /// `follow_impl` for an impl method that the identity instance of a generic function lists
    /// in a vtable (`param_vtable`), read in the environment of that function
    fn follow_impl_in(
        &mut self,
        env: Option<TypingEnv<'tcx>>,
        root: Instance<'tcx>,
        atomic: bool,
    ) -> Result<Vec<Instance<'tcx>>, (String, Vec<String>)> {
        let saved = std::mem::replace(&mut self.env, env);
        let r = self.follow_impl(root, atomic);
        self.env = saved;
        r
    }

    /// The impl methods of a trait method that the crate lists: those of the instances, and the
    /// ones that generic functions list with their parameters as they are (with their environment)
    fn impls_with_env(&self, m: DefId) -> Vec<(Instance<'tcx>, Option<TypingEnv<'tcx>>)> {
        let mut v: Vec<_> =
            self.impls_of.get(&m).into_iter().flatten().map(|i| (*i, None)).collect();
        v.extend(self.param_vtable.get(&m).into_iter().flatten().map(|(i, e)| (*i, Some(*e))));
        v
    }

    /// Whether the claim of `inst` is `no_unwind when e`
    fn has_when_claim(&self, inst: Instance<'tcx>) -> bool {
        facts_of(self.tcx, self.verus_items, self.table, inst.def_id())
            .is_some_and(|f| f.no_unwind == NoUnwindFact::NoUnwindWhen)
    }

    /// `follow` for the callee of a call in verified code, where Verus checks the condition of a
    /// `no_unwind when` claim of the callee
    fn follow_checked(
        &mut self,
        root: Instance<'tcx>,
        atomic: bool,
    ) -> Result<Vec<Instance<'tcx>>, (String, Vec<String>)> {
        self.when_checked = Some(root);
        self.follow(root, atomic)
    }

    /// Why running the code of `root` (the callee of a call in a verified function, where Verus
    /// relies on no unwinding) may drop a value whose `Drop` impl unwinds (or, if `atomic`, runs
    /// a `Drop` impl at all), through the functions that it calls, to any depth. `Ok` gives the
    /// verified functions that the code calls (`root` itself, if it is verified): their own code
    /// is checked in their instances, which the call relies on.
    fn follow(
        &mut self,
        root: Instance<'tcx>,
        atomic: bool,
    ) -> Result<Vec<Instance<'tcx>>, (String, Vec<String>)> {
        // (an instance that does not mention a parameter, and everything that it reaches, is
        // read as in any instance, not in the environment of a generic function: see `env`)
        let saved = self.env;
        if !self.is_param_inst(root) {
            self.env = None;
        }
        let r = self.follow_in_env(root, atomic);
        self.env = saved;
        r
    }

    fn follow_in_env(
        &mut self,
        root: Instance<'tcx>,
        atomic: bool,
    ) -> Result<Vec<Instance<'tcx>>, (String, Vec<String>)> {
        // (a verdict that rests on the condition of a `when` claim is kept for this call only;
        // the condition changes what `scan` does only for a callee whose claim is `when`, so a
        // verdict about any other root is the same as without the condition and is kept)
        let root_env = self.env;
        let when_root = self.when_checked.take() == Some(root);
        let when_claim = when_root && self.has_when_claim(root);
        // (a call of a trait method through `dyn`: Verus checks the condition of the trait
        // method for every implementation, so the claim of each vtable entry is checked too)
        let virtual_when = when_claim && matches!(root.def, InstanceKind::Virtual(..));
        let cache = !when_claim;
        if cache {
            if let Some(p) = self.known_bad(root, atomic) {
                return Err(p);
            }
            if let Some(r) = self.known_clean(root, atomic) {
                return Ok(r);
            }
        }
        let tcx = self.tcx;
        // breadth first, each instance once; the parent gives the chain of calls
        let mut nodes: Vec<(Instance<'tcx>, Option<usize>)> = vec![(root, None)];
        // (whether the body that names the node covers it: see `scan`; a root is named by
        // verified code or through a `dyn` value, so it is covered only by its own claim)
        let mut node_covered: Vec<bool> = vec![false];
        // (the environment of each node: that of the root, except for the vtable methods that a
        // generic function makes from a type that mentions its parameter, and what they call)
        let mut node_env: Vec<Option<TypingEnv<'tcx>>> = vec![root_env];
        let mut index: HashSet<(Instance<'tcx>, bool, Option<TypingEnv<'tcx>>)> =
            HashSet::from([(root, false, root_env)]);
        let mut reached: Vec<Instance<'tcx>> = vec![];
        let chain = |nodes: &Vec<(Instance<'tcx>, Option<usize>)>, mut i: usize| {
            let mut names = vec![];
            loop {
                names.push(format!("{}", nodes[i].0));
                match nodes[i].1 {
                    Some(p) => i = p,
                    None => break,
                }
            }
            names.reverse();
            names
        };
        let mut i = 0;
        while i < nodes.len() {
            if nodes.len() > MAX_FOLLOWED {
                let p = ("is in a chain of calls that is too long to follow".to_string(), vec![]);
                if cache {
                    self.keep_bad_at(root_env, root, atomic, p.clone());
                }
                return Err(p);
            }
            let inst = nodes[i].0;
            self.env = node_env[i];
            self.followed += 1;
            let entry_of_when = virtual_when && nodes[i].1 == Some(0);
            let mut scan =
                self.scan(inst, atomic, node_covered[i], (i == 0 && when_claim) || entry_of_when);
            reached.append(&mut self.glue_reached);
            for g in &self.glue_followed {
                scan.direct.remove(g);
            }
            scan.calls.append(&mut self.glue_followed);
            if let Some(what) = scan.problem {
                let p = (what, chain(&nodes, i));
                if cache {
                    self.keep_bad_at(root_env, root, atomic, p.clone());
                }
                return Err(p);
            }
            if scan.verified {
                // Verus checked the call of `root` from verified code against the callee's
                // specification; a verified function that code Verus does not check calls has
                // no such check: it must be `no_unwind` (atomic) itself
                if i > 0 {
                    let r = reliance_of(tcx, self.verus_items, self.table, inst.def_id())
                        .unwrap_or_default();
                    if !(if atomic { r.atomic } else { r.no_unwind }) {
                        let what = if atomic {
                            "calls a verified function that is not atomic".to_string()
                        } else {
                            "calls a verified function that may unwind".to_string()
                        };
                        let p = (what, chain(&nodes, i));
                        if cache {
                            self.keep_bad_at(root_env, root, atomic, p.clone());
                        }
                        return Err(p);
                    }
                }
                reached.push(inst);
            }
            let body_covered = scan.covered;
            let here = node_env[i];
            let calls: Vec<(Instance<'tcx>, Option<TypingEnv<'tcx>>)> = scan
                .calls
                .into_iter()
                .map(|c| (c, here))
                .chain(scan.env_calls.into_iter().map(|(c, e)| (c, Some(e))))
                .collect();
            for (c, c_env) in calls {
                self.env = c_env;
                // (a callee that the code names in a covered body is covered; a verdict of a
                // root, which no claim covers, does not hold for it)
                let c_covered = body_covered && scan.direct.contains(&c);
                // (a verdict that was stored for `c` does not count the condition of its claim)
                let c_when = i == 0 && virtual_when && self.has_when_claim(c);
                if !c_covered && !c_when {
                    if let Some((what, rest)) = self.known_bad(c, atomic) {
                        let mut names = chain(&nodes, i);
                        names.extend(rest.iter().cloned());
                        let p = (what, names);
                        if cache {
                            self.keep_bad_at(root_env, root, atomic, p.clone());
                        }
                        return Err(p);
                    }
                }
                if index.contains(&(c, c_covered, c_env)) {
                    continue;
                }
                if let Some(r) = self.known_clean(c, atomic) {
                    // (a verified callee reached through it must be `no_unwind`: checked when
                    // it was followed as a root, where it was not the root itself)
                    if !r.contains(&c) {
                        reached.extend(r.iter().copied());
                        index.insert((c, c_covered, c_env));
                        continue;
                    }
                }
                // (a chain that reaches a function again with a type that grows, or that is too
                // long, has endless instances, which this check cannot follow: see `grows`)
                if self.is_param_inst(c) {
                    let (mut depth, mut grew, mut p) = (0, false, Some(i));
                    while let Some(k) = p {
                        depth += (nodes[k].0.def_id() == c.def_id()) as usize;
                        grew |= grows(c, nodes[k].0);
                        p = nodes[k].1;
                    }
                    if grew || depth > MAX_DEPTH {
                        let mut names = chain(&nodes, i);
                        names.push(format!("{c}"));
                        let p = (
                            format!(
                                "calls itself, directly or through other functions, with types that hold those of an earlier call and more (`{}` has endless instances): the drop check cannot follow the recursion",
                                tcx.def_path_str(c.def_id())
                            ),
                            names,
                        );
                        if cache {
                            self.keep_bad_at(root_env, root, atomic, p.clone());
                        }
                        return Err(p);
                    }
                }
                index.insert((c, c_covered, c_env));
                nodes.push((c, Some(i)));
                node_covered.push(c_covered);
                node_env.push(c_env);
            }
            i += 1;
        }
        self.env = root_env;
        reached.sort_by_cached_key(|i| format!("{i}"));
        reached.dedup();
        if cache {
            self.keep_clean_at(root_env, root, atomic, reached.clone());
        }
        Ok(reached)
    }
}

/// Whether `inst`, an instance whose arguments mention a type parameter, is a function that Verus
/// verifies and that is given a type of the user or a `dyn` type (a type that does not depend on
/// the parameters, alone or next to one in an argument): the part that the function's own check
/// does not see
fn mixed_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &VerusItems,
    table: &FunFactsTable,
    inst: Instance<'tcx>,
) -> bool {
    let InstanceKind::Item(d) = inst.def else { return false };
    is_fn_like(tcx, d)
        && inst.args.types().any(|t| may_run_user_code(tcx, t, true))
        && facts_of(tcx, verus_items, table, d).is_some_and(|f| is_verified(d, f))
}

/// The types that an unsizing coercion from `source` to `target` makes a vtable for: the type
/// that is coerced, and the `dyn` type (as rustc's collector finds them, `find_tails_for_unsizing`)
fn unsize_tails<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    source: Ty<'tcx>,
    target: Ty<'tcx>,
    depth: u32,
) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    if depth > 8 {
        return None;
    }
    match (source.kind(), target.kind()) {
        (TyKind::Pat(s, _), TyKind::Pat(t, _)) => unsize_tails(tcx, env, *s, *t, depth + 1),
        (TyKind::Ref(_, s, _), TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _))
        | (TyKind::RawPtr(s, _), TyKind::RawPtr(t, _)) => {
            Some(tcx.struct_lockstep_tails_for_codegen(*s, *t, env))
        }
        _ if source.boxed_ty().is_some() && target.boxed_ty().is_some() => {
            Some(tcx.struct_lockstep_tails_for_codegen(
                source.boxed_ty().unwrap(),
                target.boxed_ty().unwrap(),
                env,
            ))
        }
        (TyKind::Adt(sd, sa), TyKind::Adt(td, ta)) if sd == td && sd.is_struct() => {
            // (the field that the coercion changes is the one whose types differ)
            for f in sd.non_enum_variant().fields.iter() {
                let norm =
                    |t: Unnormalized<'tcx, Ty<'tcx>>| tcx.try_normalize_erasing_regions(env, t);
                let (Ok(sf), Ok(tf)) = (norm(f.ty(tcx, sa)), norm(f.ty(tcx, ta))) else {
                    continue;
                };
                if sf != tf {
                    return unsize_tails(tcx, env, sf, tf, depth + 1);
                }
            }
            None
        }
        _ => None,
    }
}

/// The functions and drop glue that the vtables made in `body` list, for the coercions to `dyn`
/// whose types do not mention a type parameter (the vtable of such a coercion is the same in every
/// instance of the function; rustc's collector lists it for an instance, and nothing lists it for
/// a function that nothing instantiates). Second: for the coercions whose types mention a
/// parameter, the methods of the vtable that resolve without knowing the parameter: the trait
/// method that a call through the `dyn` value names, and the impl method (or default method)
/// with the arguments as they are. The impl is the one that is selected in every instance (the
/// answer depends on what the types do not leave open and on the impls that exist, not on the
/// parameter: `Instance::try_resolve` in the environment of the function gives `None` where it
/// depends on the parameter, as for a call), so its method is in the vtable of every instance that
/// makes the coercion. The drop glue of the vtable of such a type is listed as the `Drop` impls
/// that it runs (`drop_impls_of`), read with the parameter kept: the vtable of a `Box<dyn Any>`
/// made from a `D<U>` runs the `Drop` impl of `D<U>` whoever drops the box.
fn vtable_roots<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    env: TypingEnv<'tcx>,
) -> (Vec<(Instance<'tcx>, Span)>, Vec<(DefId, Instance<'tcx>, Span)>) {
    use rustc_middle::ty::TypeVisitableExt;
    let mut out = vec![];
    let mut param_out = vec![];
    for data in body.basic_blocks.iter() {
        for stmt in data.statements.iter() {
            let StatementKind::Assign(assign) = &stmt.kind else { continue };
            let Rvalue::Cast(
                rustc_middle::mir::CastKind::PointerCoercion(
                    rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                    _,
                ),
                op,
                target,
            ) = &assign.1
            else {
                continue;
            };
            let norm =
                |t: Ty<'tcx>| tcx.try_normalize_erasing_regions(env, Unnormalized::new_wip(t));
            let (Ok(source), Ok(target)) = (norm(op.ty(body, tcx)), norm(*target)) else {
                continue;
            };
            let Some((s, d)) = unsize_tails(tcx, env, source, target, 0) else { continue };
            let TyKind::Dynamic(preds, ..) = d.kind() else { continue };
            if matches!(s.kind(), TyKind::Dynamic(..)) {
                continue;
            }
            let span = stmt.source_info.span;
            let has_param = source.has_param() || target.has_param();
            vtable_listing(tcx, env, s, preds, has_param, span, &mut out, &mut param_out);
        }
    }
    (out, param_out)
}

/// The part of `vtable_roots` for one coercion of the type `s` to the `dyn` type with the
/// predicates `preds`; also used for the vtables that an evaluated constant holds
/// (`used_in_const`). `has_param`: whether the types mention a parameter.
#[allow(clippy::too_many_arguments)]
fn vtable_listing<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    s: Ty<'tcx>,
    preds: &'tcx rustc_middle::ty::List<rustc_middle::ty::PolyExistentialPredicate<'tcx>>,
    has_param: bool,
    span: Span,
    out: &mut Vec<(Instance<'tcx>, Span)>,
    param_out: &mut Vec<(DefId, Instance<'tcx>, Span)>,
) {
    if has_param {
        if matches!(s.kind(), TyKind::Param(..) | TyKind::Alias(..)) {
            return;
        }
        // (the drop glue of the vtable: the `Drop` impls that dropping a value of `s` runs, read
        // with the parameter kept as the drop of a value is; the parts that do not depend on the
        // parameter are listed as such. Also for a `dyn` type that has no principal trait)
        out.extend(drop_impls_of(tcx, env, s).into_iter().map(|i| (i, span)));
        let Some(principal) = preds.principal() else { return };
        let trait_ref = tcx.instantiate_bound_regions_with_erased(principal.with_self_ty(tcx, s));
        let _ = rustc_trait_selection::traits::vtable::prepare_vtable_segments(
            tcx,
            trait_ref,
            |segment| {
                if let rustc_trait_selection::traits::vtable::VtblSegment::TraitOwnEntries {
                    trait_ref,
                    ..
                } = segment
                {
                    for &m in tcx.own_existential_vtable_entries(trait_ref.def_id).iter() {
                        let args =
                            rustc_middle::ty::GenericArgs::for_item(tcx, m, |param, _| match param
                                .kind
                            {
                                rustc_middle::ty::GenericParamDefKind::Lifetime => {
                                    tcx.lifetimes.re_erased.into()
                                }
                                _ => trait_ref.args[param.index as usize],
                            });
                        let Ok(args) =
                            tcx.try_normalize_erasing_regions(env, Unnormalized::new_wip(args))
                        else {
                            continue;
                        };
                        if let Ok(Some(i)) = Instance::try_resolve(tcx, env, m, args)
                            && matches!(i.def, InstanceKind::Item(_))
                        {
                            param_out.push((m, i, span));
                        }
                    }
                }
                std::ops::ControlFlow::<()>::Continue(())
            },
        );
        return;
    }
    if let Some(principal) = preds.principal() {
        let trait_ref = tcx.instantiate_bound_regions_with_erased(principal.with_self_ty(tcx, s));
        for e in tcx.vtable_entries(trait_ref).iter() {
            if let rustc_middle::ty::VtblEntry::Method(i) = e {
                out.push((*i, span));
            }
        }
    }
    if s.needs_drop(tcx, TypingEnv::fully_monomorphized()) {
        out.push((Instance::resolve_drop_glue(tcx, s), span));
    }
}

/// What the code of `inst` makes the program use, as rustc's mono item collector lists it for an
/// instance, read in the environment `env` of a generic function (`Cx::env`): `inst` is that
/// function's own instance, or something that its code reaches. `fixed`: the instances that
/// do not mention a parameter (the same in every instance of the function: the callees that the
/// code names or that MIR inlining put into it, the methods and the drop glue of the vtables of
/// coercions to `dyn` whose types do not mention one, the drop glue of the values that it
/// drops). `callees`: the functions that mention a parameter and that the code names or that
/// the drop of a value runs, where `Instance::try_resolve` selects the function without the
/// parameter (a callee that only the parameter selects is left out). `vtables`: the methods of
/// the vtables of coercions to `dyn` whose types mention a parameter, where the impl is selected
/// without it (see `vtable_roots`).
#[derive(Default)]
struct Used<'tcx> {
    fixed: Vec<(Instance<'tcx>, Span)>,
    callees: Vec<(Instance<'tcx>, Span)>,
    vtables: Vec<(DefId, Instance<'tcx>, Span)>,
    /// the constants that the code uses whose value depends on a parameter and may hold a
    /// `dyn` value (the name, where, the traits that the type names: `None` if it does not name
    /// them): the walk cannot list the vtables that such a value holds. (A function pointer needs
    /// no entry: see `vtable_holder`.)
    unread_consts: Vec<(String, Span, VtableHolder)>,
}

fn used_in_env<'tcx>(tcx: TyCtxt<'tcx>, inst: Instance<'tcx>, env: TypingEnv<'tcx>) -> Used<'tcx> {
    let mut used = Used::default();
    // (these list nothing: an instance that is not a function item, an intrinsic, a function
    // whose MIR is not in its crate's metadata, and a body that cannot be normalized in `env`; a
    // function without MIR has no code to read, as for the compiler's collector)
    match inst.def {
        InstanceKind::Item(def) => {
            if !is_fn_like(tcx, def) || tcx.intrinsic(def).is_some() {
                return used;
            }
        }
        InstanceKind::Shim(ShimKind::DropGlue(_, Some(ty))) => {
            // (the `Drop` impls that dropping a value of the type runs, as for a `drop` terminator)
            add_drop_of(tcx, env, ty, tcx.def_span(inst.def_id()), &mut used);
            return used;
        }
        // (the compiler's code for `Clone` of tuples and closures, for `FnOnce` of a closure
        // that is `Fn` or `FnMut`, and for the `Fn*` traits of function pointers: it calls the
        // same functions in every instance, so it is read like a function)
        _ if walkable_shim(inst) => {}
        _ => return used,
    }
    let Ok(generic) = crate::mono_items::instance_mir(tcx, inst) else { return used };
    let add = add_used;
    // (the callees that MIR inlining put into the function's code)
    for data in generic.source_scopes.iter() {
        let Some((callee, call_span)) = data.inlined else { continue };
        if let Ok(c) = inst.try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            env,
            EarlyBinder::bind(tcx, callee),
        ) {
            add(&mut used, c, call_span);
        }
    }
    let Ok(body) = inst.try_instantiate_mir_and_normalize_erasing_regions(
        tcx,
        env,
        EarlyBinder::bind(tcx, generic.clone()),
    ) else {
        return used;
    };
    list_body(tcx, &body, env, 0, &mut used);
    used
}

/// How deep `list_body` reads the bodies of constants that use constants that cannot be evaluated
const MAX_CONST_DEPTH: usize = 16;

/// The code of a constant that cannot be evaluated in `env` (`TooGeneric`)
enum ConstBody<'tcx> {
    /// the code that computes the value, with the constant's arguments, which `list_body` reads
    /// as it reads the code of a function
    Body(Box<Body<'tcx>>),
    /// an associated constant of a trait whose impl only the parameter selects (`T::C`): left to
    /// the instances, as a call that only the parameter selects is
    OnlyTheParameterSelects,
    /// its MIR is not available or does not normalize
    Unreadable,
}

fn const_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    u: rustc_middle::mir::UnevaluatedConst<'tcx>,
) -> ConstBody<'tcx> {
    match const_body_opt(tcx, env, u) {
        Some(Some(b)) => ConstBody::Body(Box::new(b)),
        Some(None) => ConstBody::OnlyTheParameterSelects,
        None => ConstBody::Unreadable,
    }
}

/// `Some(None)`: the impl of an associated constant of a trait is selected only by the parameter
fn const_body_opt<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    u: rustc_middle::mir::UnevaluatedConst<'tcx>,
) -> Option<Option<Body<'tcx>>> {
    let mut u = u;
    // (an associated constant of a trait is the constant of the impl that is selected, as for
    // the evaluation: the trait's own item has a body only if it has a default)
    if u.promoted.is_none() && tcx.trait_of_assoc(u.def).is_some() {
        match Instance::try_resolve(tcx, env, u.def, u.args) {
            Ok(Some(i)) => {
                u.def = i.def_id();
                u.args = i.args;
            }
            Ok(None) => return Some(None),
            Err(_) => return None,
        }
        if tcx.trait_of_assoc(u.def).is_some() && !tcx.defaultness(u.def).has_value() {
            return Some(None);
        }
    }
    let def = u.def;
    // (the MIR of constants is in the metadata of their crate, with that of their promoted
    // constants; that of a promoted constant of a function, where the function's MIR is)
    let is_const =
        matches!(tcx.def_kind(def), DefKind::Const | DefKind::AssocConst | DefKind::AnonConst);
    let generic = match u.promoted {
        Some(p) => {
            if !def.is_local() && !is_const && !tcx.is_mir_available(def) && !tcx.is_const_fn(def) {
                return None;
            }
            rustc_const_eval_verus::verus::promoted_mir(tcx, def).get(p)?
        }
        None => {
            if !is_const {
                return None;
            }
            rustc_const_eval_verus::verus::mir_for_ctfe(tcx, def)
        }
    };
    tcx.try_instantiate_and_normalize_erasing_regions(
        u.args,
        env,
        EarlyBinder::bind(tcx, generic.clone()),
    )
    .ok()
    .map(Some)
}

/// What the code `body` (instantiated in `env`) makes the program use, as `used_in_env` says.
/// `depth`: how many constants that cannot be evaluated lie between it and the function's code.
fn list_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    env: TypingEnv<'tcx>,
    depth: usize,
    used: &mut Used<'tcx>,
) {
    use rustc_middle::ty::TypeVisitableExt;
    let add = add_used;
    // (the functions that the code names, as a callee, an argument or a function pointer)
    let mut names = FnNames { tcx, body, found: vec![] };
    names.visit_body(body);
    for (d, args, span) in names.found {
        if !matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let args = tcx.erase_and_anonymize_regions(args);
        let Ok(args) = tcx.try_normalize_erasing_regions(env, Unnormalized::new_wip(args)) else {
            continue;
        };
        // (arguments that do not mention a parameter are resolved as in any instance; a call
        // through a `dyn` value, or of an intrinsic, has no function item here)
        let e = if args.has_param() { env } else { TypingEnv::fully_monomorphized() };
        if let Ok(Some(c)) = Instance::try_resolve(tcx, e, d, args)
            && (matches!(c.def, InstanceKind::Item(_)) || walkable_shim(c))
        {
            add(used, c, span);
        }
    }
    // (the closures that the code makes or passes on (an aggregate, also where the closure is
    // only borrowed, `&mut f`; an operand of a closure type): their code is read whoever calls
    // them. A closure that only a callee selected by the parameter, or a specialized impl of
    // `std`, calls is then read too (`.map(|x| ..).collect()`); one that no instance calls adds
    // only what its code uses, as a function that nothing calls does)
    let mut closures = ClosureOperands { tcx, body, found: vec![] };
    closures.visit_body(body);
    for (d, args, span) in closures.found {
        add(used, Instance::new_raw(d, tcx.erase_and_anonymize_regions(args)), span);
    }
    let (roots, param_entries) = vtable_roots(tcx, body, env);
    for (c, span) in roots {
        add(used, c, span);
    }
    for (m, c, span) in param_entries {
        if c.args.has_param() {
            used.vtables.push((m, c, span));
        } else {
            // (the impl does not depend on the parameter: the same in every instance)
            used.fixed.push((c, span));
        }
    }
    // (the vtables and function pointers that the values of the constants that the code uses hold,
    // as rustc's collector lists them from the evaluated constant)
    let mut consts = ConstOperands { body, found: vec![] };
    consts.visit_body(body);
    let mut seen_allocs = HashSet::new();
    for (c, span) in consts.found {
        use rustc_middle::mir::ConstValue;
        use rustc_middle::mir::interpret::Scalar;
        match c.eval(tcx, env, span) {
            Ok(ConstValue::Scalar(Scalar::Ptr(ptr, _))) => {
                alloc_used(tcx, env, ptr.provenance.alloc_id(), span, &mut seen_allocs, used)
            }
            Ok(ConstValue::Indirect { alloc_id, .. } | ConstValue::Slice { alloc_id, .. }) => {
                alloc_used(tcx, env, alloc_id, span, &mut seen_allocs, used)
            }
            Ok(_) => {}
            Err(rustc_middle::mir::interpret::ErrorHandled::TooGeneric(_)) => {
                // (the value depends on a parameter: the code that computes it is read instead,
                // with the parameter kept, as the code of a function is. A vtable or a function
                // pointer in the value comes from that code: a coercion to `dyn`, a function
                // that it names, or a constant that it reads, each of which is listed as in a
                // function)
                if let rustc_middle::mir::Const::Unevaluated(u, _) = c
                    && depth < MAX_CONST_DEPTH
                {
                    match const_body(tcx, env, u) {
                        ConstBody::Body(cbody) => {
                            list_body(tcx, &cbody, env, depth + 1, used);
                            continue;
                        }
                        ConstBody::OnlyTheParameterSelects => continue,
                        ConstBody::Unreadable => {}
                    }
                }
                // (the value of a constant parameter (`Const::Ty`) is a value tree, which has no
                // pointers)
                if matches!(c, rustc_middle::mir::Const::Ty(..)) {
                    continue;
                }
                // (whatever its type: the allocation that a reference or a pointer of any type
                // points to may hold a vtable, which the type does not show)
                let mut held = VtableHolder::default();
                vtable_holder(tcx, env, c.ty(), &mut HashSet::new(), &mut held);
                let name = match c {
                    rustc_middle::mir::Const::Unevaluated(u, _) => tcx.def_path_str(u.def),
                    _ => "a constant".to_string(),
                };
                used.unread_consts.push((name, span, held));
            }
            Err(_) => {}
        }
    }
    // (the drop glue of the values that the code drops: the `Drop` impls that run for a type
    // that mentions a parameter are read in the same way)
    for data in body.basic_blocks.iter() {
        if data.is_cleanup {
            continue;
        }
        let TerminatorKind::Drop { place, .. } = &data.terminator().kind else { continue };
        let Ok(ty) =
            tcx.try_normalize_erasing_regions(env, Unnormalized::new_wip(place.ty(body, tcx).ty))
        else {
            continue;
        };
        add_drop_of(tcx, env, ty, data.terminator().source_info.span, used);
    }
}

/// What dropping a value of the type `ty` makes the program use: the drop glue, and the `Drop`
/// impls that run for a type that mentions a parameter
fn add_drop_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    span: Span,
    used: &mut Used<'tcx>,
) {
    use rustc_middle::ty::TypeVisitableExt;
    if !ty.has_param() {
        used.fixed.push((Instance::resolve_drop_glue(tcx, ty), span));
        return;
    }
    for c in drop_impls_of(tcx, env, ty) {
        add_used(used, c, span);
    }
}

/// The `Drop` impls that dropping a value of the type `ty` (which mentions a parameter) runs, as
/// far as they are selected without the parameter
fn drop_impls_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> Vec<Instance<'tcx>> {
    use rustc_middle::ty::TypeVisitableExt;
    let mut glue = vec![];
    drop_glue_of(tcx, env, ty, true, &mut HashSet::new(), &mut glue);
    let mut out = vec![];
    for g in glue {
        let DropGlue::Impl(dty, drop_fn) = g else { continue };
        let TyKind::Adt(_, args) = dty.kind() else { continue };
        let e = if args.has_param() { env } else { TypingEnv::fully_monomorphized() };
        if let Ok(Some(c)) = Instance::try_resolve(tcx, e, drop_fn, args)
            && matches!(c.def, InstanceKind::Item(_))
        {
            out.push(c);
        }
    }
    out
}

/// The shims that the walk of a generic function reads as it reads a function: the code that the
/// compiler generates for `Clone` of a tuple or a closure (`CloneShim`), for `FnOnce::call_once`
/// of a closure that is `Fn` or `FnMut` (`ClosureOnceShim`) and for the `Fn*` traits of a function
/// pointer (`FnPtrShim`), and the drop glue of a type (`drop_in_place::<T>` named by the code,
/// read through the `Drop` impls that it runs, `add_drop_of`). Their callees (the `Clone` impls of the fields, the closure's body)
/// do not depend on which type the parameter stands for: the shim has the same code in every
/// instance of the function. (The others are not read: the shims of `dyn` calls, of `#[track_caller]`
/// function pointers and of thread locals call a function that the walk lists where the code
/// names it, or a `dyn` method, whose vtables are listed where they are made.)
fn walkable_shim(inst: Instance<'_>) -> bool {
    matches!(
        inst.def,
        InstanceKind::Shim(
            ShimKind::Clone(..)
                | ShimKind::ClosureOnce { .. }
                | ShimKind::FnPtr(..)
                | ShimKind::DropGlue(_, Some(_))
        )
    )
}

fn add_used<'tcx>(used: &mut Used<'tcx>, c: Instance<'tcx>, span: Span) {
    use rustc_middle::ty::TypeVisitableExt;
    if c.args.has_param() {
        if matches!(c.def, InstanceKind::Item(_)) || walkable_shim(c) {
            used.callees.push((c, span));
        }
    } else {
        used.fixed.push((c, span));
    }
}

/// What an allocation of an evaluated constant makes the program use, as `collect_alloc` of
/// rustc's collector lists it: the function pointers that it holds, the vtables (their methods
/// and drop glue), and what the allocations that it points to hold. (A static is a root of the
/// check where its crate is this one, and is checked by its own crate otherwise.)
fn alloc_used<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    id: rustc_middle::mir::interpret::AllocId,
    span: Span,
    seen: &mut HashSet<rustc_middle::mir::interpret::AllocId>,
    used: &mut Used<'tcx>,
) {
    use rustc_middle::mir::interpret::GlobalAlloc;
    use rustc_middle::ty::TypeVisitableExt;
    if !seen.insert(id) {
        return;
    }
    match tcx.global_alloc(id) {
        GlobalAlloc::Static(_) | GlobalAlloc::TypeId { .. } => {}
        GlobalAlloc::Memory(alloc) => {
            for &prov in alloc.inner().provenance().ptrs().values() {
                alloc_used(tcx, env, prov.alloc_id(), span, seen, used);
            }
        }
        GlobalAlloc::Function { instance, .. } => add_used(used, instance, span),
        GlobalAlloc::VTable(ty, preds) => {
            if matches!(ty.kind(), TyKind::Dynamic(..)) {
                return;
            }
            let (mut out, mut param_out) = (vec![], vec![]);
            vtable_listing(tcx, env, ty, preds, ty.has_param(), span, &mut out, &mut param_out);
            for (c, span) in out {
                add_used(used, c, span);
            }
            for (m, c, span) in param_out {
                if c.args.has_param() {
                    used.vtables.push((m, c, span));
                } else {
                    used.fixed.push((c, span));
                }
            }
        }
    }
}

/// What a value of a type may hold that the walk cannot list, as far as the type tells (see
/// `vtable_holder`)
#[derive(Default)]
struct VtableHolder {
    /// the traits of the `dyn` types inside the type
    traits: Vec<DefId>,
    /// the type may hold a vtable of a trait that it does not name (a raw pointer, a
    /// `MaybeUninit`, a union, an integer that is as large as a pointer, a closure), or a
    /// function pointer
    any: bool,
    /// the type has a function pointer type inside
    fn_ptr: bool,
}

/// What a value of the type `ty` may hold that makes the program use a vtable: the traits of the
/// `dyn` types inside it (through references, arrays, tuples and the fields of datatypes), and
/// whether it may hold a vtable of an unnamed trait. A vtable pointer can be transmuted into a
/// raw pointer, a pair of them, bytes of a `MaybeUninit`, a union, or an integer as large as a
/// pointer (`usize` and `isize`) in a constant, and keeps its provenance, so a type that is one
/// of these, or holds one, counts as holding one. (A function pointer is not listed: a call
/// through one where Verus relies on no unwinding is rejected as such, so a place that relies
/// does not reach a function that a constant holds a pointer to. The function itself, if Verus
/// verifies it, has its own place that relies, which is checked where it is made an instance, and
/// that instance matters to a reliance point only through a call that is rejected.) A part that
/// is a type parameter or a projection stands for whatever the parameter is: a value of it that
/// an impl selected by the parameter makes is left to the crates that instantiate the function,
/// as a call that only the parameter selects is.
fn vtable_holder<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    seen: &mut HashSet<Ty<'tcx>>,
    out: &mut VtableHolder,
) {
    if !seen.insert(ty) {
        return;
    }
    match ty.kind() {
        TyKind::Dynamic(preds, _) => {
            if let Some(principal) = preds.principal_def_id() {
                if !out.traits.contains(&principal) {
                    out.traits.push(principal);
                }
            }
        }
        TyKind::FnPtr(..) => out.fn_ptr = true,
        TyKind::RawPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..) => out.any = true,
        TyKind::CoroutineClosure(..) | TyKind::CoroutineWitness(..) => out.any = true,
        TyKind::Int(rustc_middle::ty::IntTy::Isize)
        | TyKind::Uint(rustc_middle::ty::UintTy::Usize) => out.any = true,
        TyKind::Ref(_, t, _) | TyKind::Slice(t) | TyKind::Array(t, _) | TyKind::Pat(t, _) => {
            vtable_holder(tcx, env, *t, seen, out)
        }
        TyKind::Tuple(ts) => ts.iter().for_each(|t| vtable_holder(tcx, env, t, seen, out)),
        TyKind::Adt(def, args) => {
            if def.is_union() {
                out.any = true;
            }
            for f in def.all_fields() {
                match tcx.try_normalize_erasing_regions(env, f.ty(tcx, args)) {
                    Ok(t) => vtable_holder(tcx, env, t, seen, out),
                    Err(_) => out.any = true,
                }
            }
        }
        // (integers of other sizes, `bool`, `char`, floats, `str`, `!`, function items and
        // pointers, type parameters and projections, and `extern` types hold no vtable)
        _ => {}
    }
}

/// The methods of the trait `tr` and of its supertraits: the methods that a call through a `dyn`
/// value of the trait may name
fn trait_methods(tcx: TyCtxt<'_>, tr: DefId) -> Vec<DefId> {
    let mut traits: Vec<DefId> = rustc_type_ir::Interner::supertrait_def_ids(tcx, tr).collect();
    if !traits.contains(&tr) {
        traits.push(tr);
    }
    traits
        .into_iter()
        .flat_map(|t| tcx.associated_items(t).in_definition_order().map(|i| i.def_id))
        .filter(|m| matches!(tcx.def_kind(*m), DefKind::AssocFn))
        .collect()
}

/// The constants that a body uses
struct ConstOperands<'a, 'tcx> {
    body: &'a Body<'tcx>,
    found: Vec<(rustc_middle::mir::Const<'tcx>, Span)>,
}

impl<'a, 'tcx> Visitor<'tcx> for ConstOperands<'a, 'tcx> {
    fn visit_const_operand(
        &mut self,
        constant: &rustc_middle::mir::ConstOperand<'tcx>,
        loc: rustc_middle::mir::Location,
    ) {
        if !self.body[loc.block].is_cleanup {
            self.found.push((constant.const_, constant.span));
        }
    }
}

/// The closures that a body makes or passes on: the closure types of its operands and of its locals,
/// and the closures that it makes (an aggregate, whether its value is moved or only borrowed)
struct ClosureOperands<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    found: Vec<(DefId, rustc_middle::ty::GenericArgsRef<'tcx>, Span)>,
}

impl<'a, 'tcx> Visitor<'tcx> for ClosureOperands<'a, 'tcx> {
    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, loc: rustc_middle::mir::Location) {
        if !self.body[loc.block].is_cleanup
            && let Rvalue::Aggregate(kind, _) = rvalue
            && let rustc_middle::mir::AggregateKind::Closure(d, args) = &**kind
        {
            self.found.push((*d, args, self.body.source_info(loc).span));
        }
        self.super_rvalue(rvalue, loc);
    }

    // (the optimized MIR has no aggregates: a closure that the code makes is a local of the closure
    // type, whose fields are assigned. A closure type inside the type of a local is found too: the
    // type of a value that holds `&mut f`, or of an iterator adapter that is given it)
    fn visit_local_decl(&mut self, _local: Local, decl: &LocalDecl<'tcx>) {
        for t in decl.ty.walk().filter_map(|a| a.as_type()) {
            if let TyKind::Closure(d, args) = t.kind() {
                self.found.push((*d, args, decl.source_info.span));
            }
        }
    }

    fn visit_operand(&mut self, op: &Operand<'tcx>, loc: rustc_middle::mir::Location) {
        if self.body[loc.block].is_cleanup {
            return;
        }
        if let TyKind::Closure(d, args) = op.ty(self.body, self.tcx).kind() {
            self.found.push((*d, args, self.body.source_info(loc).span));
        }
    }
}

/// The functions that a body names: the `FnDef` types of its operands
struct FnNames<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    found: Vec<(DefId, rustc_middle::ty::GenericArgsRef<'tcx>, Span)>,
}

impl<'a, 'tcx> Visitor<'tcx> for FnNames<'a, 'tcx> {
    fn visit_operand(&mut self, op: &Operand<'tcx>, loc: rustc_middle::mir::Location) {
        if self.body[loc.block].is_cleanup {
            return;
        }
        if let TyKind::FnDef(d, args) = op.ty(self.body, self.tcx).kind() {
            self.found.push((*d, args.skip_binder(), self.body.source_info(loc).span));
        }
    }
}

pub(crate) struct CheckResult {
    pub findings: Vec<DropFinding>,
    pub summary: String,
    /// what importing crates need to know about calls through `dyn` values
    pub dyn_facts: DynFacts,
}

pub(crate) fn check_drops<'tcx>(
    tcx: TyCtxt<'tcx>,
    mono: &MonoItems<'tcx>,
    copies: &BodyCopies<'tcx>,
    table: &FunFactsTable,
    verus_items: &VerusItems,
    verbose: bool,
    mode: DropCheckMode,
) -> CheckResult {
    let mut cx = Cx {
        tcx,
        verus_items,
        table,
        mono,
        impls_of: HashMap::new(),
        clean: HashMap::new(),
        bad: HashMap::new(),
        trusted: HashSet::new(),
        glue_reached: vec![],
        glue_followed: vec![],
        in_drop: false,
        inert_atomic: false,
        clean_drop: HashMap::new(),
        bad_drop: HashMap::new(),
        followed: 0,
        when_checked: None,
        virtual_relied: HashSet::new(),
        env: None,
        param_clean: HashMap::new(),
        param_bad: HashMap::new(),
        param_vtable: HashMap::new(),
        unread: HashMap::new(),
        unread_all: None,
    };
    let mut instances: Vec<Instance<'tcx>> = mono.instances.clone();
    // (inlined callees of the extra roots whose instance cannot be formed: verified ones fail)
    let mut findings_extra_unresolved: Vec<(Instance<'tcx>, DefId, Span)> = vec![];

    // The collector starts from the functions that the crate exports and its entry point. The
    // functions of the crate that it does not reach (a function that nothing calls, or that is
    // visible only in the crate) are verified too: every function of the
    // crate that is not generic is a root here as well, with the instances that it uses, to any
    // depth (as `-C link-dead-code` would list them)
    let mut extra_users: HashMap<Instance<'tcx>, Vec<(Instance<'tcx>, Span)>> = HashMap::new();
    // The generic functions of this crate with reliance points, with their own parameters as
    // arguments (what the instances of a generic function that the crate does not make have in
    // common: see the module documentation)
    let mut identity: Vec<Instance<'tcx>> = vec![];
    // (the verified callees that an identity instance reaches with arguments that mention its
    // parameters and that hold a type of the user or a `dyn` type too: the callee, the identity
    // instance that reaches it, where)
    let mut param_roots: Vec<(Instance<'tcx>, Instance<'tcx>, Span)> = vec![];
    // The findings of the identity instances, merged with the others at the end
    let mut identity_findings: Vec<DropFinding> = vec![];
    {
        let mut listed: HashSet<Instance<'tcx>> = instances.iter().copied().collect();
        let mut work: Vec<Instance<'tcx>> = vec![];
        for local in tcx.hir_body_owners() {
            let def = local.to_def_id();
            // (only verified code counts: the instances that unverified code makes are trusted,
            // as they are where rustc's collector does not list them)
            if reliance_of(tcx, verus_items, table, def).is_none() {
                continue;
            }
            let fn_like = matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
                && tcx.constness(def) != (rustc_hir::Constness::Const { always: true });
            if fn_like && !tcx.generics_of(def).requires_monomorphization(tcx) {
                let inst = Instance::mono(tcx, def);
                if listed.insert(inst) {
                    work.push(inst);
                }
            } else if fn_like {
                // (a generic function: checked with its own parameters as the arguments, see
                // `identity`)
                let args = rustc_middle::ty::GenericArgs::identity_for_item(tcx, def);
                identity.push(Instance::new_raw(def, tcx.erase_and_anonymize_regions(args)));
            } else if matches!(tcx.def_kind(def), DefKind::Closure) {
                // (a closure that is made but not called: its invariant blocks are checked too)
                use rustc_middle::ty::TypeVisitableExt;
                if let TyKind::Closure(d, args) =
                    tcx.type_of(def).instantiate_identity().skip_norm_wip().kind()
                {
                    let inst = Instance::new_raw(*d, tcx.erase_and_anonymize_regions(*args));
                    if !args.has_param() {
                        if listed.insert(inst) {
                            work.push(inst);
                        }
                    } else {
                        identity.push(inst);
                    }
                }
            }
        }
        // What an identity instance (below) uses is what rustc's collector would list for any
        // instance of the function: the same walk (`used_in_env`) reads its code, and the code of
        // every function that it reaches (up to `MAX_FOLLOWED`). What does not mention a parameter is the
        // same in every instance: it is a root of the check, with what it uses, as for a function
        // that is not generic. What mentions one is read in the environment of the function that
        // the walk started from (and a verified function among it that is given a type of the
        // user or a `dyn` type next to a parameter is checked as an instance of its own, as
        // `all` below).
        for &owner in identity.iter() {
            let InstanceKind::Item(def) = owner.def else { continue };
            let env = TypingEnv::post_analysis(tcx, def);
            // (the instance, the node that reached it, the place in the owner's code that it
            // was reached from)
            let mut nodes: Vec<(Instance<'tcx>, Option<usize>, Span)> =
                vec![(owner, None, tcx.def_span(def))];
            let mut seen: HashSet<Instance<'tcx>> = HashSet::from([owner]);
            let mut i = 0;
            while i < nodes.len() {
                if nodes.len() > MAX_WALKED {
                    // (what lies behind the limit is not listed: the vtables, the roots and the
                    // callees that it would have given are missing. The vtables of the crate are
                    // then not known, whatever the trait: a call through a `dyn` value where
                    // Verus relies on no unwinding fails closed, here and in the crates that
                    // import this one. The other things that the unread part could give are
                    // verified functions reached with arguments that the walk would have listed,
                    // which have places that rely of their own (the roots and `param_roots`).
                    // Code of `core`, `alloc`, `std` or the `hashbrown` of `std` whose arguments
                    // hold no type of the user (a closure or function of `std` counts for the
                    // values it holds, and not as a closure) reaches the user's code only through
                    // the parameters, which the walk leaves to the instances in any case: if
                    // every node that is not read yet is such, nothing that the unread part
                    // reaches is verified. Otherwise the function fails. (A place of the
                    // function that relies on no unwinding needs nothing of this: `follow` reads
                    // the code that it calls, with a limit of its own, and the calls through
                    // `dyn` fail as said)
                    let name = tcx.def_path_str(tcx.typeck_root_def_id(def));
                    cx.unread_all.get_or_insert_with(|| {
                        format!("code that the drop check did not read (behind the limit of the reading of `{name}`)")
                    });
                    let user_code = nodes[i..].iter().any(|(n, _, _)| {
                        !in_std_crates(tcx, n.def_id()) || instance_holds_user_type(tcx, *n)
                    });
                    if user_code {
                        identity_findings.push(DropFinding {
                            span: tcx.def_span(def),
                            msg: format!(
                                "the drop check of the verified function `{name}` reads what its code reaches, and stops at {MAX_WALKED} functions and instances: what lies behind that limit is not read, and it may reach verified code, whose drops the check would have found. Split the function into functions that reach fewer, or build the crate with `--no-check-drops` and check the crates that instantiate it"
                            ),
                            notes: vec![],
                            function: name.clone(),
                            context: String::new(),
                        });
                    }
                    break;
                }
                let (inst, _, site) = nodes[i];
                let this = i;
                let at = |span: Span| if this == 0 { span } else { site };
                i += 1;
                let used = used_in_env(tcx, inst, env);
                for (name, span, held) in used.unread_consts {
                    // (a constant whose value depends on a parameter and whose code could not
                    // be read (`list_body`): the vtables that its value holds are not listed, so
                    // a call through a `dyn` value of the traits that its type names, or of any
                    // trait if the type does not name them, fails closed where Verus relies on no
                    // unwinding. A function pointer that it holds would be an instance of the
                    // function that the walk does not list, which may be verified and have places
                    // that rely of its own: the function fails then)
                    let owner_name = tcx.def_path_str(tcx.typeck_root_def_id(def));
                    let why = format!(
                        "the constant `{name}` (reached from `{owner_name}`; its value depends on a type parameter, and its code could not be read)"
                    );
                    for t in held.traits.iter() {
                        for m in trait_methods(tcx, *t) {
                            cx.unread.entry(m).or_insert_with(|| why.clone());
                        }
                    }
                    cx.unread_all.get_or_insert_with(|| why.clone());
                    if held.any || held.fn_ptr {
                        identity_findings.push(DropFinding {
                            span: at(span),
                            msg: format!(
                                "the drop check of the verified function `{owner_name}` cannot read the constant `{name}` that it reaches: its value depends on a type parameter and may hold a function pointer, whose function the check cannot list"
                            ),
                            notes: vec![],
                            function: owner_name.clone(),
                            context: String::new(),
                        });
                    }
                }
                for (c, span) in used.fixed {
                    // (the same in every instance: the roots of a function that is not generic)
                    extra_users.entry(c).or_default().push((owner, at(span)));
                    if listed.insert(c) {
                        work.push(c);
                    }
                }
                let mut reached = used.callees;
                for (m, c, span) in used.vtables {
                    // (the impl method is in the vtable of every instance that makes the
                    // coercion: a call through a `dyn` value of the trait method may reach it,
                    // read with the parameters as they are, in the environment of the function
                    // that makes it, `Scan::env_calls`)
                    let v = cx.param_vtable.entry(m).or_default();
                    if !v.contains(&(c, env)) {
                        v.push((c, env));
                    }
                    reached.push((c, span));
                }
                for (c, span) in reached {
                    if mixed_callee(tcx, verus_items, table, c) {
                        param_roots.push((c, owner, at(span)));
                    }
                    // (a chain that grows has no end: it is cut here, and where a verified
                    // function that has a place that relies on no unwinding is read as an
                    // instance of its own, which `all` below reports)
                    let mut grew = false;
                    let mut p = Some(this);
                    while let Some(k) = p {
                        grew |= grows(c, nodes[k].0);
                        p = nodes[k].1;
                    }
                    if !grew && seen.insert(c) {
                        nodes.push((c, Some(this), at(span)));
                    }
                }
            }
        }
        let env = TypingEnv::fully_monomorphized();
        while let Some(inst) = work.pop() {
            if matches!(inst.def, InstanceKind::Item(_)) {
                instances.push(inst);
            }
            if let InstanceKind::Item(def) = inst.def {
                // (the callees that MIR inlining put into the function's code)
                if is_fn_like(tcx, def) {
                    if let Ok(body) = crate::mono_items::instance_mir(tcx, inst) {
                        for data in body.source_scopes.iter() {
                            let Some((callee, call_span)) = data.inlined else { continue };
                            match inst.try_instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                env,
                                EarlyBinder::bind(tcx, callee),
                            ) {
                                Ok(c) => {
                                    extra_users.entry(c).or_default().push((inst, call_span));
                                    if listed.insert(c) {
                                        work.push(c);
                                    }
                                }
                                Err(_) => {
                                    if facts_of(tcx, verus_items, table, callee.def_id())
                                        .is_some_and(|f| is_verified(callee.def_id(), f))
                                    {
                                        findings_extra_unresolved.push((
                                            inst,
                                            callee.def_id(),
                                            call_span,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let Ok((used, _)) =
                tcx.items_of_instance((inst, rustc_middle::mono::CollectionMode::UsedItems))
            else {
                continue;
            };
            for u in used.iter() {
                if let rustc_middle::mono::MonoItem::Fn(c) = u.node {
                    extra_users.entry(c).or_default().push((inst, u.span));
                    if listed.insert(c) {
                        work.push(c);
                    }
                }
            }
        }
        // A function of another crate that this crate's code reaches is not always an item here:
        // rustc's collector leaves a non-generic function, and an instance that the other crate
        // made, to that crate. If that crate did not run every check (it was built with
        // `--no-check-drops`, `--no-lifetime` or `--no-verify`), nobody checked its reliance
        // points, so such a function (or instance) that has some and that code of this crate
        // reaches (by a call or by making its closure) is a root here too, checked from its
        // exported MIR and block spans. The MIR of each item of the list, and of each root added
        // here, is read for calls, to any depth.
        let mut queue: Vec<Instance<'tcx>> = instances.clone();
        let mut walked: HashSet<Instance<'tcx>> = queue.iter().copied().collect();
        while let Some(inst) = queue.pop() {
            let InstanceKind::Item(def) = inst.def else { continue };
            if !is_fn_like(tcx, def) {
                continue;
            }
            let Ok(body) = crate::mono_items::instance_mir(tcx, inst) else { continue };
            let Ok(body) = inst.try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                env,
                EarlyBinder::bind(tcx, body.clone()),
            ) else {
                continue;
            };
            let mut found: Vec<(Instance<'tcx>, Span)> = vec![];
            for data in body.basic_blocks.iter() {
                if data.is_cleanup {
                    continue;
                }
                for stmt in data.statements.iter() {
                    if let StatementKind::Assign(assign) = &stmt.kind {
                        if let Rvalue::Aggregate(kind, _) = &assign.1 {
                            if let rustc_middle::mir::AggregateKind::Closure(d, args) = **kind {
                                use rustc_middle::ty::TypeVisitableExt;
                                if !d.is_local() && !args.has_param() {
                                    found.push((
                                        Instance::new_raw(d, tcx.erase_and_anonymize_regions(args)),
                                        stmt.source_info.span,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            // (the functions that the code names, as a callee, an argument or a function pointer)
            let mut names = FnNames { tcx, body: &body, found: vec![] };
            names.visit_body(&body);
            for (d, args, span) in names.found {
                if d.is_local() || !matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn) {
                    continue;
                }
                let args = tcx.erase_and_anonymize_regions(args);
                if let Ok(Some(c)) = Instance::try_resolve(tcx, env, d, args) {
                    if matches!(c.def, InstanceKind::Item(c) if !c.is_local()) {
                        found.push((c, span));
                    }
                }
            }
            for (c, span) in found {
                let unchecked = facts_of(tcx, verus_items, table, c.def_id())
                    .is_some_and(|f| f.verified_exec() && !is_verified(c.def_id(), f));
                if !unchecked {
                    continue;
                }
                // (a function without reliance points of its own is read for its calls)
                let relies =
                    reliance_of(tcx, verus_items, table, c.def_id()).is_some_and(|r| r.any());
                if relies {
                    extra_users.entry(c).or_default().push((inst, span));
                    if listed.insert(c) {
                        instances.push(c);
                        queue.push(c);
                        walked.insert(c);
                    }
                }
                if walked.insert(c) {
                    queue.push(c);
                }
            }
        }
    }

    instances.sort_by_cached_key(|i| (tcx.def_path_hash(i.def_id()), format!("{i}")));
    instances.dedup();
    for inst in instances.iter() {
        if let InstanceKind::Item(def) = inst.def {
            if let Some(ai) = tcx.opt_associated_item(def) {
                cx.impls_of.entry(ai.trait_item_def_id().unwrap_or(def)).or_default().push(*inst);
            }
        }
    }

    let mut findings: Vec<DropFinding> = vec![];
    // An instance of a generic function (or of another crate's function) whose finding comes
    // only from its own `no_unwind` or atomic specification breaks that specification for the
    // type arguments of the instance. This matters where verified code relies on the
    // specification: such findings are kept by instance, and reported if a reliance point
    // reaches the instance (a call to it, also through code that Verus does not check, or a
    // drop that runs it). A function that is not generic is checked by its specification alone.
    let mut conditional: HashMap<Instance<'tcx>, Vec<DropFinding>> = HashMap::new();
    // (the instance whose specification the reliance comes from, if conditional; the
    // verified instance relied on; where)
    let mut marks: Vec<(Option<Instance<'tcx>>, Instance<'tcx>, Span)> = vec![];
    let mut nchecked = 0usize;
    // The functions to check: (the instance, the generic function whose own parameters its
    // arguments mention, if it is read leniently (see `Cx::env`); whether that function is the
    // instance itself). What the reading of an identity instance reaches and Verus verifies is
    // added to the list: an instance that does not mention a parameter, and one that does (a
    // verified function called with `(T, PanickingDrop)`), which is read in the environment of
    // the function whose parameters they are.
    // (the last: the entry whose reading queued it; `rec::<T>` that calls `rec::<(T, P)>` has no
    // end, and the chain is cut where a function repeats with types that grow, see `grows`)
    let mut all: Vec<(Instance<'tcx>, Option<DefId>, bool, Option<usize>)> = instances
        .iter()
        .map(|i| (*i, None, false, None))
        .chain(identity.iter().map(|i| (*i, Some(i.def_id()), true, None)))
        .collect();
    // (an instance that mentions a parameter is read in the environment of one function: it is
    // queued once for each)
    let mut queued: HashSet<(Instance<'tcx>, Option<DefId>)> =
        all.iter().map(|a| (a.0, a.1)).collect();
    for (r, owner, span) in param_roots {
        if queued.insert((r, Some(owner.def_id()))) {
            extra_users.entry(r).or_default().push((owner, span));
            all.push((r, Some(owner.def_id()), false, None));
        }
    }
    let mut next = 0;
    while next < all.len() {
        let (inst, owner, identity_proper, _) = all[next];
        let this = next;
        next += 1;
        let ident = owner.is_some();
        cx.env = owner.map(|o| TypingEnv::post_analysis(tcx, o));
        if ident {
            cx.param_clean.clear();
            cx.param_bad.clear();
        }
        let marks_before = marks.len();
        let InstanceKind::Item(def) = inst.def else { continue };
        if !is_fn_like(tcx, def) {
            continue;
        }
        let Some(rel) = reliance_of(tcx, verus_items, table, def) else { continue };
        if is_atomically_body(tcx, verus_items, def) {
            continue;
        }
        // (a closure's arguments include its signature: it is generic if its function is)
        let generic = if tcx.is_closure_like(def) {
            tcx.generics_of(tcx.typeck_root_def_id(def)).requires_monomorphization(tcx)
        } else {
            inst.args.non_erasable_generics().next().is_some()
        };
        let note_of = |cx: &Cx<'_, 'tcx>| -> Vec<(Span, String)> {
            if !generic {
                return vec![];
            }
            let mut uses: Vec<(Instance<'tcx>, Span)> =
                cx.mono.users_of(inst).iter().map(|u| (u.user, u.span)).collect();
            uses.extend(extra_users.get(&inst).into_iter().flatten().copied());
            // (the first use in this crate's code, else the first)
            match uses.iter().find(|u| u.0.def_id().is_local()).or(uses.first()) {
                Some((_, span)) => vec![(*span, format!("the instance `{inst}` is made here"))],
                None => vec![],
            }
        };
        let local = def.as_local();
        // the body (with the markers of the invariant blocks, for a function of this crate) and
        // the calls that rely on no unwinding because of a type invariant
        let (body, inv_calls, whole_body): (Body<'tcx>, HashSet<BasicBlock>, bool) = match local {
            Some(l) => match copies.copies.get(&l) {
                Some(c) => (c.body.clone(), c.invariant_calls.clone(), false),
                None if !copies.missing.contains(&l) => continue,
                None => {
                    findings.push(DropFinding {
                        span: tcx.def_span(def),
                        msg: format!(
                            "the MIR of this function is not available to check its drops (instance `{inst}`)"
                        ),
                        notes: note_of(&cx),
                        function: format!("{inst}"),
                        context: String::new(),
                    });
                    continue;
                }
            },
            None => {
                // (the compiled MIR of another crate's function has no invariant block markers:
                // the spans that its crate exported say which terminators are inside a block)
                if !rel.any() {
                    continue;
                }
                match crate::mono_items::instance_mir(tcx, inst) {
                    Ok(b) => (b.clone(), HashSet::new(), true),
                    Err(r) => {
                        let span = cx.mono.users_of(inst).first().map(|u| u.span);
                        findings.push(DropFinding {
                            span: span.unwrap_or(tcx.def_span(def)),
                            msg: format!(
                                "the code of the verified function `{}` (instance `{inst}`) is not available (its MIR is {})",
                                tcx.def_path_str(def),
                                r.describe()
                            ),
                            notes: vec![],
                            function: format!("{inst}"),
                            context: String::new(),
                        });
                        continue;
                    }
                }
            }
        };
        // (an identity instance is not monomorphic: its body is normalized in its own environment,
        // and what depends on its parameters is left as it is, below)
        let body = if ident {
            match inst.try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                cx.tenv(),
                EarlyBinder::bind(tcx, body.clone()),
            ) {
                Ok(b) => b,
                Err(_) => body,
            }
        } else {
            inst.instantiate_mir_and_normalize_erasing_regions(
                tcx,
                TypingEnv::fully_monomorphized(),
                EarlyBinder::bind(tcx, body),
            )
        };
        nchecked += 1;
        let open = if whole_body { None } else { open_invariants(tcx, &body, verus_items) };
        let (no_unwind, atomic) = (rel.no_unwind, rel.atomic);
        // the spans of the invariant blocks of a function of another crate (`None`: not known,
        // the whole body counts as inside a block)
        let blocks: Option<Vec<InvariantBlock>> = if whole_body && rel.block {
            facts_of(tcx, verus_items, table, def).and_then(|f| f.invariant_blocks.clone())
        } else {
            None
        };
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if data.is_cleanup {
                continue;
            }
            // (inside a block, inside an atomic block) at a place of this basic block
            let place = |info: SourceInfo| -> Option<(bool, bool)> {
                if whole_body {
                    Some(if !rel.block {
                        (false, false)
                    } else if let Some(b) = &blocks {
                        block_context(tcx, &body, info, b)
                    } else {
                        (true, true)
                    })
                } else {
                    match &open {
                        Some(m) => match m.get(&bb) {
                            Some(o) => Some((!o.is_empty(), o.contains(&true))),
                            None => None, // unreachable
                        },
                        // (the markers do not nest: assume the worst)
                        None => Some((true, true)),
                    }
                }
            };
            let invariant_call = inv_calls.contains(&bb);
            // what the reliance at a place is: whether the need comes only from the instance's
            // own specification (`cond`), whether it needs an atomic step and no unwinding, and
            // what to call it; `None` if nothing is relied on there
            let reliance_at = |info: SourceInfo| -> Option<(
                Option<Instance<'tcx>>,
                bool,
                bool,
                &'static str,
                bool,
            )> {
                let (in_block, in_atomic_block) = place(info)?;
                let cond = if (generic || !def.is_local())
                    && !identity_proper
                    && !in_block
                    && !in_atomic_block
                    && !invariant_call
                {
                    Some(inst)
                } else {
                    None
                };
                let need_atomic = atomic || in_atomic_block;
                let need_no_unwind = no_unwind || in_block || invariant_call;
                if !need_no_unwind && !need_atomic {
                    return None;
                }
                let context = if atomic {
                    "an atomic function"
                } else if in_atomic_block {
                    "an atomic invariant block"
                } else if in_block {
                    "an invariant block"
                } else if no_unwind {
                    "a `no_unwind` function"
                } else {
                    "a call that takes a mutable reference to a field of a type with a type invariant"
                };
                Some((cond, need_atomic, need_no_unwind, context, in_block))
            };
            let term = data.terminator();
            let inst_note = if !generic || ident {
                String::new()
            } else {
                format!(" (in the instance `{inst}`)")
            };
            let mut report = |cx: &Cx<'_, 'tcx>,
                              cond: Option<Instance<'tcx>>,
                              context: &str,
                              span: Span,
                              msg: String| {
                let f = DropFinding {
                    span,
                    msg,
                    notes: note_of(cx),
                    // (the function that the body check names, for an identity instance)
                    function: if ident {
                        tcx.def_path_str(tcx.typeck_root_def_id(def))
                    } else {
                        format!("{inst}")
                    },
                    context: context.to_string(),
                };
                match cond {
                    None if ident => identity_findings.push(f),
                    None => findings.push(f),
                    Some(i) => conditional.entry(i).or_default().push(f),
                }
            };
            // The variables that the body of an `atomically` block names by value are moved into
            // its closure here. The compiled program has no such closure (the body is erased), so
            // it never moves them, and drops them where their scope ends: the closure's creation
            // is where the compiled program may run their drop glue. (A variable that the body
            // only borrows is a reference here, which has no drop glue. The drops that the body
            // itself has are not the compiled program's.)
            for stmt in data.statements.iter() {
                let StatementKind::Assign(assign) = &stmt.kind else { continue };
                let Rvalue::Aggregate(kind, ops) = &assign.1 else { continue };
                let rustc_middle::mir::AggregateKind::Closure(c, _) = **kind else { continue };
                if !is_atomically_body(tcx, verus_items, c) {
                    continue;
                }
                let Some((cond, need_atomic, _, context, _)) = reliance_at(stmt.source_info) else {
                    continue;
                };
                for op in ops.iter() {
                    if let Operand::Move(_) = op {
                        let ty = op.ty(&body, tcx);
                        let sp = stmt.source_info.span;
                        for m in cx.glue_problems_deep(ty, need_atomic) {
                            report(
                                &cx,
                                cond,
                                context,
                                sp,
                                format!(
                                    "{} (the value is moved into the body of an `atomically` block, which is erased: the compiled program drops it at the end of its scope){inst_note}",
                                    m.direct(context)
                                ),
                            );
                        }
                        for r in std::mem::take(&mut cx.glue_reached) {
                            marks.push((cond, r, sp));
                        }
                    }
                }
            }
            let Some((cond, need_atomic, _need_no_unwind, context, in_block)) =
                reliance_at(term.source_info)
            else {
                continue;
            };
            let span = term.source_info.span;
            match &term.kind {
                TerminatorKind::Drop { place, .. } if in_block || no_unwind || atomic => {
                    let ty = place.ty(&body, tcx).ty;
                    for m in cx.glue_problems_deep(ty, need_atomic) {
                        report(
                            &cx,
                            cond,
                            context,
                            span,
                            format!("{}{inst_note}", m.direct(context)),
                        );
                    }
                    for r in std::mem::take(&mut cx.glue_reached) {
                        marks.push((cond, r, span));
                    }
                }
                TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
                    let diverges = matches!(&term.kind, TerminatorKind::Call { target: None, .. });
                    match cx.resolve(&body, func) {
                        // (the callee cannot be selected without a type parameter)
                        Ok(None) => {}
                        // (a call that does not return, to the code that panics, is not a drop)
                        Ok(Some(callee)) if diverges && in_std(tcx, callee.def_id()) => {}
                        Ok(Some(callee)) => match cx.follow_checked(callee, need_atomic) {
                            Ok(reached) => {
                                for r in reached {
                                    marks.push((cond, r, span));
                                }
                            }
                            Err((what, chain)) => {
                                let via = if chain.len() > 1 {
                                    format!(
                                        " (`{}`)",
                                        chain
                                            .iter()
                                            .map(|c| c.as_str())
                                            .collect::<Vec<_>>()
                                            .join("` calls `")
                                    )
                                } else {
                                    String::new()
                                };
                                report(
                                    &cx,
                                    cond,
                                    context,
                                    span,
                                    format!(
                                        "this calls `{}`, which {what}{via}, in {context}{inst_note}",
                                        tcx.def_path_str(callee.def_id())
                                    ),
                                );
                            }
                        },
                        Err(e) => report(
                            &cx,
                            cond,
                            context,
                            span,
                            format!("{e}, in {context}{inst_note}: not followed"),
                        ),
                    }
                }
                _ => {}
            }
        }
        // What the reading of an identity instance reached and Verus verifies is a function that
        // the instance relies on in every instance: it is checked too, if nothing lists it
        if ident {
            for m in marks[marks_before..].iter().copied() {
                let r = m.1;
                let InstanceKind::Item(d) = r.def else { continue };
                let of_param = rustc_middle::ty::TypeVisitableExt::has_param(&r.args);
                if !is_fn_like(tcx, d) || !queued.insert((r, if of_param { owner } else { None })) {
                    continue;
                }
                if !facts_of(tcx, verus_items, table, d).is_some_and(|f| is_verified(d, f)) {
                    continue;
                }
                if of_param {
                    // (the part of the arguments that does not mention a parameter is what the
                    // instance sees that the function's own check does not: with arguments
                    // that are all parameters, that is nothing)
                    if !mixed_callee(tcx, verus_items, table, r) {
                        continue;
                    }
                    // (a chain that reaches a function again with a type that grows, or that
                    // is too long, has endless instances, which this check cannot read: see
                    // `grows`. Only a function with a place that relies on no unwinding has
                    // something that stays unchecked)
                    let (mut depth, mut grew, mut path) = (0, false, Some(this));
                    while let Some(i) = path {
                        depth += (all[i].0.def_id() == r.def_id()) as usize;
                        grew |= grows(r, all[i].0);
                        path = all[i].3;
                    }
                    if grew || depth > MAX_DEPTH {
                        if reliance_of(tcx, verus_items, table, d).is_some_and(|x| x.any()) {
                            let root = owner.map(|o| tcx.typeck_root_def_id(o)).unwrap_or(def);
                            identity_findings.push(DropFinding {
                                span: tcx.def_span(root),
                                msg: format!(
                                    "the drop check of the verified function `{}` cannot follow the recursion: it reaches `{}` again with types that hold those of an earlier call and more, so `{}` has endless instances, which the check cannot read",
                                    tcx.def_path_str(root),
                                    tcx.def_path_str(d),
                                    tcx.def_path_str(d)
                                ),
                                notes: vec![(m.2, "the call that repeats is here".to_string())],
                                function: tcx.def_path_str(root),
                                context: String::new(),
                            });
                        }
                        continue;
                    }
                    all.push((r, owner, false, Some(this)));
                } else {
                    all.push((r, None, false, None));
                }
            }
        }
    }
    cx.env = None;
    // Code of an imported crate calls trait methods through `dyn` values where Verus relies on no
    // unwinding (or on atomicity): the `dyn` values may have been made here, so every impl method
    // of such a trait method that this crate lists is relied on there. (The crates that this
    // crate imports have checked the vtables that they made themselves, `dyn_facts` below.)
    {
        let imported = table.dyn_facts().relied.clone();
        if !imported.is_empty() {
            let mut by_path: HashMap<Path, Vec<DefId>> = HashMap::new();
            for m in cx.impls_of.keys().chain(cx.param_vtable.keys()) {
                if tcx.trait_of_assoc(*m).is_some() {
                    if let Some(k) = path_of(tcx, verus_items, *m) {
                        by_path.entry(k).or_default().push(*m);
                    }
                }
            }
            for (k, atomic) in imported {
                let mut ms = by_path.get(&k).cloned().unwrap_or_default();
                ms.sort_by_cached_key(|m| tcx.def_path_hash(*m));
                ms.dedup();
                for m in ms {
                    for (i, ienv) in cx.impls_with_env(m) {
                        let span = cx
                            .mono
                            .users_of(i)
                            .first()
                            .map(|u| u.span)
                            .or_else(|| extra_users.get(&i).and_then(|u| u.first()).map(|u| u.1))
                            .unwrap_or(tcx.def_span(i.def_id()));
                        match cx.follow_impl_in(ienv, i, atomic) {
                            Ok(reached) => {
                                for r in reached {
                                    marks.push((None, r, span));
                                }
                            }
                            Err((what, chain)) => {
                                let via = if chain.len() > 1 {
                                    format!(" (`{}`)", chain.join("` calls `"))
                                } else {
                                    String::new()
                                };
                                findings.push(DropFinding {
                                    span,
                                    msg: format!(
                                        "the method `{i}` may be called through a `dyn` value by an imported crate, where Verus relies on {}; it {what}{via}",
                                        if atomic { "atomicity" } else { "no unwinding" }
                                    ),
                                    notes: vec![],
                                    function: format!("{i}"),
                                    context: String::new(),
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    // Crates that this crate imports may not import each other: one makes a vtable (in a function
    // that is not generic) whose method breaks what Verus relies on, another calls that method
    // through a `dyn` value at a reliance point, and neither has seen the other. Both lists are
    // those of every crate that this crate imports, with the crates that they imported
    // (`DynFacts` is passed on whole), so every such pair is visible here; one that was already
    // compared in a crate that imports both parents cannot occur in a crate that was built.
    // (a crate that records its findings leaves this to the crates that import it. They get the
    // same lists, because its export has the facts of all the crates that it imported and its
    // own `relied` and `problems`, computed here as in `Enforce`; `complete` is true only if it
    // and all its imports ran the check, as in `Enforce`. Everything else that this block
    // reports is a function of those lists, so an importer that runs the check reports it. The
    // problems that imported crates recorded are passed on in the export)
    if mode == DropCheckMode::Enforce {
        let imported = table.dyn_facts();
        let root = tcx.def_span(rustc_span::def_id::CRATE_DEF_ID);
        // The problems that the imported crates recorded when they were built with
        // `--no-check-drops`: each is an error here
        for r in table.recorded() {
            findings.push(DropFinding {
                span: root,
                msg: format!(
                    "the crate `{}` was built with `--no-check-drops`, and its own drop check found a problem in `{}`: {} (at {})",
                    r.krate, r.function, r.reason, r.location
                ),
                notes: vec![],
                function: String::new(),
                context: String::new(),
            });
        }
        for (k, atomic) in imported.relied.iter() {
            if let Some(p) = imported
                .problems
                .iter()
                .find(|p| p.trait_method == *k && (*atomic || !p.atomic_only))
            {
                findings.push(DropFinding {
                    span: root,
                    msg: format!(
                        "an imported crate calls the trait method `{}` through a `dyn` value where Verus relies on {}, and another imported crate has a vtable method for it that is not safe there: `{}` ({}); neither crate imports the other, so neither checked the pair",
                        vir::ast_util::path_as_friendly_rust_name(k),
                        if *atomic { "atomicity" } else { "no unwinding" },
                        p.instance,
                        p.problem
                    ),
                    notes: vec![],
                    function: String::new(),
                    context: String::new(),
                });
            } else if !imported.complete || imported.unknown.contains(k) {
                findings.push(DropFinding {
                    span: root,
                    msg: format!(
                        "an imported crate calls the trait method `{}` through a `dyn` value where Verus relies on {}, and the drop check did not run on another crate that is imported (directly or not), whose vtables are therefore not known",
                        vir::ast_util::path_as_friendly_rust_name(k),
                        if *atomic { "atomicity" } else { "no unwinding" },
                    ),
                    notes: vec![],
                    function: String::new(),
                    context: String::new(),
                });
            }
        }
    }
    let mut by_source: HashMap<Instance<'tcx>, Vec<(Instance<'tcx>, Span)>> = HashMap::new();
    for (c, r, sp) in marks.iter() {
        if let Some(c) = c {
            by_source.entry(*c).or_default().push((*r, *sp));
        }
    }
    // (the trait methods that a reliance point of this crate's code calls through `dyn`: taken
    // before the impl methods below are followed only to find out what they would do)
    let virtual_relied: Vec<(DefId, bool)> = cx.virtual_relied.iter().copied().collect();
    // What a crate that imports this one needs to know about calls through `dyn` values: which
    // impl methods in this crate's list would break what Verus relies on if a call through a
    // `dyn` value in code of another crate reached them, and which trait methods this crate
    // calls through `dyn` where Verus relies on no unwinding.
    let mut dyn_facts =
        DynFacts { complete: true, unknown: vec![], problems: vec![], relied: vec![] };
    {
        let mut keys: Vec<DefId> = cx
            .impls_of
            .keys()
            .chain(cx.param_vtable.keys())
            .copied()
            .filter(|m| tcx.trait_of_assoc(*m).is_some())
            .collect();
        keys.sort_by_cached_key(|m| tcx.def_path_hash(*m));
        keys.dedup();
        for m in keys {
            let Some(k) = path_of(tcx, verus_items, m) else {
                dyn_facts.complete = false;
                continue;
            };
            for (i, ienv) in cx.impls_with_env(m) {
                for atomic in [false, true] {
                    let problem = match cx.follow_impl_in(ienv, i, atomic) {
                        Ok(reached) => {
                            // the findings that relying on the instances would give
                            let mut seen = HashSet::new();
                            let mut work = reached;
                            let mut found = None;
                            while let Some(r) = work.pop() {
                                if !seen.insert(r) {
                                    continue;
                                }
                                if let Some(f) = conditional.get(&r).and_then(|v| v.first()) {
                                    found = Some(f.msg.clone());
                                    break;
                                }
                                work.extend(by_source.get(&r).into_iter().flatten().map(|x| x.0));
                            }
                            found
                        }
                        Err((what, chain)) => Some(if chain.len() > 1 {
                            format!("{what} (`{}`)", chain.join("` calls `"))
                        } else {
                            what
                        }),
                    };
                    if let Some(p) = problem {
                        dyn_facts.problems.push(VtableProblem {
                            trait_method: k.clone(),
                            instance: format!("{i}"),
                            problem: p,
                            atomic_only: atomic,
                        });
                        break;
                    }
                }
            }
        }
        // (the vtables that the reading could not list)
        if cx.unread_all.is_some() {
            dyn_facts.complete = false;
        }
        let mut unread: Vec<DefId> = cx.unread.keys().copied().collect();
        unread.sort_by_cached_key(|m| tcx.def_path_hash(*m));
        for m in unread {
            match path_of(tcx, verus_items, m) {
                Some(k) => dyn_facts.unknown.push(k),
                None => dyn_facts.complete = false,
            }
        }
        let mut relied = virtual_relied;
        relied.sort_by_cached_key(|(m, a)| (tcx.def_path_hash(*m), *a));
        for (m, a) in relied {
            match path_of(tcx, verus_items, m) {
                Some(k) => dyn_facts.relied.push((k, a)),
                None => dyn_facts.complete = false,
            }
        }
    }
    // the instances that a reliance point reaches, to a fixpoint
    {
        let mut relied: HashMap<Instance<'tcx>, Span> = HashMap::new();
        let mut work: Vec<(Instance<'tcx>, Span)> =
            marks.iter().filter(|m| m.0.is_none()).map(|m| (m.1, m.2)).collect();
        while let Some((i, sp)) = work.pop() {
            if relied.contains_key(&i) {
                continue;
            }
            relied.insert(i, sp);
            work.extend(by_source.get(&i).into_iter().flatten().copied());
        }
        let mut keys: Vec<_> = conditional.keys().copied().collect();
        keys.sort_by_cached_key(|i| format!("{i}"));
        for k in keys {
            let Some(sp) = relied.get(&k) else { continue };
            let of_param = rustc_middle::ty::TypeVisitableExt::has_param(&k.args);
            for mut f in conditional.remove(&k).unwrap() {
                f.notes.push((*sp, format!("this relies on `{k}` not unwinding")));
                // (an instance with a type parameter among its arguments stands for the
                // instances of its function: merged with theirs like an identity finding)
                if of_param {
                    identity_findings.push(f);
                } else {
                    findings.push(f);
                }
            }
        }
    }
    // The list is incomplete where a function has no MIR or an inlined callee cannot be
    // resolved: the instances that such code runs are missing. Instances that code which Verus
    // does not verify makes are trusted (only verified code counts), so this fails only where
    // the code is verified: a verified function whose MIR is missing (the instances of verified
    // functions that it runs could rely on no unwinding) and an inlined verified callee
    // that cannot be resolved.
    let incomplete = mono.is_incomplete();
    for &inst in mono.missing_mir.iter().filter(|_| incomplete) {
        let def = inst.def_id();
        if facts_of(tcx, verus_items, table, def).is_some_and(|f| is_verified(def, f)) {
            let span = mono.users_of(inst).first().map(|u| u.span);
            findings.push(DropFinding {
                span: span.unwrap_or(tcx.def_span(def)),
                msg: format!(
                    "the code of the verified function `{}` (instance `{inst}`) is not available (its MIR is missing from its crate's metadata), so its drops cannot be checked",
                    tcx.def_path_str(def)
                ),
                notes: vec![],
                function: format!("{inst}"),
                context: String::new(),
            });
        }
    }
    for u in mono.unresolved_inlined.iter() {
        if facts_of(tcx, verus_items, table, u.callee).is_some_and(|f| is_verified(u.callee, f)) {
            findings.push(DropFinding {
                span: u.span,
                msg: format!(
                    "the verified function `{}`, inlined here, cannot be checked: its type arguments cannot be resolved (in `{}`)",
                    tcx.def_path_str(u.callee),
                    u.host
                ),
                notes: vec![],
                function: u.host.to_string(),
                context: String::new(),
            });
        }
    }
    for (host, callee, span) in findings_extra_unresolved {
        findings.push(DropFinding {
            span,
            msg: format!(
                "the verified function `{}`, inlined here, cannot be checked: its type arguments cannot be resolved (in `{host}`)",
                tcx.def_path_str(callee)
            ),
            notes: vec![],
            function: format!("{host}"),
            context: String::new(),
        });
    }
    // The findings of the identity instances stand for every instance of their function: one that
    // an instance of the crate shows too (the same place and message, up to the note that names
    // the instance) is reported once, as the instance's
    {
        let key = |f: &DropFinding| (f.span, without_instance_note(&f.msg));
        let seen: HashSet<_> = findings.iter().map(key).collect();
        let mut added = HashSet::new();
        findings.extend(identity_findings.into_iter().filter(|f| {
            let k = key(f);
            !seen.contains(&k) && added.insert(k)
        }));
    }
    // A problem that a crate recorded is reported once: where this crate's own check reaches the
    // same one (the same place, instance, context and message, up to the crate's name in paths),
    // only the recorded error is kept. Anything that differs in one of these stays.
    {
        let sm = tcx.sess.source_map();
        let recorded = table.recorded();
        if !recorded.is_empty() {
            // (a function that the crate re-exports through another crate has that crate's name in
            // the importer's paths: the names of all crates are left out of both sides)
            let names: Vec<String> =
                tcx.crates(()).iter().map(|c| tcx.crate_name(*c).to_string()).collect();
            let strip =
                |s: &str| names.iter().fold(s.to_string(), |s, n| without_crate_prefix(&s, n));
            findings.retain(|f| {
                if f.function.is_empty() {
                    return true;
                }
                let loc = sm.span_to_diagnostic_string(f.span);
                // (a function that this crate instantiates is `f::<u8>` here, and `f` or `f::<T>`
                // in the crate that recorded the problem: its generic arguments are left out, and
                // so is the note that names the instance)
                !recorded.iter().any(|r| {
                    r.location == loc
                        && r.context == f.context
                        && without_generic_args(&strip(&r.function))
                            == without_generic_args(&strip(&f.function))
                        && strip(&r.reason).starts_with(&without_instance_note(&strip(&f.msg)))
                })
            });
        }
    }
    // the same finding for several instances that share a span: once each
    let mut seen = HashSet::new();
    findings.retain(|f| seen.insert((f.span, f.msg.clone())));
    findings.sort_by_key(|f| (f.span.lo(), f.span.hi()));
    let mut t: Vec<_> = cx.trusted.iter().cloned().collect();
    t.sort();
    let mut summary = String::new();
    if verbose {
        summary = format!(
            "note: --check-drops: {} mono fn items, {} checked instances, {} callee bodies followed\n",
            mono.instances.len(),
            nchecked,
            cx.followed
        );
        if !t.is_empty() {
            summary += &format!("note: --check-drops trusts the Drop impls of: {}\n", t.join(", "));
        }
        for p in dyn_facts.problems.iter() {
            summary += &format!(
                "note: --check-drops: the vtable method `{}` of `{}` is not safe where Verus relies on {}: {}\n",
                p.instance,
                vir::ast_util::path_as_friendly_rust_name(&p.trait_method),
                if p.atomic_only { "atomicity" } else { "no unwinding" },
                p.problem
            );
        }
        if let Some(why) = &cx.unread_all {
            summary += &format!(
                "note: --check-drops: the vtables of this crate are not known for any trait: {why} may hold one that the check could not read\n"
            );
        }
        let mut unread: Vec<(String, &String)> =
            cx.unread.iter().map(|(m, w)| (tcx.def_path_str(*m), w)).collect();
        unread.sort();
        for (m, why) in unread {
            summary += &format!(
                "note: --check-drops: the vtables of this crate for `{m}` are not known: {why} may hold one that the check could not read\n"
            );
        }
        summary += &format!(
            "note: --check-drops: calls through `dyn` values: {} trait methods relied on here (imported crates: {}), {} impl methods with a problem here (imported crates: {}), imported facts complete: {}\n",
            dyn_facts.relied.len(),
            table.dyn_facts().relied.len(),
            dyn_facts.problems.len(),
            table.dyn_facts().problems.len(),
            table.dyn_facts().complete
        );
    }
    CheckResult { findings, summary, dyn_facts }
}

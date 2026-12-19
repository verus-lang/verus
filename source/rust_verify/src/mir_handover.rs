//! The hand-over check: verified code must not hand a raw pointer to code that Verus does not
//! verify, unless that code takes a permission or claims `#[verifier::writes_no_tracked_memory]`.
//!
//! Verus tracks the contents of memory behind raw pointers through permissions
//! (`vstd::raw_ptr::PointsTo`, the permission of a `PCell` or `PAtomicU64`). A function whose body
//! Verus does not verify (an `external_body` function or impl method, a function with an
//! `assume_specification`, a `Drop` impl or trait impl outside `verus!`) and that gets a raw
//! pointer can write through it. If the pointer points to memory that verified code holds a
//! permission for, Verus keeps assuming the old contents:
//!
//! ```ignore
//! #[verifier::external_body]
//! fn write_through(p: *mut u8) { unsafe { *p = 7; } }
//! ...
//! ptr_mut_write(p, Tracked(&mut perm), 5);
//! write_through(p);
//! let v = ptr_mut_read(p, Tracked(&mut perm));
//! assert(v == 5); // verifies; the program reads 7
//! ```
//!
//! Verus cannot tell where a raw pointer points, so it cannot check at the call that the code
//! leaves tracked memory alone. Instead, this pass rejects handing a raw pointer to such code,
//! except to code that takes a permission (a parameter whose own type is `Tracked<P>`,
//! `Tracked<&P>` or `Tracked<&mut P>` for one of vstd's permission types, such as
//! `Tracked<&mut PointsTo<T>>`: it is trusted to write tracked memory only through the
//! permissions it takes) or that claims the trusted attribute
//! `#[verifier::writes_no_tracked_memory]` (through the raw pointers that it is handed it writes
//! no memory that a permission tracks, and it hands them to no other such code).
//!
//! A value hands a raw pointer if its type holds one: in a field, a type argument, a tuple, an
//! array, behind a reference, as a std `NonNull`; a closure by its captures; a
//! future by its `Output`; a `dyn` value always (it hides its type, so code that gets it can cast
//! its data pointer back to that type and read a raw pointer or a vstd cell or atomic from it,
//! whatever its trait says); and a callable value (a function item, closure) by its signature (the
//! code could call it and get a raw pointer, or have it write one into a place). (Std's own
//! parameter types are the exception for `dyn`: std cannot name the hidden type.) The pass checks,
//! in the MIR of each verified executable function and of the closures and async blocks in it,
//! where such a value passes to code that Verus does not verify:
//!
//! - a call's arguments: direct calls, trait methods (with the impl that the call selects),
//!   operators and implicit calls (`Deref`, `Index`, ...), calls of closures and function values;
//!   a call through a `dyn` value, or of a trait method whose impl is not known at the call,
//!   counts by the arguments that the impl gets (other than `Self` and the trait's type
//!   arguments, which the coercion to `dyn` and the callers check);
//! - the references to places that such code returns (`-> &'static mut *mut u8`: verified code
//!   could store a raw pointer there, where that code may read it later), also from a function
//!   that takes a permission or claims `writes_no_tracked_memory` (unless it claims
//!   `#[verifier::returns_permission_place]`: its result's reference points into memory that a
//!   permission argument tracks, and what the referent lends is checked), and the results of
//!   function values;
//! - the callbacks (closures and functions of verified code, function pointers, `dyn Fn`) that
//!   such code gets, whose parameters lend a place (it may call them with a place of its own) or
//!   whose results lend one (a value that the code now owns, which it may change so that verified
//!   code gets a place from it), and the same for the methods of its bounds, whose own type
//!   parameters count as lending wherever they occur (except in std's own impl, for a `Self` and
//!   trait arguments that are std's types only: `T: Hash` with `T = u8`);
//! - a `Drop` impl that takes a permission or claims `writes_no_tracked_memory` gets `&mut self`,
//!   an out-parameter: the places that it can give back are checked as for a call. One function
//!   checks every site where such code runs (a call, an impl that a bound or a `dyn` value
//!   selects, a function value, a drop);
//! - the `Drop` impls that a drop runs (also on unwinding paths, and the drops of a future's
//!   state);
//! - the impls that a call's trait bounds select for its type arguments, where a type argument
//!   holds a raw pointer (`T: Tr` with `T = Holder`, for a `Holder` with a raw-pointer field and
//!   an `external_body` impl method, or where an associated type that a type argument supplies
//!   holds one), and the impls that the bounds of the bounds' associated types select
//!   (`type Out: Sink`); the same for a verified generic function that a function value runs
//!   (`apply(show_it::<Holder>, h)`) and a verified generic `Drop` impl that a drop runs; the impls that a `dyn` value runs, where the value is made (`&h as &dyn Tr`,
//!   and `&h as &dyn Tr<*mut u8>`), and that an opaque type (`-> impl Tr`) runs, where it is
//!   defined; making a `dyn Any` or `dyn Error` value, which can be downcast back to its type,
//!   of a type that holds a raw pointer;
//! - statics whose type holds a raw pointer (verified code could store one in it).
//! - a verified `Drop` impl of a type that lends a place (`lends`, with each type parameter of the
//!   impl counted as lending): its `&mut self` may be a value that trusted code owned and changed.
//!
//! std is judged by its declared parameter types: it is parametric in its own type parameters
//! (it writes through no raw pointer that it gets through them, also from the methods of their
//! bounds, and hands such values only back to verified code), its impls for raw pointer types of
//! `PartialEq`, `PartialOrd`, `Ord`, `Hash`, `Clone`, `Debug` and `fmt::Pointer`, and its `Drop`
//! impls, write through no raw pointer, and a reference that a std function returns points into
//! memory that its arguments reach. A std function with a raw pointer in a declared parameter
//! type (`<*mut T>::is_null`) counts as code that Verus does not verify; vstd claims
//! `writes_no_tracked_memory` for those that it specifies and that write through none.
//!
//! In generic code, the pass computes a summary for each verified function: the type parameters
//! whose values its body hands to code that Verus does not verify (other than std), directly or
//! through the verified functions that it calls (a fixpoint over the crate's uses of verified
//! functions, after all bodies are checked). A use that instantiates a summarised type parameter
//! with a type that holds a raw pointer is rejected. The summaries are derived from verified
//! bodies, so they add no assumption; they are exported with the functions
//! (`FunctionAttrsX::type_params_handed_to_unverified`), so they hold across crates.
//!
//! A second summary records the places that code which takes a permission or claims
//! `writes_no_tracked_memory` can give verified code (results, the parameters and results of
//! callbacks and of methods of bounds, the referents of `&mut` arguments, the values that it owns
//! or chooses the type of) as types in the function's own type parameters (`LentTy`, exported as
//! `FunctionAttrsX::raw_ptr_lent_types`). A use substitutes its type arguments and applies the
//! measure of the direct check (`lends`) to each, and a type that still mentions the caller's
//! type parameters goes into the caller's summary. A trusted method that a bound selects is read
//! with the stand-in for its own type parameters instead, since the code that calls it chooses
//! them. Across crates, a type that the exported entry does not describe (a projection, an opaque
//! type, a `dyn` or function type) counts as lending. A call that
//! the caller's callers resolve (a method of a type parameter's bound, a value of a type
//! parameter `F: Fn(..)`) is checked where they instantiate the bound, as the impl that it
//! selects (see above).
//!
//! Where no caller can check the code that runs (the `Drop` impl of a generic type that a drop
//! runs, the impls behind a coercion to `dyn` or an opaque type, the impl that a call through a
//! `dyn` value runs, the impls of a callee's bounds, and the drop glue of its type arguments),
//! the type parameters of the calling function that the type mentions go into its summary if
//! that code would hand a raw pointer to code that Verus does not verify. That also covers a
//! type parameter that the calling function passes on to a generic function. A verified impl method that such a bound selects, where its own type
//! arguments are not known, adds those type parameters to the summary if its own summary has
//! one of its own type parameters (and is rejected if the type holds a raw pointer).
//!
//! A function that claims `#[verifier::only_runs_its_closure]` (vstd's `thread::spawn` and
//! `JoinHandle::join`) moves its closure to a new thread, runs it and returns its result, and
//! keeps nothing: its closure argument is a callable whose parameters and result are checked as
//! for a callback, not a value that it owns, and a handle that it returns or consumes stands for
//! that result.
//!
//! A type marked `#[verifier::holds_raw_ptr]` (vstd's `PPtr`, an address with a type, and its
//! cells and atomics, whose contents a permission tracks and which code can write through a
//! shared reference) counts as holding a raw pointer. The marker adds no trust: it only makes the
//! check reject more.
//!
//! Every type that the pass measures is normalized to any depth first (a field that is a
//! projection, a projection through an associated type's bounds, an opaque type that a verified
//! function defines); a type that it cannot normalize counts as lending.
//!
//! Three assumptions remain, all about code that Verus does not verify (tcb.md lists them and
//! the cases that this pass does not cover). Code that takes a permission or claims
//! `writes_no_tracked_memory` writes memory that a permission tracks only through the permissions
//! that it takes, and makes the pointers that it is handed reachable to no other code that Verus
//! does not verify (it keeps them in no static or global, builds no value whose type has
//! verified code, unless it got it from verified code, and calls no verified function by name or
//! syntax with such a value). Other code writes such memory only through pointers that verified code handed it or
//! that it read from places where verified code stored them, never through a pointer that it
//! makes from an integer or from a reference into memory that a permission tracks. And no such
//! code makes a pointer from an integer, whatever its origin (addresses that verified code hands
//! it, `p as usize` and `p.addr()`, are not checked), except through a function that takes a
//! permission for the address (vstd's `with_exposed_provenance`, which takes the `IsExposed`
//! token). The first assumption covers what this pass cannot see: trusted code that builds a value
//! whose type has verified code, or a `dyn` value, and runs it, and trusted code that keeps
//! a pointer where other code reads it.
//!
//! The MIR this pass reads is the one Verus builds for lifetime checking (as `mir_drops`'s), which
//! has no ghost variables; calls of spec and proof functions, which do not run, are skipped.

use crate::verus_items::{BuiltinTypeItem, VerusItem, VerusItems};
use rustc_hir::def::DefKind;
use rustc_middle::mir::{Body, CastKind, Operand, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    GenericArgsRef, Instance, InstanceKind, Mutability, TraitRef, Ty, TyCtxt, TyKind, TypeFoldable,
    TypeVisitableExt, TypingEnv, Unnormalized,
};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;
use vir::ast::{Krate, Mode, Path, RawPtrLentTy};

pub(crate) struct HandoverFinding {
    pub span: Span,
    pub msg: String,
    pub help: &'static str,
}

/// The help text for a pointer that verified code hands over
const HELP: &str = "pass the pointer's permission to the function, or, if the function writes through the raw pointers it is handed no memory that a permission tracks (only memory it allocated, for example), mark it `#[verifier::writes_no_tracked_memory]`, a trusted claim";

/// The help text for a place that code returns to verified code
const HELP_RESULT: &str = "if the result is a reference into memory that a permission argument of the function tracks, mark the function `#[verifier::returns_permission_place]`, a trusted claim; otherwise return no reference to a place that holds a raw pointer";

/// The help text for a place that code gives to verified code other than through its result
const HELP_CALLBACK: &str = "give the function no callback, out-parameter, by-value argument or bound whose type or methods take or hold a reference to a place that holds a raw pointer";

/// The help text for a function value whose result lends a place
const HELP_FN_VALUE: &str = "call a function that Verus verifies, or return no reference to a place that holds a raw pointer";

/// The help text for a verified `Drop` impl of a type that lends a place
const HELP_DROP: &str = "give the type no field that holds or lends a place that holds a raw pointer (a `&mut` to one, `Option<&'static mut *mut u8>`, a `dyn` value), or implement `Drop` outside `verus!` (`#[verifier::external]`), where Verus does not verify it";

/// The help text for a claim on a function that takes no permission
const HELP_CLAIM: &str =
    "pass a permission to the function (`Tracked<&mut PointsTo<T>>`), or remove the claim";

/// The help text for a claim `only_runs_its_closure` on a function that takes no closure or handle
const HELP_CLAIM_RUNS: &str = "remove the claim: it is only for a function that takes a closure and runs it on a new thread (vstd's `thread::spawn`), or consumes a handle and returns the closure's result (`JoinHandle::join`)";

/// Why a use is rejected, with the help for it
pub(crate) struct Why {
    msg: String,
    help: &'static str,
}

type R = Result<(), Why>;

/// How deep `check_impl`, `check_instantiation` and `check_drop_glue` nest before they fail
const MAX_DEPTH: usize = 8;

/// Is `ty` a reference to a `Context`?
fn is_context_ref<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, inner, _)
        if matches!(inner.kind(), TyKind::Adt(adt, _)
            if tcx.is_lang_item(adt.did(), rustc_hir::attrs::lang_items::LangItem::Context)))
}

/// Does the place only dereference its local, or take the pointer field of a `ResumeTy` (no
/// other field, no index)?
fn only_derefs<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    pl: &rustc_middle::mir::Place<'tcx>,
) -> bool {
    pl.projection.iter().enumerate().all(|(i, e)| match e {
        rustc_middle::mir::ProjectionElem::Deref => true,
        rustc_middle::mir::ProjectionElem::Field(..) => {
            let base =
                rustc_middle::mir::Place::ty_from(pl.local, &pl.projection[..i], body, tcx).ty;
            matches!(base.kind(), TyKind::Adt(adt, _)
                if tcx.is_lang_item(adt.did(), rustc_hir::attrs::lang_items::LangItem::ResumeTy))
        }
        _ => false,
    })
}

/// The locals of a `visit_*` that are in `fam` (a use, not a `StorageLive`/`StorageDead`)
struct Mentions<'a> {
    fam: &'a HashSet<rustc_middle::mir::Local>,
    hit: bool,
}

impl<'tcx> rustc_middle::mir::visit::Visitor<'tcx> for Mentions<'_> {
    fn visit_local(
        &mut self,
        local: rustc_middle::mir::Local,
        context: rustc_middle::mir::visit::PlaceContext,
        _: rustc_middle::mir::Location,
    ) {
        if !matches!(context, rustc_middle::mir::visit::PlaceContext::NonUse(_))
            && self.fam.contains(&local)
        {
            self.hit = true;
        }
    }
}

/// The message of a finding (`what` says how the pointer is handed over)
fn err<A>(what: &str) -> Result<A, Why> {
    err_with(HELP, what)
}

fn err_with<A>(help: &'static str, what: &str) -> Result<A, Why> {
    Err(Why {
        msg: format!(
            "Verus does not support {what}: that code could write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`), and Verus would keep assuming the old contents"
        ),
        help,
    })
}

/// A place that code that Verus does not verify returns to verified code (`what`)
fn err_place<A>(what: &str) -> Result<A, Why> {
    err_with(HELP_RESULT, what)
}

/// A place that code that Verus does not verify gives to verified code other than through its
/// result (`what`)
fn err_callback<A>(what: &str) -> Result<A, Why> {
    err_with(HELP_CALLBACK, what)
}

/// What the code that a call runs may do with the raw pointers that verified code hands it
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum HandedTo {
    /// a body that Verus verifies: it writes through a raw pointer only with a permission, and
    /// hands pointers on only where this pass checks it
    Verified,
    /// it claims `#[verifier::writes_no_tracked_memory]` (trusted), or it takes a permission
    /// (then the assumption is that it writes tracked memory only through the permissions that
    /// it takes)
    Trusted,
    /// std (or Verus's builtin items): parametric in its own type parameters; raw pointers in
    /// its declared parameter types count
    Std,
    /// any other code that Verus does not verify
    Unverified,
}

/// How `holds` counts the types that this pass cannot inspect (type parameters, projections,
/// opaque types, `dyn`, closures)
#[derive(Clone, Copy, PartialEq, Eq)]
enum Unknown {
    /// as holding no raw pointer (std's declared parameter types, in which std's own type
    /// parameters do not count)
    No,
    /// as holding one
    Yes,
    /// as holding one, except the calling function's own type parameters (and projections on
    /// them that rustc cannot normalize): its callers check them where they instantiate them
    ExceptParams,
}

/// What this pass knows about a function of the VIR crate
#[derive(Clone, Copy)]
struct FunInfo {
    exec: bool,
    external_body: bool,
    /// an `assume_specification` of the function: the function's body is not verified
    proxy: bool,
    has_body: bool,
    claims_no_tracked_writes: bool,
    /// `#[verifier::returns_permission_place]`
    claims_permission_place: bool,
    /// `#[verifier::only_runs_its_closure]`
    claims_only_runs_closure: bool,
}

/// What the pass records about the type parameters of verified functions while it checks their
/// bodies, for the summaries (see the module comment)
#[derive(Default)]
struct HandFacts<'tcx> {
    /// the type parameters (by index) whose values each function's body hands to code that Verus
    /// does not verify (other than std)
    direct: HashMap<DefId, BTreeSet<u32>>,
    /// the types (in each function's type parameters) that its body gets from code that Verus
    /// does not verify and that may lend a place (the lending summaries)
    lent: HashMap<DefId, Vec<LentTy<'tcx>>>,
    /// the uses of verified functions with their type arguments
    uses: Vec<HandUse<'tcx>>,
}

/// An entry of a lending summary: a type that a function gets from code that Verus does not
/// verify (the result of a call, the parameter of a callback or of a method of a bound, the
/// referent of a `&mut` argument, a value that such code owns or chooses the type of), written in
/// the function's type parameters. A use of the function substitutes its type arguments and
/// applies the measure of the direct check, `lends`, to the result (`lent_at_use`).
#[derive(Clone, PartialEq, Eq, Debug)]
struct LentTy<'tcx> {
    ty: Ty<'tcx>,
    /// sets of the function's type parameters that stand for types that an imported summary does
    /// not describe: each instantiating type that hands a raw pointer or lends a place counts
    /// (`RawPtrLentTy::Opaque`)
    opaque: Vec<BTreeSet<u32>>,
    /// every use is rejected (`RawPtrLentTy::Lends`)
    always: bool,
}

/// A call (or other use) of a verified function
struct HandUse<'tcx> {
    span: Span,
    /// the function whose body has the use (for a closure, the function that defines it)
    caller: DefId,
    /// the body that has the use (the function, or a closure or async block in it)
    body: DefId,
    callee: DefId,
    /// all the use's generic arguments, which the lending summary's types are instantiated with
    cargs: GenericArgsRef<'tcx>,
    /// for type arguments that hold a raw pointer or mention the caller's type parameters: the
    /// index, whether it holds one, the type, and the caller's type parameters that it mentions
    args: Vec<(u32, bool, String, BTreeSet<u32>)>,
    /// the index from which the callee's type arguments are not known here (the method's own
    /// ones, for a method of an impl that a bound selects)
    unknown_from: Option<u32>,
    /// for such a use, the type arguments that select the impl
    inst: Inst,
}

/// What the type arguments that select the code behind a site tell the check of that code
#[derive(Clone, Default)]
struct Inst {
    /// some type holds a raw pointer, for sure
    raw: bool,
    /// the type parameters of the calling function that the types mention
    params: BTreeSet<u32>,
}

struct Cx<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    verus_items: &'a VerusItems,
    funs: HashMap<Path, FunInfo>,
    /// the summaries of the functions of other crates, as they exported them (a function that is
    /// not in the map, or whose crate computed none, counts as handing every type parameter)
    imported_hands: HashMap<Path, Vec<u32>>,
    /// the lending summaries of the functions of other crates (a function that is not in the
    /// map counts as lending through every type parameter)
    imported_lent: HashMap<Path, Vec<LentTy<'tcx>>>,
    path_of: &'a dyn Fn(DefId) -> Path,
    /// Whether the crate being compiled is vstd as the `--is-core` build compiles it (vstd as a
    /// module `vstd` of the local crate)
    compiling_vstd_as_core: bool,
    /// the body being checked (a function, or a closure or async block in one)
    body_id: DefId,
    /// the span of the site being checked (for the uses that the summaries check later)
    span: std::cell::Cell<Span>,
    facts: std::cell::RefCell<HandFacts<'tcx>>,
    /// How many `dyn` types' method signatures `holds` is inside (to bound the walk)
    dyn_method_depth: std::cell::Cell<u32>,
    /// Whether `holds` counts a `dyn` type by its traits (inside `dyn_holds_by_traits`) and not as
    /// the worst case
    dyn_by_traits: std::cell::Cell<bool>,
    /// Whether `holds` is measuring the signature of a trait method that a bound selects: a std
    /// datatype that hides a pointer there (`Future::poll`'s `&mut Context`, `Debug::fmt`'s
    /// `&mut Formatter`) is a value that std or the caller gives the impl, not one that verified
    /// code hands on
    in_bound_signature: std::cell::Cell<bool>,
    /// Which std datatypes hide a type-erased pointer (`std_hides_pointer`)
    erasing: std::cell::RefCell<HashMap<Ty<'tcx>, bool>>,
    /// The futures whose state `check_drop_glue` is walking (a recursive `async fn`'s future
    /// holds its own type, boxed)
    drop_coroutines: std::cell::RefCell<HashSet<Ty<'tcx>>>,
}

/// The largest lending entry (in type nodes) and the most entries per function that
/// `finish_lent` keeps: a function that calls itself with ever larger types
const LENT_TYPE_LIMIT: usize = 64;
const LENT_ENTRY_LIMIT: usize = 256;

/// The crate numbers of the standard library's crates (`core`, `alloc`, `std`) and of Verus's
/// builtin crate. Each is identified by an item that only it defines, not by its name: any crate
/// can be compiled with `--crate-name core`.
fn std_crates<'tcx>(tcx: TyCtxt<'tcx>) -> [Option<rustc_span::def_id::CrateNum>; 4] {
    let lang = tcx.lang_items();
    let krate = |d: Option<DefId>| d.map(|d| d.krate);
    [
        krate(lang.sized_trait()),
        krate(lang.owned_box()),
        krate(lang.start_fn()),
        krate(
            tcx.get_diagnostic_item(rustc_span::Symbol::intern(
                BUILTIN_IDENTIFYING_DIAGNOSTIC_ITEM,
            )),
        ),
    ]
}

/// A diagnostic item that only Verus's builtin crate defines
const BUILTIN_IDENTIFYING_DIAGNOSTIC_ITEM: &str = "verus::verus_builtin::admit";

/// Is `did` std's (of `core`, `alloc` or `std`, or of a crate that they depend on, such as
/// `hashbrown`), or of Verus's builtin crate?
fn is_std_or_builtin<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> bool {
    let std = std_crates(tcx);
    let mut krate = did.krate;
    // (a crate that std depends on was loaded as a dependency of a std crate)
    for _ in 0..16 {
        if std.contains(&Some(krate)) {
            return true;
        }
        if krate == rustc_span::def_id::LOCAL_CRATE {
            return false;
        }
        match tcx.extern_crate(krate) {
            Some(e) if e.dependency_of != rustc_span::def_id::LOCAL_CRATE => {
                krate = e.dependency_of
            }
            _ => return false,
        }
    }
    false
}

/// Is `did` an executable function (not a spec or proof function, which do not run, nor the
/// `VERUS_SPEC__` method that holds the specification of a trait method declaration)?
fn is_exec_fn<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> bool {
    if tcx.opt_item_name(did).is_some_and(|n| n.as_str().starts_with(vir::def::VERUS_SPEC)) {
        return false;
    }
    #[allow(deprecated)]
    let attrs = tcx.get_all_attrs(did);
    crate::attributes::get_mode(Mode::Exec, attrs) == Mode::Exec
}

/// Is `g` a method of std's impl of a trait for a raw pointer type (`*const T`, `*mut T`,
/// `NonNull<T>`): `PartialEq`, `PartialOrd`, `Ord`, `Hash`, `Clone`, `Debug`, `fmt::Pointer`?
/// They compare, hash and format the pointer value, and write through no pointer.
fn std_impl_for_raw_ptr<'tcx>(tcx: TyCtxt<'tcx>, g: DefId) -> bool {
    let Some(imp) = tcx.trait_impl_of_assoc(g) else {
        return false;
    };
    match tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() {
        TyKind::RawPtr(..) => true,
        TyKind::Adt(adt, _) => is_non_null(tcx, adt.did()),
        _ => false,
    }
}

/// Is `did` core's `NonNull` (a raw pointer that verified code makes from a raw pointer)?
fn is_non_null<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> bool {
    tcx.is_lang_item(did, rustc_hir::attrs::lang_items::LangItem::NonNull)
}

/// Is `did` the std item with the diagnostic item `name`?
fn is_diag_item<'tcx>(tcx: TyCtxt<'tcx>, did: DefId, name: &str) -> bool {
    tcx.is_diagnostic_item(rustc_span::Symbol::intern(name), did)
}

/// Is `did` one of std's datatypes that store their contents inline, with no address of their
/// own (no heap allocation, no reference, raw pointer or `dyn` field)? A value of one that code
/// returns is a copy that has moved to the caller: that code keeps no pointer into it. A datatype
/// with an address of its own (`Vec`, `Box`, `Rc`, `HashMap`, ...) is not one: code may have kept
/// a pointer into the memory that the value owns (`Vec<*mut u8>` after `as_mut_ptr()`), so
/// `lends` counts it by its type arguments, like the other std datatypes.
fn is_inline_std_datatype<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> bool {
    use rustc_hir::attrs::lang_items::LangItem;
    [
        LangItem::Option,
        LangItem::Pin,
        LangItem::UnsafeCell,
        LangItem::ManuallyDrop,
        LangItem::MaybeUninit,
    ]
    .iter()
    .any(|l| tcx.is_lang_item(did, *l))
        || ["Result", "Cell", "RefCell", "Mutex", "RwLock", "Atomic"]
            .iter()
            .any(|n| is_diag_item(tcx, did, n))
}

/// Is `tr` std's `Any` or `Error` (whose `dyn` values can be downcast), or a trait with one of
/// them as a supertrait?
fn is_downcast_trait<'tcx>(tcx: TyCtxt<'tcx>, tr: DefId) -> bool {
    let is_any_or_error = |d: DefId| is_diag_item(tcx, d, "Any") || is_diag_item(tcx, d, "Error");
    is_any_or_error(tr)
        || tcx
            .param_env(tr)
            .caller_bounds()
            .into_iter()
            .any(|c| c.as_trait_clause().is_some_and(|t| is_any_or_error(t.skip_binder().def_id())))
}

/// The `Output` of the future of an `async fn` (the opaque type `def_id` with the arguments
/// `args`), from the opaque type's bounds
fn async_fn_future_output<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    args: GenericArgsRef<'tcx>,
) -> Option<Ty<'tcx>> {
    use rustc_middle::ty::{AliasTermKind, ClauseKind};
    let future_output = tcx.lang_items().future_output()?;
    let bounds = tcx.item_bounds(def_id).instantiate(tcx, args).skip_norm_wip();
    bounds.iter().find_map(|clause| match clause.kind().skip_binder() {
        ClauseKind::Projection(pc) => match pc.projection_term.kind {
            AliasTermKind::ProjectionTy { def_id } if def_id == future_output => pc.term.as_type(),
            _ => None,
        },
        _ => None,
    })
}

/// For an unsizing coercion from `from` to `to`, the type that becomes a `dyn` value, and the
/// `dyn` type
fn unsize_source_and_dyn<'tcx>(from: Ty<'tcx>, to: Ty<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    if matches!(to.kind(), TyKind::Dynamic(..)) && !matches!(from.kind(), TyKind::Dynamic(..)) {
        return Some((from, to));
    }
    match (from.kind(), to.kind()) {
        (TyKind::Ref(_, a, _), TyKind::Ref(_, b, _))
        | (TyKind::RawPtr(a, _), TyKind::RawPtr(b, _)) => unsize_source_and_dyn(*a, *b),
        (TyKind::Adt(a1, args1), TyKind::Adt(a2, args2)) if a1.did() == a2.did() => args1
            .types()
            .zip(args2.types())
            .filter(|(x, y)| x != y)
            .find_map(|(x, y)| unsize_source_and_dyn(x, y)),
        _ => None,
    }
}

/// `x` with the projections on `()` (that stands for an unknown `Self`) replaced by `()`
fn fold_unit_projections<'tcx, T: TypeFoldable<TyCtxt<'tcx>>>(tcx: TyCtxt<'tcx>, x: T) -> T {
    let mut folder = rustc_middle::ty::BottomUpFolder {
        tcx,
        ty_op: |t: Ty<'tcx>| match t.kind() {
            TyKind::Alias(_, al)
                if matches!(al.kind, rustc_middle::ty::AliasTyKind::Projection { .. })
                    && al.args.types().next() == Some(tcx.types.unit) =>
            {
                tcx.types.unit
            }
            _ => t,
        },
        lt_op: |l| l,
        ct_op: |c| c,
    };
    x.fold_with(&mut folder)
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    fn typing_env(&self) -> TypingEnv<'tcx> {
        TypingEnv::post_analysis(self.tcx, self.body_id)
    }

    fn normalize(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        self.tcx
            .try_normalize_erasing_regions(self.typing_env(), Unnormalized::new_wip(ty))
            .unwrap_or(ty)
    }

    /// `ty` with the opaque types that verified functions define replaced by their hidden types,
    /// normalized to any depth (fields that are projections, projections through an associated
    /// type's bounds). `None` if rustc cannot normalize it: callers count such a type as lending.
    fn normalized(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let mut ty = ty;
        // (a hidden type may mention further opaque types)
        for _ in 0..4 {
            let revealed = self.reveal_verified_opaques(ty);
            if revealed == ty {
                break;
            }
            ty = revealed;
        }
        self.tcx.try_normalize_erasing_regions(self.typing_env(), Unnormalized::new_wip(ty)).ok()
    }

    /// The stand-in for a type that code chooses and that may lend a place: `&'static mut *mut u8`
    fn lending_place(&self) -> Ty<'tcx> {
        let tcx = self.tcx;
        Ty::new_ref(
            tcx,
            tcx.lifetimes.re_static,
            Ty::new_mut_ptr(tcx, tcx.types.u8),
            Mutability::Mut,
        )
    }

    fn info(&self, g: DefId) -> Option<FunInfo> {
        self.funs.get(&(self.path_of)(g)).copied()
    }

    /// Is `g` a function whose body Verus verifies (of this crate, an executable function with a
    /// body that is not `external_body`; of another crate, one that its crate verified and that
    /// no `assume_specification` specifies)?
    fn is_verified_fn(&self, g: DefId) -> bool {
        match self.info(g) {
            Some(i) => i.exec && !i.external_body && !i.proxy && (i.has_body || !g.is_local()),
            None => false,
        }
    }

    fn is_ghost_wrapper(&self, did: DefId) -> bool {
        matches!(
            self.verus_items.id_to_name.get(&did),
            Some(VerusItem::BuiltinType(BuiltinTypeItem::Ghost | BuiltinTypeItem::Tracked))
        )
    }

    /// Is `did` one of vstd's permission types, the ones that tcb.md lists: `raw_ptr::PointsTo`,
    /// `PointsToRaw`, the `PointsTo` of `PCell`, `PCellMaybeUninit`, `PPtr` and the old `cell`,
    /// and the `Permission*` of the atomics? Another ghost datatype of vstd (`Map`, `Set`), the
    /// tokens `IsExposed` and `Dealloc` (they track no memory) or a datatype of a crate is not a
    /// permission: a function that takes one is not thereby trusted.
    fn is_vstd_permission_type(&self, did: DefId) -> bool {
        let path = (self.path_of)(did);
        // (the vstd crate, as Verus identifies it: `CrateId::Vstd` is the crate that defines the
        // diagnostic item of vstd, imported as vstd or compiled as the crate itself with
        // `--is-vstd`. With `--is-core` vstd is the module `vstd` of the crate being compiled.
        // A module `vstd` of any other crate, or of a crate compiled without `--is-core`, does
        // not count)
        let in_vstd = path.is_vstd_path()
            || (self.compiling_vstd_as_core
                && did.is_local()
                && path.segments.first().is_some_and(|s| s.is_name("vstd")));
        let n = path.segments.len();
        if !in_vstd || n < 2 {
            return false;
        }
        let (m, t) = (&path.segments[n - 2], &path.segments[n - 1]);
        match m.name().map(|m| m.as_str()) {
            Some("raw_ptr") => ["PointsTo", "PointsToRaw"].iter().any(|x| t.is_name(x)),
            Some("pcell" | "pcell_maybe_uninit" | "simple_pptr" | "cell") => t.is_name("PointsTo"),
            Some("atomic") => t.name().is_some_and(|t| t.starts_with("Permission")),
            _ => false,
        }
    }

    /// Does `g` take a permission: a parameter whose own type is `Tracked<P>`, `Tracked<&P>` or
    /// `Tracked<&mut P>` for one of vstd's permission types `P` (`Tracked<PointsToRaw>`, a cell's
    /// permission)? Not a type that has one inside (`Option<Tracked<P>>`, `Vec<Tracked<P>>`,
    /// `Result<_, Tracked<P>>`, a tuple, a struct field) and not a container in the `Tracked`
    /// (`Tracked<Seq<P>>`): a caller can make such a value without a permission.
    fn takes_permission(&self, g: DefId) -> bool {
        let tcx = self.tcx;
        if !matches!(tcx.def_kind(g), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        // (a datatype that is not executable and is `external_body`: identified by these
        // attributes, not by the crate that declares it, since vstd is named `core` in one build)
        let is_permission = |t: Ty<'tcx>| match t.kind() {
            TyKind::Adt(adt, _) => {
                #[allow(deprecated)]
                let attrs = tcx.get_all_attrs(adt.did());
                crate::attributes::get_mode(Mode::Exec, attrs) != Mode::Exec
                    && crate::attributes::get_verifier_attrs_no_check(attrs, None)
                        .is_ok_and(|v| v.external_body)
                    && self.is_vstd_permission_type(adt.did())
            }
            _ => false,
        };
        let sig = tcx.fn_sig(g).instantiate_identity().skip_norm_wip().skip_binder();
        sig.inputs().iter().any(|t| match t.kind() {
            TyKind::Adt(adt, args)
                if matches!(
                    self.verus_items.id_to_name.get(&adt.did()),
                    Some(VerusItem::BuiltinType(BuiltinTypeItem::Tracked))
                ) =>
            {
                // (the permission itself or one reference to it, not a container of one)
                args.types().any(|mut x| {
                    if let TyKind::Ref(_, inner, _) = x.kind() {
                        x = *inner;
                    }
                    is_permission(x)
                })
            }
            _ => false,
        })
    }

    /// Does `g` claim `#[verifier::returns_permission_place]`: the reference that its result is
    /// points into memory that a permission argument of `g` tracks, so that verified code reaches
    /// what it stores there only through that permission? Neither a permission argument nor
    /// `writes_no_tracked_memory` says so by itself.
    fn claims_permission_place(&self, g: DefId) -> bool {
        self.info(g).is_some_and(|i| i.claims_permission_place)
    }

    /// The type of the places that the result of the trusted function `g`, of type `result`, can
    /// let verified code store a raw pointer in, where code that Verus does not verify may read
    /// it later. A function that claims `returns_permission_place` returns a reference to memory
    /// that a permission tracks; the claim says nothing about the places that the referent lends.
    fn trusted_result_ty(&self, g: DefId, result: Ty<'tcx>) -> Ty<'tcx> {
        match self.reference_referent(result) {
            Some(referent) if self.claims_permission_place(g) => referent,
            _ => result,
        }
    }

    /// The type that the reference `ty` points to, or that the reference points to which the
    /// struct `ty` wraps (`SharedReference<'a, T>`)
    fn reference_referent(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let target = |t: Ty<'tcx>| match t.kind() {
            TyKind::Ref(_, referent, _) => Some(*referent),
            _ => None,
        };
        match ty.kind() {
            TyKind::Adt(adt, args) if adt.is_struct() && adt.all_fields().count() == 1 => {
                target(adt.all_fields().next()?.ty(self.tcx, args).skip_norm_wip())
            }
            _ => target(ty),
        }
    }

    /// The parameter types of the callables in `tys` (a closure or function item of verified
    /// code, a function pointer, `dyn Fn`, a type parameter with a `Fn` bound). Code that Verus
    /// does not verify and that gets a callable can call it with a place of its own: if a
    /// parameter type lends a place, verified code could store a raw pointer there.
    fn callback_params(&self, tys: &[Ty<'tcx>]) -> Vec<Ty<'tcx>> {
        let tcx = self.tcx;
        let mut out = vec![];
        // (the code that gets a callable can call it, so its result is a value that the code owns:
        // it may change it so that verified code gets it in a method or a `Drop` impl)
        let sig_params = |sig: rustc_middle::ty::PolyFnSig<'tcx>, out: &mut Vec<Ty<'tcx>>| {
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            out.extend(sig.inputs_and_output.iter().map(|t| self.normalize(t)));
        };
        for a in tys.iter().flat_map(|ty| ty.walk()) {
            let Some(t) = a.as_type() else {
                continue;
            };
            match *t.kind() {
                TyKind::FnPtr(sig_tys, hdr) => sig_params(sig_tys.with(hdr), &mut out),
                TyKind::FnDef(d, fargs) if self.handed_to(d) == HandedTo::Verified => {
                    let sig = tcx.fn_sig(d).instantiate(tcx, fargs.skip_binder()).skip_norm_wip();
                    sig_params(sig, &mut out)
                }
                TyKind::Closure(d, cargs) if self.handed_to(d) == HandedTo::Verified => {
                    sig_params(cargs.as_closure().sig(), &mut out)
                }
                TyKind::Dynamic(preds, ..) => {
                    for p in preds.iter() {
                        if let rustc_middle::ty::ExistentialPredicate::Trait(tr) =
                            tcx.instantiate_bound_regions_with_erased(p)
                            && tcx.is_fn_trait(tr.def_id)
                        {
                            out.extend(tr.args.types().map(|t| self.normalize(t)));
                        }
                        if let rustc_middle::ty::ExistentialPredicate::Projection(pr) =
                            tcx.instantiate_bound_regions_with_erased(p)
                            && let Some(r) = pr.term.as_type()
                        {
                            out.push(self.normalize(r));
                        }
                    }
                }
                TyKind::Param(_) => {
                    for c in tcx.param_env(self.body_id).caller_bounds() {
                        if let Some(c) = c.as_trait_clause() {
                            let tr = tcx.instantiate_bound_regions_with_erased(c).trait_ref;
                            if tcx.is_fn_trait(tr.def_id) && tr.self_ty() == t {
                                out.extend(tr.args.types().skip(1).map(|t| self.normalize(t)));
                            }
                        }
                        // (`F: Fn() -> R`: the bound's `Output`)
                        if let Some(c) = c.as_projection_clause() {
                            let c = tcx.instantiate_bound_regions_with_erased(c);
                            if c.self_ty() == t
                                && let Some(r) = c.term.as_type()
                            {
                                out.push(self.normalize(r));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// The types of the places that a value of type `ty`, handed to code that Verus does not
    /// verify, lets that code write into: the referent of a mutable reference, and of a shared
    /// reference to a value with interior mutability (not inside `Ghost`, `Tracked` or
    /// `PhantomData`). Code that writes a value that lends a place into one (an out-parameter,
    /// `&mut Option<&'static mut *mut u8>`) gives verified code that place.
    fn out_places(&self, ty: Ty<'tcx>, visited: &mut HashSet<Ty<'tcx>>, out: &mut Vec<Ty<'tcx>>) {
        if !visited.insert(ty) {
            return;
        }
        let tcx = self.tcx;
        match ty.kind() {
            TyKind::Ref(_, t, m) => {
                if *m == Mutability::Mut
                    || self.interior_mutable(*t, self.typing_env(), &mut HashSet::new())
                {
                    out.push(self.normalize(*t));
                }
                self.out_places(*t, visited, out);
            }
            TyKind::Adt(adt, args) => {
                if self.is_ghost_wrapper(adt.did()) || adt.is_phantom_data() {
                    return;
                }
                if is_std_or_builtin(tcx, adt.did()) {
                    for t in args.types() {
                        self.out_places(t, visited, out);
                    }
                } else {
                    for f in adt.all_fields() {
                        let f = f.ty(tcx, args).skip_norm_wip();
                        match self.normalized(f) {
                            Some(f) => self.out_places(f, visited, out),
                            // (a field that rustc cannot normalize: a place that lends)
                            None => out.push(self.lending_place()),
                        }
                    }
                }
            }
            TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => {
                self.out_places(*t, visited, out)
            }
            TyKind::Tuple(ts) => {
                for t in ts.iter() {
                    self.out_places(t, visited, out);
                }
            }
            _ => {}
        }
    }

    /// Does `ty` mention only types of std (or Verus's builtin items): no type that verified code
    /// or other code defines, no `dyn`, closure, opaque type or type parameter?
    fn only_std_types(&self, ty: Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        ty.walk().all(|a| match a.as_type().map(|t| *t.kind()) {
            None => true,
            Some(TyKind::Adt(adt, _)) => is_std_or_builtin(tcx, adt.did()),
            Some(
                TyKind::Bool
                | TyKind::Char
                | TyKind::Int(_)
                | TyKind::Uint(_)
                | TyKind::Float(_)
                | TyKind::Str
                | TyKind::Never
                | TyKind::RawPtr(..)
                | TyKind::Ref(..)
                | TyKind::Array(..)
                | TyKind::Slice(_)
                | TyKind::Tuple(_),
            ) => true,
            Some(_) => false,
        })
    }

    /// The types that verified code's impls of the executable methods of the bounds of `g` (with
    /// the generic arguments `gargs`) may get from `g`, which chooses or owns them: the parameter
    /// types other than the receiver (`g` may call the impls that its bounds select with places of
    /// its own), with a method's own type parameters, which `g` chooses, counted as lending (a
    /// place `&'static mut *mut u8`), the results of the methods (values that `g` owns), and the
    /// `Self` of a bound with a method whose receiver `g` can write through (`self`, `&mut self`,
    /// or `&self` on a type with interior mutability): `g` owns a value of that type and may
    /// change it so that it lends a place before it calls the method, or drops it
    fn bound_method_params(
        &self,
        g: DefId,
        gargs: GenericArgsRef<'tcx>,
        callables: &[Ty<'tcx>],
    ) -> Vec<Ty<'tcx>> {
        let tcx = self.tcx;
        let mut out = vec![];
        let lending = self.lending_place();
        for clause in tcx.param_env(g).caller_bounds().into_iter() {
            let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                .instantiate(tcx, gargs)
                .skip_norm_wip();
            let Some(t) = clause.as_trait_clause() else {
                continue;
            };
            let trait_ref = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
            // (under `only_runs_its_closure`, the `Fn` bound of the closure that the function
            // only runs: `places_given_back` checks the closure as a callback)
            if tcx.is_fn_trait(trait_ref.def_id)
                && callables.contains(&self.normalize(trait_ref.self_ty()))
            {
                continue;
            }
            let n_trait = trait_ref.args.len();
            let mut receiver_writable = false;
            for item in tcx.associated_items(trait_ref.def_id).in_definition_order() {
                if !item.is_fn() || !is_exec_fn(tcx, item.def_id) {
                    continue;
                }
                let identity = rustc_middle::ty::GenericArgs::identity_for_item(tcx, item.def_id);
                // (the method's own type parameters are chosen by `g`: any type, one that lends. Each
                // counts as lending wherever it occurs, also only in the method's bounds
                // (`V: Default + DerefMut<Target = *mut u8>`), and whichever impl is selected,
                // except that std's own impl, for a `Self` and trait arguments that are std's types
                // only, runs no verified code: `g` may choose types of its own for the method's
                // type parameters (a hasher), but makes no value whose type has verified code
                // (the first assumption of tcb.md), and std's impl hands their methods
                // only what the `Self` holds, a raw pointer only as an integer: they stand for
                // `()` there (`T: Hash` with `T = u8`: `hash<H: Hasher>`))
                let with_own = |stand_in: Ty<'tcx>| {
                    tcx.mk_args_from_iter(trait_ref.args.iter().chain(
                        identity.iter().skip(n_trait).map(|a| match a.as_type() {
                            Some(_) => stand_in.into(),
                            None => a,
                        }),
                    ))
                };
                let std_impl = trait_ref.args.types().all(|t| self.only_std_types(t))
                    && self
                        .resolved_callee(item.def_id, with_own(lending))
                        .is_some_and(|(d, _)| is_std_or_builtin(tcx, d));
                let stand_in = if std_impl { tcx.types.unit } else { lending };
                if !std_impl && identity.iter().skip(n_trait).any(|a| a.as_type().is_some()) {
                    out.push(lending);
                }
                let method_args = with_own(stand_in);
                let sig = tcx.fn_sig(item.def_id).instantiate(tcx, method_args).skip_norm_wip();
                let sig = tcx.instantiate_bound_regions_with_erased(sig);
                let skip = if item.is_method() { 1 } else { 0 };
                if item.is_method()
                    && let Some(recv) = sig.inputs().first()
                {
                    receiver_writable |= match recv.kind() {
                        TyKind::Ref(_, _, Mutability::Not) => self.interior_mutable(
                            trait_ref.self_ty(),
                            self.typing_env(),
                            &mut HashSet::new(),
                        ),
                        _ => true,
                    };
                }
                // (the result of a method that `g` calls is a value that `g` owns)
                out.extend(sig.inputs().iter().skip(skip).map(|t| self.normalize(*t)));
                out.push(self.normalize(sig.output()));
            }
            if receiver_writable {
                out.push(self.normalize(trait_ref.self_ty()));
            }
        }
        out
    }

    /// The types of the places that the trusted function `g` (with the generic arguments
    /// `gargs`, if known), called with arguments of the types `tys`, can give verified code other
    /// than through its result: through a callback's parameters, an out-parameter, the parameters
    /// of a method of its bounds, or a value that it owns (an argument by value, which it may
    /// change so that verified code gets it as a method's receiver or in a `Drop` impl, or the
    /// `Self` of a bound). The permission or claim covers the pointers that verified code hands
    /// `g`, not what flows back. The type arguments of the call count too: `g` can make values of
    /// them.
    ///
    /// A function that claims `only_runs_its_closure` owns neither its closure argument nor its
    /// handle argument (it moves the closure to a thread, runs it and gives back its result, and
    /// keeps nothing): they count as callables, whose parameters and result are checked as for
    /// any callback, not as values that it owns or makes.
    fn places_given_back(
        &self,
        g: Option<(DefId, GenericArgsRef<'tcx>)>,
        tys: &[Ty<'tcx>],
    ) -> Vec<Ty<'tcx>> {
        let claims = g.is_some_and(|(g, _)| self.claims_only_runs_closure(g));
        // (the argument types that the claim replaces by the callback check: the closures, the
        // handles, and the types that they stand for)
        let mut moved: Vec<Ty<'tcx>> = vec![];
        let mut callables: Vec<Ty<'tcx>> = vec![];
        let mut out = self.callback_params(tys);
        for t in tys {
            self.out_places(*t, &mut HashSet::new(), &mut out);
            if claims && self.is_callable_arg(*t) {
                let t = self.normalize(*t);
                callables.push(t);
                moved.push(t);
                moved.extend(self.callback_params(&[t]));
                continue;
            }
            if claims && self.is_handle(*t) {
                moved.push(self.normalize(*t));
                moved.extend(t.walk().filter_map(|a| a.as_type()).map(|t| self.normalize(t)));
                continue;
            }
            // (a reference points to a place of verified code's, which `out_places` has; any
            // other argument is a value that `g` owns)
            if !matches!(t.kind(), TyKind::Ref(..) | TyKind::RawPtr(..)) {
                out.push(self.normalize(*t));
            }
        }
        if let Some((g, gargs)) = g {
            // (the type arguments of the call: `g` can make values of them, and call the
            // methods of their impls with them)
            out.extend(gargs.types().map(|t| self.normalize(t)).filter(|t| !moved.contains(t)));
            out.extend(self.bound_method_params(g, gargs, &callables));
        }
        out
    }

    /// Does `g` claim `#[verifier::only_runs_its_closure]`?
    fn claims_only_runs_closure(&self, g: DefId) -> bool {
        self.info(g).is_some_and(|i| i.claims_only_runs_closure)
    }

    /// Is a value of type `t` a callable that a function can run: a closure or function item of
    /// verified code, a function pointer, a `dyn Fn`, a type parameter of the function being
    /// checked with a `Fn` bound, or a `Box` of one?
    fn is_callable_arg(&self, t: Ty<'tcx>) -> bool {
        let mut t = t;
        while let TyKind::Adt(adt, args) = t.kind()
            && adt.is_box()
            && let Some(inner) = args.types().next()
        {
            t = inner;
        }
        matches!(
            t.kind(),
            TyKind::FnPtr(..)
                | TyKind::Closure(..)
                | TyKind::FnDef(..)
                | TyKind::Dynamic(..)
                | TyKind::Param(_)
        ) && !self.callback_params(&[t]).is_empty()
    }

    /// Is a value of type `t` a handle that a function consumes: an opaque datatype (an
    /// `external_body` struct of vstd or of the crate, such as vstd's `JoinHandle<Ret>`) by value?
    fn is_handle(&self, t: Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        match t.kind() {
            TyKind::Adt(adt, args) => {
                if is_std_or_builtin(tcx, adt.did()) || args.types().next().is_none() {
                    return false;
                }
                #[allow(deprecated)]
                let attrs = tcx.get_all_attrs(adt.did());
                crate::attributes::get_mode(Mode::Exec, attrs) == Mode::Exec
                    && crate::attributes::get_verifier_attrs_no_check(attrs, None)
                        .is_ok_and(|v| v.external_body)
            }
            _ => false,
        }
    }

    /// The check at every site where the trusted function `g` (generic arguments `gargs`) runs with
    /// arguments of the types `arg_tys` and a result of type `result_ty`: a direct call, an impl
    /// that a bound or a `dyn` value selects, a function value, a `Drop` impl that a drop runs.
    /// The permission or claim covers the pointers that verified code hands `g`, not what flows
    /// back: neither the result nor the places and values that `g` owns or chooses may lend a
    /// place. The types that mention the calling function's type parameters go into its lending
    /// summary; with `inst` (a site that no caller instantiates), they hand its type parameters
    /// as `hands_if_params` says. `via` is the trait reference that selects `g`, if one does.
    fn trusted_callee_runs(
        &self,
        g: DefId,
        gargs: GenericArgsRef<'tcx>,
        arg_tys: &[Ty<'tcx>],
        result_ty: Ty<'tcx>,
        via: Option<&str>,
        inst: Option<&Inst>,
    ) -> R {
        let name = self.tcx.def_path_str(g);
        let result = self.trusted_result_ty(g, result_ty);
        // (under `only_runs_its_closure` a handle that is the result holds only the closure's
        // result, which `places_given_back` checks)
        let handle = self.claims_only_runs_closure(g) && self.is_handle(result_ty);
        let fail_result = || {
            err_place(&match via {
                None => format!(
                    "the result of `{name}`, which Verus does not verify: verified code could store a raw pointer where that code may read it later"
                ),
                Some(via) => format!(
                    "this use of `{via}` here, which may hand a raw pointer to `{name}`, which Verus does not verify and whose result could let verified code store a raw pointer where that code may read it later"
                ),
            })
        };
        if !handle {
            if self.lends(result, false, &mut HashSet::new()) {
                return fail_result();
            }
            if let Some(inst) = inst
                && self.lends(result, true, &mut HashSet::new())
            {
                self.hands_if_params(inst, fail_result)?;
            }
            self.lend_types(&[result]);
        }
        let callbacks = self.places_given_back(Some((g, gargs)), arg_tys);
        let fail_callbacks = || {
            err_callback(&match via {
                None => format!(
                    "this call of `{name}`, which Verus does not verify: it could give verified code a place (through a callback's parameter, an out-parameter, a method of its bounds, a result of these, or a value that it owns: an argument by value, or the receiver of a method of its bounds) where verified code could store a raw pointer that code may read later"
                ),
                Some(via) => format!(
                    "this use of `{via}` here, which may hand a raw pointer to `{name}`, which Verus does not verify and which could give verified code a place (through a callback's parameter, an out-parameter, a method of its bounds, a result of these, or a value that it owns: an argument by value, or the receiver of a method of its bounds) where verified code could store a raw pointer that code may read later"
                ),
            })
        };
        if callbacks.iter().any(|t| self.lends(*t, false, &mut HashSet::new())) {
            return fail_callbacks();
        }
        if let Some(inst) = inst
            && callbacks.iter().any(|t| self.lends(*t, true, &mut HashSet::new()))
        {
            self.hands_if_params(inst, fail_callbacks)?;
        }
        self.lend_types(&callbacks);
        Ok(())
    }

    /// How the function (or closure) `g`, which a call runs, may treat the raw pointers it is
    /// handed
    fn handed_to(&self, g: DefId) -> HandedTo {
        let tcx = self.tcx;
        if tcx.is_closure_like(g) {
            // a closure (or async block) is part of the body that defines it
            let root = tcx.typeck_root_def_id(g);
            return if self.is_verified_fn(root) {
                HandedTo::Verified
            } else {
                HandedTo::Unverified
            };
        }
        // (a constructor runs no code)
        if matches!(tcx.def_kind(g), DefKind::Ctor(..)) {
            return HandedTo::Verified;
        }
        if self.verus_items.id_to_name.contains_key(&g) {
            return HandedTo::Std;
        }
        // (a verified function that takes a permission still hands its other values on)
        if self.is_verified_fn(g) {
            return HandedTo::Verified;
        }
        if self.info(g).is_some_and(|i| i.claims_no_tracked_writes) || self.takes_permission(g) {
            return HandedTo::Trusted;
        }
        if is_std_or_builtin(tcx, g) {
            return HandedTo::Std;
        }
        HandedTo::Unverified
    }

    /// The hidden type of the opaque type `def_id` with the arguments `args`, if a function that
    /// Verus verifies defines it (`-> impl Tr`)
    fn opaque_hidden_by_verified(
        &self,
        def_id: DefId,
        args: GenericArgsRef<'tcx>,
    ) -> Option<Ty<'tcx>> {
        let tcx = self.tcx;
        let rustc_hir::OpaqueTyOrigin::FnReturn { parent, .. } = tcx.opaque_ty_origin(def_id)
        else {
            return None;
        };
        if !parent.is_local() || !self.is_verified_fn(parent) {
            return None;
        }
        let hidden = tcx.typeck(parent.expect_local()).hidden_types.get(&def_id.expect_local())?;
        Some(hidden.ty.instantiate(tcx, args).skip_norm_wip())
    }

    /// `x` with the opaque types that verified functions define replaced by their hidden types
    fn reveal_verified_opaques<T: TypeFoldable<TyCtxt<'tcx>>>(&self, x: T) -> T {
        let mut folder = rustc_middle::ty::BottomUpFolder {
            tcx: self.tcx,
            ty_op: |t: Ty<'tcx>| match t.kind() {
                TyKind::Alias(_, al) => match al.kind {
                    rustc_middle::ty::AliasTyKind::Opaque { def_id } => {
                        self.opaque_hidden_by_verified(def_id, al.args).unwrap_or(t)
                    }
                    _ => t,
                },
                _ => t,
            },
            lt_op: |l| l,
            ct_op: |c| c,
        };
        x.fold_with(&mut folder)
    }

    /// Does a value of type `ty` hold a raw pointer that verified code may have put there?
    /// A std datatype counts by its type arguments, and by its own raw pointers only where
    /// verified code chooses them: `NonNull`, which verified code makes
    /// from a raw pointer (std sets its other ones itself, such as `Vec`'s buffer, or takes them
    /// from a raw pointer argument of a function that this pass checks). A future counts by its
    /// `Output`. `unknown` says how types that this pass cannot inspect count.
    fn holds(&self, ty: Ty<'tcx>, unknown: Unknown, visited: &mut HashSet<Ty<'tcx>>) -> bool {
        if !visited.insert(ty) {
            return false;
        }
        let tcx = self.tcx;
        match ty.kind() {
            TyKind::RawPtr(..) => true,
            TyKind::Adt(adt, args) => {
                let did = adt.did();
                if self.is_ghost_wrapper(did) || adt.is_phantom_data() {
                    return false;
                }
                // (values of a datatype declared `tracked` or `ghost` are erased from the
                // compiled program: they hold no pointer that it can write through)
                #[allow(deprecated)]
                if crate::attributes::get_mode(Mode::Exec, tcx.get_all_attrs(did)) != Mode::Exec {
                    return false;
                }
                if is_std_or_builtin(tcx, did) {
                    if is_non_null(tcx, did) {
                        return true;
                    }
                    // (a std datatype that hides a type-erased pointer, `Waker`: whoever gets it
                    // may get the pointer back through the type's API (`Waker::data`). Std's
                    // declared parameter types are exempt, as for `dyn`: std hands the pointer
                    // back only to the code that made the value, or through its own API)
                    // (not in the method signatures of a `dyn` type or of a bound, `Debug::fmt`'s
                    // `&mut Formatter`: those count what an impl could return or store through
                    // a parameter)
                    if unknown != Unknown::No
                        && !self.dyn_by_traits.get()
                        && !self.in_bound_signature.get()
                        && self.std_hides_pointer(ty, &mut HashSet::new())
                    {
                        return true;
                    }
                    return args.types().any(|t| self.holds(t, unknown, visited));
                }
                // (a type that marks itself `#[verifier::holds_raw_ptr]` (vstd's `PPtr`) holds an
                // address that code that Verus does not verify could turn into a raw pointer. The
                // marker adds no trust, it only makes the check reject more)
                #[allow(deprecated)]
                let attrs = tcx.get_all_attrs(did);
                if crate::attributes::get_verifier_attrs_no_check(attrs, None)
                    .is_ok_and(|v| v.holds_raw_ptr)
                {
                    return true;
                }
                adt.all_fields()
                    .any(|f| self.holds(f.ty(tcx, args).skip_norm_wip(), unknown, visited))
            }
            TyKind::Ref(_, t, _) | TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => {
                self.holds(*t, unknown, visited)
            }
            TyKind::Tuple(ts) => ts.iter().any(|t| self.holds(t, unknown, visited)),
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never
            | TyKind::Foreign(_)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(..) => false,
            // a closure holds its captures
            TyKind::Closure(_, cargs) if unknown != Unknown::No => {
                cargs.as_closure().upvar_tys().iter().any(|t| self.holds(t, unknown, visited))
            }
            // A future hands out values only as its `Output`: the `Future` trait's only method is
            // `poll`, and other code cannot name the future's state (whose drops are checked in
            // the future's body)
            TyKind::Coroutine(def, cargs) if tcx.coroutine_is_async(*def) => {
                self.holds(cargs.as_coroutine().return_ty(), unknown, visited)
            }
            TyKind::Alias(_, al)
                if matches!(al.kind, rustc_middle::ty::AliasTyKind::Opaque { .. }) =>
            {
                let rustc_middle::ty::AliasTyKind::Opaque { def_id } = al.kind else {
                    unreachable!()
                };
                if let rustc_hir::OpaqueTyOrigin::AsyncFn { .. } = tcx.opaque_ty_origin(def_id) {
                    match async_fn_future_output(tcx, def_id, al.args) {
                        Some(output) => self.holds(output, unknown, visited),
                        None => true,
                    }
                } else if let Some(hidden) = self.opaque_hidden_by_verified(def_id, al.args) {
                    self.holds(hidden, unknown, visited)
                } else {
                    unknown != Unknown::No
                }
            }
            TyKind::Alias(..) if unknown != Unknown::No => match self.normalized(ty) {
                Some(t) if t != ty && !matches!(t.kind(), TyKind::Alias(..)) => {
                    self.holds(t, unknown, visited)
                }
                Some(_) => unknown == Unknown::Yes,
                // (rustc cannot normalize it: it may hold one)
                None => true,
            },
            TyKind::Param(_) | TyKind::Alias(..) => unknown == Unknown::Yes,
            // A `dyn` value hides its type: whoever gets it can cast its data pointer back to
            // the type that verified code made it from (a pointer cast of `&dyn Tr` needs no
            // trait), and read a raw pointer or a vstd cell or atomic from it, whatever the
            // trait's methods say. So every `dyn` value counts as holding one, as the worst
            // case. The exception is std's declared parameter types (`Unknown::No`, `&dyn Debug`
            // of `Formatter::debug_struct_field1_finish`): std cannot name the hidden type, and
            // downcasts only through `TypeId` (`check_unsize` checks the coercion that makes a
            // `dyn Any` or `dyn Error` from a type that holds a raw pointer). There a `dyn` value
            // counts as before: by its traits' arguments and associated types and by their
            // methods' signatures
            TyKind::Dynamic(..) if unknown != Unknown::No && !self.dyn_by_traits.get() => true,
            // A `dyn` value that verified code made hides a value whose impls of the `dyn` type's
            // traits the coercion checked, and that cannot be downcast if it holds a raw pointer;
            // one that other code made hides that code's values. So it hands out a raw pointer
            // through its traits' arguments and associated types (`dyn Fn(*mut u8)`), and through
            // the signatures of its traits' methods: code that gets the value can call them, and
            // the hidden type's impl, verified code's, may return a raw pointer or store one
            // through a parameter (`dyn Get` with `fn get(&self) -> *mut u8`)
            TyKind::Dynamic(..) => self.dyn_holds_by_traits(ty, visited),
            TyKind::Closure(..) | TyKind::CoroutineClosure(..) | TyKind::Coroutine(..) => {
                unknown != Unknown::No
            }
            _ => true,
        }
    }

    /// Does the std datatype `ty` hide a pointer that its type arguments do not account for: a
    /// field, at any depth (in std datatypes, behind references and raw pointers), whose type is
    /// a `dyn` value, a function pointer, or a raw pointer to a type that says nothing (`()`, an
    /// extern type, a datatype without fields: `Waker`'s `*const ()`, `io::Error`'s
    /// `NonNull<()>`, `fmt::Arguments`'s `NonNull<()>` and function pointers). A pointer to a
    /// type that has a field, or to a type parameter, is accounted for by what it points to, and
    /// by the type arguments. A field that this pass cannot read counts as hiding one. Datatypes
    /// that are not std's are measured by `holds` through their own fields.
    fn std_hides_pointer(&self, ty: Ty<'tcx>, visited: &mut HashSet<Ty<'tcx>>) -> bool {
        if let Some(b) = self.erasing.borrow().get(&ty) {
            return *b;
        }
        let hides = self.hides_pointer_walk(ty, visited, false);
        self.erasing.borrow_mut().insert(ty, hides);
        hides
    }

    fn hides_pointer_walk(
        &self,
        ty: Ty<'tcx>,
        visited: &mut HashSet<Ty<'tcx>>,
        behind_ptr: bool,
    ) -> bool {
        let tcx = self.tcx;
        let ty = match self.normalized(ty) {
            Some(t) => t,
            // (rustc cannot normalize it: it may hide one, unless it mentions a type parameter,
            // whose argument `holds` measures)
            None => return !ty.has_param(),
        };
        match ty.kind() {
            TyKind::Dynamic(..) | TyKind::FnPtr(..) | TyKind::Foreign(_) => true,
            TyKind::Tuple(ts) if ts.is_empty() => behind_ptr,
            TyKind::Tuple(ts) => ts.iter().any(|t| self.hides_pointer_walk(t, visited, false)),
            TyKind::RawPtr(t, _) => self.hides_pointer_walk(*t, visited, true),
            TyKind::Ref(_, t, _) | TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => {
                self.hides_pointer_walk(*t, visited, behind_ptr)
            }
            TyKind::Adt(adt, args) => {
                if adt.is_phantom_data() || self.is_ghost_wrapper(adt.did()) {
                    return false;
                }
                // (a datatype of another crate: measured through its own fields by `holds`)
                if !is_std_or_builtin(tcx, adt.did()) {
                    return false;
                }
                // (a datatype without fields behind a pointer says nothing about what it points to)
                if behind_ptr && adt.all_fields().next().is_none() {
                    return true;
                }
                // (cycles go through datatypes)
                if !visited.insert(ty) {
                    return false;
                }
                adt.all_fields().any(|f| {
                    self.hides_pointer_walk(f.ty(tcx, args).skip_norm_wip(), visited, false)
                })
            }
            TyKind::Param(_) => false,
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never
            | TyKind::FnDef(..) => false,
            // (a closure or a future that code made: `holds` measures it by its captures or its
            // `Output`)
            TyKind::Closure(..) | TyKind::CoroutineClosure(..) | TyKind::Coroutine(..) => false,
            // (an alias that stays, an inference or bound variable: cannot be read)
            _ => !ty.has_param(),
        }
    }

    /// Does the `dyn` type `ty` mention a raw pointer in its traits' type arguments and associated
    /// types, or in the signatures of the methods that can be called on a value of it? (Not the
    /// hidden type, which `holds` counts as the worst case.) The coercion to `dyn` checks the impls
    /// of such a trait, and std's declared parameter types count by it
    fn dyn_holds_by_traits(&self, ty: Ty<'tcx>, visited: &mut HashSet<Ty<'tcx>>) -> bool {
        // (`dyn` types that the traits mention count the same way)
        self.with_dyn_by_traits(|| self.dyn_holds_by_traits_inner(ty, visited))
    }

    /// `f`, with `holds` counting `dyn` types by their traits and not as the worst case
    fn with_dyn_by_traits<T>(&self, f: impl FnOnce() -> T) -> T {
        let outer = self.dyn_by_traits.replace(true);
        let r = f();
        self.dyn_by_traits.set(outer);
        r
    }

    fn dyn_holds_by_traits_inner(&self, ty: Ty<'tcx>, visited: &mut HashSet<Ty<'tcx>>) -> bool {
        let tcx = self.tcx;
        let TyKind::Dynamic(preds, ..) = ty.kind() else {
            return false;
        };
        let in_preds = preds.iter().any(|p| {
            let p = tcx.instantiate_bound_regions_with_erased(p);
            let mut tys: Vec<Ty<'tcx>> = vec![];
            match p {
                rustc_middle::ty::ExistentialPredicate::Trait(t) => tys.extend(t.args.types()),
                rustc_middle::ty::ExistentialPredicate::Projection(pr) => {
                    tys.extend(pr.args.types());
                    if let Some(t) = pr.term.as_type() {
                        tys.push(t);
                    }
                }
                rustc_middle::ty::ExistentialPredicate::AutoTrait(_) => {}
            }
            tys.into_iter().any(|t| self.holds(t, Unknown::Yes, visited))
        });
        in_preds
            || preds.principal().is_some_and(|principal| {
                // (the same `dyn` type with other regions is the same for this question,
                // also with escaping bound regions of a signature, which would differ
                // under each binder; a method's signature that leads to `dyn` types more
                // than four deep counts as holding one, fail closed, so that the walk
                // ends)
                let erased = tcx.erase_and_anonymize_regions(ty);
                let erased =
                    rustc_middle::ty::fold_regions(tcx, erased, |_, _| tcx.lifetimes.re_erased);
                if erased != ty && !visited.insert(erased) {
                    return false;
                }
                let depth = self.dyn_method_depth.get();
                if depth >= 4 {
                    return true;
                }
                self.dyn_method_depth.set(depth + 1);
                let tr =
                    tcx.instantiate_bound_regions_with_erased(principal).with_self_ty(tcx, erased);
                let r = self.trait_methods_mention_raw_ptr(tr, visited);
                self.dyn_method_depth.set(depth);
                r
            })
    }

    /// Do the executable methods of the trait `tr` (with its `Self` and arguments) or of its
    /// supertraits that can be called on a `dyn` value have a raw pointer in a parameter or
    /// result type (associated types normalized)?
    fn trait_methods_mention_raw_ptr(
        &self,
        tr: TraitRef<'tcx>,
        visited: &mut HashSet<Ty<'tcx>>,
    ) -> bool {
        let tcx = self.tcx;
        let mut traits = vec![tr];
        for clause in tcx.param_env(tr.def_id).caller_bounds().into_iter() {
            let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                .instantiate(tcx, tr.args)
                .skip_norm_wip();
            if let Some(t) = clause.as_trait_clause() {
                let sup = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
                if sup.self_ty() == tr.self_ty() && sup.def_id != tr.def_id {
                    traits.push(sup);
                }
            }
        }
        for t in traits {
            let n_trait = t.args.len();
            for item in tcx.associated_items(t.def_id).in_definition_order() {
                // (only the methods that can be called on a `dyn` value: not those with type
                // parameters or a `Self: Sized` bound)
                if !item.is_fn()
                    || !is_exec_fn(tcx, item.def_id)
                    || !rustc_trait_selection::traits::is_vtable_safe_method(tcx, t.def_id, *item)
                {
                    continue;
                }
                let identity = rustc_middle::ty::GenericArgs::identity_for_item(tcx, item.def_id);
                let method_args =
                    tcx.mk_args_from_iter(t.args.iter().chain(identity.iter().skip(n_trait)));
                let sig = tcx.fn_sig(item.def_id).instantiate(tcx, method_args).skip_norm_wip();
                let sig = tcx.instantiate_bound_regions_with_erased(sig);
                for x in sig.inputs_and_output.iter() {
                    if self.holds(self.normalize(x), Unknown::Yes, visited) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// May a value of type `ty`, handed to code that Verus does not verify, give it a raw pointer
    /// of verified code's? It holds one, or it is callable (a function item, a closure) with a raw
    /// pointer in its signature: the code may call it and get one in a result, or have it write
    /// one into a place that it passes (`|out: &mut *mut u8| *out = p`).
    fn hands(&self, ty: Ty<'tcx>, unknown: Unknown) -> bool {
        if self.holds(ty, unknown, &mut HashSet::new()) {
            return true;
        }
        let tcx = self.tcx;
        let sig_holds = |sig: rustc_middle::ty::PolyFnSig<'tcx>| {
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            sig.inputs_and_output.iter().any(|t| self.holds(t, unknown, &mut HashSet::new()))
        };
        ty.walk().any(|a| match a.as_type().map(|t| *t.kind()) {
            Some(TyKind::FnPtr(sig_tys, hdr)) => sig_holds(sig_tys.with(hdr)),
            Some(TyKind::FnDef(d, fargs)) => {
                sig_holds(tcx.fn_sig(d).instantiate(tcx, fargs.skip_binder()).skip_norm_wip())
            }
            Some(TyKind::Closure(_, cargs)) => sig_holds(cargs.as_closure().sig()),
            _ => false,
        })
    }

    /// Can code that has shared access to a value of type `t` write into it? `t` is not `Freeze`
    /// (`Freeze` does not look behind pointers), or a type that it reaches is not: a field, a
    /// type argument of a std datatype (`Box<Cell<*mut u8>>`, `Vec<Cell<..>>`, `LocalKey<Cell<..>>`),
    /// a referent. Types that this pass cannot inspect count as such.
    fn interior_mutable(
        &self,
        t: Ty<'tcx>,
        typing_env: TypingEnv<'tcx>,
        visited: &mut HashSet<Ty<'tcx>>,
    ) -> bool {
        if !visited.insert(t) {
            return false;
        }
        let tcx = self.tcx;
        if !t.is_freeze(tcx, typing_env) {
            return true;
        }
        let mut any = |ts: &mut dyn Iterator<Item = Ty<'tcx>>| {
            for u in ts {
                if self.interior_mutable(u, typing_env, visited) {
                    return true;
                }
            }
            false
        };
        match t.kind() {
            TyKind::Adt(adt, args) => {
                if self.is_ghost_wrapper(adt.did()) || adt.is_phantom_data() {
                    return false;
                }
                if is_std_or_builtin(tcx, adt.did()) {
                    return any(&mut args.types());
                }
                any(&mut adt.all_fields().map(|f| f.ty(tcx, args).skip_norm_wip()))
            }
            TyKind::Ref(_, u, _) | TyKind::Array(u, _) | TyKind::Slice(u) | TyKind::Pat(u, _) => {
                any(&mut std::iter::once(*u))
            }
            TyKind::Tuple(ts) => any(&mut ts.iter()),
            TyKind::Closure(_, cargs) => any(&mut cargs.as_closure().upvar_tys().iter()),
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
            | TyKind::RawPtr(..) => false,
            _ => true,
        }
    }

    /// May a value of type `ty`, which code that Verus does not verify returns to verified code,
    /// let verified code write a raw pointer where that code may read it later: a mutable
    /// reference to a value whose type holds a raw pointer (`&mut *mut u8`), or a shared reference
    /// to such a value with interior mutability (`&AtomicPtr<u8>`), or a std datatype with an
    /// address of its own and such a value as a type argument (owning: `Vec<*mut u8>`, `Box`,
    /// `Rc`, `Arc<Mutex<*mut u8>>`; borrowing or sharing: `MutexGuard<'a, *mut u8>`,
    /// `IterMut<'a, *mut u8>`, `mpsc::Sender<*mut u8>`)? (`dyn` values count as holding one; behind
    /// such a reference, type parameters, projections and opaque types do if `unknown_lends`, and
    /// projections and opaque types also elsewhere.)
    fn lends(&self, ty: Ty<'tcx>, unknown_lends: bool, visited: &mut HashSet<Ty<'tcx>>) -> bool {
        // (normalized to any depth first: a field that is a projection, a projection through an
        // associated type's bounds, an opaque type that a verified function defines; a type that
        // rustc cannot normalize lends)
        let Some(ty) = self.normalized(ty) else {
            return true;
        };
        if !visited.insert(ty) {
            return false;
        }
        let tcx = self.tcx;
        let unknown = if unknown_lends { Unknown::Yes } else { Unknown::ExceptParams };
        let holds = |t: Ty<'tcx>| self.holds(t, unknown, &mut HashSet::new());
        let typing_env = self.typing_env();
        // (through shared access, verified code can write only into interior mutability)
        let holds_shared = |t: Ty<'tcx>| {
            holds(t)
                && (t.has_opaque_types()
                    || self.interior_mutable(t, typing_env, &mut HashSet::new()))
        };
        match ty.kind() {
            TyKind::Ref(_, t, Mutability::Mut) => {
                holds(*t) || self.lends(*t, unknown_lends, visited)
            }
            TyKind::Ref(_, t, Mutability::Not) => {
                holds_shared(*t) || self.lends(*t, unknown_lends, visited)
            }
            TyKind::Adt(adt, args) => {
                if self.is_ghost_wrapper(adt.did()) || adt.is_phantom_data() {
                    return false;
                }
                if is_non_null(tcx, adt.did()) {
                    // (a pointer, like `*mut T`: writing through it needs a permission)
                    return false;
                }
                if is_std_or_builtin(tcx, adt.did()) {
                    // A std datatype counts by its type arguments unless it stores them inline
                    // (`Option`, `Cell`, `Mutex`, atomics: a copy moves to the caller). One with
                    // an address of its own owns (`Vec`, `Box`, `Rc`, `Arc`, `HashMap`), borrows
                    // (a guard, an iterator) or shares (a channel's sender, `Weak`) memory that
                    // code that Verus does not verify may keep a pointer into.
                    let inline = is_inline_std_datatype(tcx, adt.did());
                    return args
                        .types()
                        .any(|t| (!inline && holds(t)) || self.lends(t, unknown_lends, visited));
                }
                adt.all_fields()
                    .any(|f| self.lends(f.ty(tcx, args).skip_norm_wip(), unknown_lends, visited))
            }
            TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => {
                self.lends(*t, unknown_lends, visited)
            }
            TyKind::Tuple(ts) => ts.iter().any(|t| self.lends(t, unknown_lends, visited)),
            TyKind::Closure(_, cargs) => {
                cargs.as_closure().upvar_tys().iter().any(|t| self.lends(t, unknown_lends, visited))
            }
            TyKind::Dynamic(..) => holds(ty),
            // (a value of a type parameter is not a place that the code lends: without a bound,
            // the code cannot make a value of it; behind a reference, `&mut Vec<T>`, the
            // reference counts above)
            TyKind::Param(_) => false,
            // (a projection or opaque type that stays: on a type parameter of the function being
            // checked, or with an opaque type, it counts as `unknown_lends` says: the callers
            // check it where they instantiate it. Any other, which rustc cannot resolve, lends)
            TyKind::Alias(..) => unknown_lends || !(ty.has_param() || ty.has_opaque_types()),
            _ => false,
        }
    }

    /// The type parameters (by index) that `ty` mentions where a value of them may be (not inside
    /// `Ghost`, `Tracked` or `PhantomData`)
    fn mentioned_params(&self, ty: Ty<'tcx>) -> BTreeSet<u32> {
        let mut out = BTreeSet::new();
        let mut walker = ty.walk();
        while let Some(a) = walker.next() {
            let Some(t) = a.as_type() else {
                continue;
            };
            match t.kind() {
                TyKind::Param(p) => {
                    out.insert(p.index);
                }
                TyKind::Adt(adt, _)
                    if adt.is_phantom_data() || self.is_ghost_wrapper(adt.did()) =>
                {
                    walker.skip_current_subtree();
                }
                // (a closure's generic arguments include all of its parent's: only its captures
                // and its signature hand values)
                TyKind::Closure(_, cargs) => {
                    let sig =
                        self.tcx.instantiate_bound_regions_with_erased(cargs.as_closure().sig());
                    for u in
                        cargs.as_closure().upvar_tys().iter().chain(sig.inputs_and_output.iter())
                    {
                        out.extend(self.mentioned_params(u));
                    }
                    walker.skip_current_subtree();
                }
                TyKind::Coroutine(_, cargs) => {
                    let c = cargs.as_coroutine();
                    for u in c.upvar_tys().iter().chain([c.return_ty()]) {
                        out.extend(self.mentioned_params(u));
                    }
                    walker.skip_current_subtree();
                }
                _ => {}
            }
        }
        out
    }

    /// The function whose type parameters the body being checked has (for a closure or async
    /// block, the function that defines it)
    fn caller(&self) -> DefId {
        self.tcx.typeck_root_def_id(self.body_id)
    }

    /// Values of the types `tys` pass to code that Verus does not verify: the type parameters of
    /// the calling function that they mention go into its summary
    fn hand_params(&self, tys: &[Ty<'tcx>]) -> R {
        let mut ps = BTreeSet::new();
        for t in tys {
            ps.extend(self.mentioned_params(*t));
        }
        if !ps.is_empty() {
            self.facts.borrow_mut().direct.entry(self.caller()).or_default().extend(ps);
        }
        Ok(())
    }

    /// The type parameters `ps` of the calling function go into its summary
    fn add_hands(&self, ps: &BTreeSet<u32>) {
        if !ps.is_empty() {
            self.facts
                .borrow_mut()
                .direct
                .entry(self.caller())
                .or_default()
                .extend(ps.iter().copied());
        }
    }

    /// The type arguments `tys`: whether one of them holds a raw pointer (`raw_of`), and the type
    /// parameters of the calling function that they mention
    fn inst_of(
        &self,
        tys: impl Iterator<Item = Ty<'tcx>>,
        raw_of: impl Fn(Ty<'tcx>) -> bool,
    ) -> Inst {
        let mut inst = Inst::default();
        for t in tys {
            inst.raw |= raw_of(t);
            inst.params.extend(self.mentioned_params(t));
        }
        inst
    }

    /// A site where code that Verus does not verify would get a raw pointer if the type
    /// parameters of the calling function that `inst` mentions held one: with a raw pointer for
    /// sure, the error `fail`; otherwise the type parameters go into the summary, and callers that
    /// instantiate them with a type that holds one are rejected
    fn hands_if_params(&self, inst: &Inst, fail: impl FnOnce() -> R) -> R {
        if inst.raw {
            return fail();
        }
        self.add_hands(&inst.params);
        Ok(())
    }

    /// A use of the verified function `callee` with the generic arguments `cargs` (from index
    /// `unknown_from` on, not known here): checked against its summary when the summaries are
    /// computed (`finish_summaries`), and adding to the caller's summary the caller's type
    /// parameters that it passes as one of the callee's handed type parameters
    fn record_use(
        &self,
        callee: DefId,
        cargs: GenericArgsRef<'tcx>,
        unknown_from: Option<u32>,
        inst: &Inst,
    ) -> R {
        let mut args = vec![];
        let raw_assoc = self.params_with_raw_assoc_types(callee, cargs);
        for (j, a) in cargs.iter().enumerate() {
            if unknown_from.is_some_and(|k| j as u32 >= k) {
                break;
            }
            if let Some(t) = a.as_type() {
                let raw = self.hands(t, Unknown::ExceptParams) || raw_assoc.contains(&(j as u32));
                let ps = self.mentioned_params(t);
                if raw || !ps.is_empty() {
                    args.push((j as u32, raw, t.to_string(), ps));
                }
            }
        }
        // (a use with type arguments is checked against the callee's lending summary too)
        if args.is_empty() && unknown_from.is_none() && !cargs.iter().any(|a| a.as_type().is_some())
        {
            return Ok(());
        }
        let span = self.span.get();
        self.facts.borrow_mut().uses.push(HandUse {
            span,
            caller: self.caller(),
            body: self.body_id,
            callee,
            cargs,
            args,
            unknown_from,
            inst: inst.clone(),
        });
        Ok(())
    }

    /// The summary of the verified function `callee`: of this crate, from `local`; of another
    /// crate, as it exported it
    fn callee_hands(&self, local: &HashMap<DefId, BTreeSet<u32>>, callee: DefId) -> BTreeSet<u32> {
        if callee.is_local() {
            local.get(&callee).cloned().unwrap_or_default()
        } else {
            match self.imported_hands.get(&(self.path_of)(callee)) {
                Some(v) => v.iter().copied().collect(),
                None => (0..self.tcx.generics_of(callee).count() as u32).collect(),
            }
        }
    }

    /// After all bodies are checked: compute this crate's summaries, check the recorded uses
    /// against them, and return the summaries (by function) with the findings
    fn finish_summaries(
        &mut self,
        out: &mut Vec<HandoverFinding>,
    ) -> (HashMap<DefId, BTreeSet<u32>>, HashMap<DefId, Vec<LentTy<'tcx>>>) {
        let tcx = self.tcx;
        let facts = self.facts.take();
        let mut hands = facts.direct.clone();
        loop {
            let mut changed = false;
            for u in facts.uses.iter() {
                let ch = self.callee_hands(&hands, u.callee);
                for (j, _, _, ps) in u.args.iter() {
                    if ch.contains(j) && !ps.is_empty() {
                        let e = hands.entry(u.caller).or_default();
                        for p in ps.iter() {
                            changed |= e.insert(*p);
                        }
                    }
                }
                // (an impl method that a bound selects, with type arguments of its own that the
                // caller does not see: with the caller's type parameters in the types that select
                // it, the caller hands them)
                if let Some(k) = u.unknown_from
                    && !u.inst.raw
                    && ch.iter().any(|j| *j >= k)
                {
                    let e = hands.entry(u.caller).or_default();
                    for p in u.inst.params.iter() {
                        changed |= e.insert(*p);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for u in facts.uses.iter() {
            let ch = self.callee_hands(&hands, u.callee);
            let name = tcx.def_path_str(u.callee);
            let generics = tcx.generics_of(u.callee);
            let mut msg = None;
            for (j, raw, ty, _) in u.args.iter() {
                if ch.contains(j) && *raw {
                    let param = generics.param_at(*j as usize, tcx).name;
                    msg = Some(format!(
                        "Verus does not support this use of `{name}` with `{ty}` for its type parameter `{param}`, which holds a raw pointer: `{name}` hands values of `{param}` to code that Verus does not verify (directly or through the functions that it calls), which could write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`), and Verus would keep assuming the old contents"
                    ));
                    break;
                }
            }
            if msg.is_none()
                && let Some(k) = u.unknown_from
                && u.inst.raw
                && ch.iter().any(|j| *j >= k)
            {
                msg = Some(format!(
                    "Verus does not support this use of `{name}` here: it hands values of its own type parameters to code that Verus does not verify, and it is reached through a bound, where Verus does not see its type arguments"
                ));
            }
            if let Some(msg) = msg {
                out.push(HandoverFinding { span: u.span, msg, help: HELP });
            }
        }
        let lent = self.finish_lent(&facts, out);
        (hands, lent)
    }

    /// The types `tys` that code that Verus does not verify gets (a result, the parameters of a
    /// callback or of a method of a bound, the referents of `&mut` arguments, a value that it
    /// owns or chooses the type of) and that mention the calling function's type parameters go
    /// into its lending summary, if they are not rejected here already: a use that instantiates
    /// the type parameters applies the measure to them (`lent_at_use`). A type parameter counts as
    /// lending nothing here, but its instantiation may be a type that lends.
    fn lend_types(&self, tys: &[Ty<'tcx>]) {
        for t in tys {
            let t = self.tcx.erase_and_anonymize_regions(*t);
            if self.mentioned_params(t).is_empty() {
                continue;
            }
            let mut facts = self.facts.borrow_mut();
            let own = facts.lent.entry(self.caller()).or_default();
            let entry = LentTy { ty: t, opaque: vec![], always: false };
            if !own.contains(&entry) {
                own.push(entry);
            }
        }
    }

    /// The lending summary of the verified function `callee`: of this crate, from `local`; of
    /// another crate, as it exported it (a function without one may lend through every type
    /// parameter)
    fn callee_lent(
        &self,
        local: &HashMap<DefId, Vec<LentTy<'tcx>>>,
        callee: DefId,
    ) -> Vec<LentTy<'tcx>> {
        if callee.is_local() {
            return local.get(&callee).cloned().unwrap_or_default();
        }
        match self.imported_lent.get(&(self.path_of)(callee)) {
            Some(v) => v.clone(),
            None => {
                let tcx = self.tcx;
                let generics = tcx.generics_of(callee);
                let all: BTreeSet<u32> = (0..generics.count() as u32)
                    .filter(|i| {
                        matches!(
                            generics.param_at(*i as usize, tcx).kind,
                            rustc_middle::ty::GenericParamDefKind::Type { .. }
                        )
                    })
                    .collect();
                if all.is_empty() {
                    vec![]
                } else {
                    vec![LentTy { ty: tcx.types.unit, opaque: vec![all], always: false }]
                }
            }
        }
    }

    /// The type parameters that a lending entry mentions
    fn lent_params(&self, lt: &LentTy<'tcx>) -> BTreeSet<u32> {
        let mut ps = self.mentioned_params(lt.ty);
        for o in lt.opaque.iter() {
            ps.extend(o.iter().copied());
        }
        ps
    }

    /// A lending entry at a use of its function with the generic arguments `cargs` (in the body
    /// `body`): the entry of the caller (in the caller's type parameters), and whether the
    /// measure of the direct check rejects it (the caller's own type parameters count as lending
    /// nothing: they go into its summary)
    fn lent_at_use(
        &mut self,
        lt: &LentTy<'tcx>,
        callee: DefId,
        cargs: GenericArgsRef<'tcx>,
        body: DefId,
    ) -> (LentTy<'tcx>, bool) {
        let tcx = self.tcx;
        // (an entry that mentions a parameter that the use has no type argument for does not match
        // the use: it counts as lending, instead of panicking in the substitution)
        if self
            .lent_params(lt)
            .iter()
            .any(|j| cargs.get(*j as usize).and_then(|a| a.as_type()).is_none())
        {
            return (LentTy { ty: tcx.types.unit, opaque: vec![], always: true }, true);
        }
        let saved = std::mem::replace(&mut self.body_id, body);
        let s = rustc_middle::ty::EarlyBinder::bind(tcx, lt.ty).instantiate(tcx, cargs);
        let s = tcx.erase_and_anonymize_regions(s.skip_norm_wip());
        let s = self.normalize(s);
        let mut bad = lt.always || self.lends(s, false, &mut HashSet::new());
        let mut opaque = vec![];
        // (a type that the entry does not describe may be a bound's associated type, which an
        // argument supplies)
        let raw_assoc = if lt.opaque.is_empty() {
            BTreeSet::new()
        } else {
            self.params_with_raw_assoc_types(callee, cargs)
        };
        for set in lt.opaque.iter() {
            let mut mapped = BTreeSet::new();
            for j in set.iter() {
                if let Some(t) = cargs.get(*j as usize).and_then(|a| a.as_type()) {
                    bad |= raw_assoc.contains(j)
                        || self.hands(t, Unknown::ExceptParams)
                        || self.lends(t, false, &mut HashSet::new());
                    mapped.extend(self.mentioned_params(t));
                }
            }
            if !mapped.is_empty() && !opaque.contains(&mapped) {
                opaque.push(mapped);
            }
        }
        self.body_id = saved;
        (LentTy { ty: s, opaque, always: lt.always }, bad)
    }

    /// After the bodies are checked: the lending summaries of this crate's functions (the entries
    /// that the bodies have, and what each use adds: the callee's entries with the use's type
    /// arguments substituted, where they mention the caller's type parameters, until nothing
    /// changes), and the uses that they reject
    fn finish_lent(
        &mut self,
        facts: &HandFacts<'tcx>,
        out: &mut Vec<HandoverFinding>,
    ) -> HashMap<DefId, Vec<LentTy<'tcx>>> {
        let tcx = self.tcx;
        let mut lent = facts.lent.clone();
        let mut overflow: HashSet<usize> = HashSet::new();
        loop {
            let mut changed = false;
            for (i, u) in facts.uses.iter().enumerate() {
                let known =
                    u.unknown_from.map_or(u.cargs.len(), |k| (k as usize).min(u.cargs.len()));
                for lt in self.callee_lent(&lent, u.callee) {
                    if self.lent_params(&lt).iter().any(|j| *j as usize >= known) {
                        continue;
                    }
                    let (entry, _) = self.lent_at_use(&lt, u.callee, u.cargs, u.body);
                    if entry.always
                        || (self.mentioned_params(entry.ty).is_empty() && entry.opaque.is_empty())
                    {
                        continue;
                    }
                    if lent.get(&u.caller).is_some_and(|own| own.contains(&entry)) {
                        continue;
                    }
                    let own = lent.entry(u.caller).or_default();
                    if entry.ty.walk().count() > LENT_TYPE_LIMIT || own.len() >= LENT_ENTRY_LIMIT {
                        overflow.insert(i);
                        continue;
                    }
                    own.push(entry);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (i, u) in facts.uses.iter().enumerate() {
            let name = tcx.def_path_str(u.callee);
            if overflow.contains(&i) {
                out.push(HandoverFinding {
                    span: u.span,
                    msg: format!(
                        "Verus does not support this use of `{name}` here: the types that it lends through grow with each call (a function that calls itself with larger types), and Verus gives up on them (so that code could write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`), for all that Verus can tell)"
                    ),
                    help: HELP_CALLBACK,
                });
                continue;
            }
            let known = u.unknown_from.map_or(u.cargs.len(), |k| (k as usize).min(u.cargs.len()));
            let generics = tcx.generics_of(u.callee);
            for lt in self.callee_lent(&lent, u.callee) {
                let ps = self.lent_params(&lt);
                if ps.iter().any(|j| *j as usize >= known) {
                    out.push(HandoverFinding {
                        span: u.span,
                        msg: format!(
                            "Verus does not support this use of `{name}` here: it relies on its own type parameters lending no place in what it gets from functions that Verus does not verify (results, the parameters of callbacks and of methods of bounds, `&mut` arguments, values that such functions own or choose the type of), and it is reached through a bound, where Verus does not see its type arguments, so verified code could store a raw pointer where that code may read it later, and that code could write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`)"
                        ),
                        help: HELP_CALLBACK,
                    });
                    break;
                }
                let (entry, bad) = self.lent_at_use(&lt, u.callee, u.cargs, u.body);
                if bad {
                    let saved = std::mem::replace(&mut self.body_id, u.body);
                    // (the first type parameter of the entry whose argument holds a raw pointer or
                    // lends a place, else the first one: for the message)
                    let j = ps
                        .iter()
                        .copied()
                        .find(|j| {
                            u.cargs.get(*j as usize).and_then(|a| a.as_type()).is_some_and(|t| {
                                self.hands(t, Unknown::ExceptParams)
                                    || self.lends(t, false, &mut HashSet::new())
                            })
                        })
                        .or(ps.iter().next().copied());
                    self.body_id = saved;
                    let (ty, param) = j
                        .map(|j| {
                            (
                                u.cargs.get(j as usize).map(|a| a.to_string()).unwrap_or_default(),
                                generics.param_at(j as usize, tcx).name.to_string(),
                            )
                        })
                        .unwrap_or_default();
                    let what = if lt.always {
                        "a type that Verus does not describe".to_string()
                    } else {
                        format!("`{}`", lt.ty)
                    };
                    out.push(HandoverFinding {
                        span: u.span,
                        msg: format!(
                            "Verus does not support this use of `{name}` with `{ty}` for its type parameter `{param}`, which may lend a place where a raw pointer could be stored: `{name}` gets from a function that Verus does not verify (as its result, as a parameter of a callback or of a method that it calls, through a `&mut` argument, or as a value that such a function owns or chooses the type of) a value of a type that holds the type parameter (directly or through the functions that it calls), so verified code could store a raw pointer where that code may read it later, and that code could write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`) ({what}, which is `{}` here)",
                            entry.ty
                        ),
                        help: HELP_CALLBACK,
                    });
                    break;
                }
            }
        }
        lent
    }

    /// `args` of the trait method `f`, for a call whose impl is not known: `Self` is replaced by
    /// `()` (the impl that runs is chosen where `Self` is known, and the instantiation or the
    /// coercion to `dyn` checks it there), and so is a type argument of the trait that holds a raw
    /// pointer (the instantiation checks the impl that the bound selects for it). The trait's
    /// other type arguments stay: they are the call's own types, which the impl's signature
    /// mentions (`X::Out` for `Get<X>`), and no instantiation checks them.
    fn without_deferred_args(&self, f: DefId, args: GenericArgsRef<'tcx>) -> GenericArgsRef<'tcx> {
        let tcx = self.tcx;
        let n_trait = tcx.trait_of_assoc(f).map(|t| tcx.generics_of(t).count()).unwrap_or(0);
        tcx.mk_args_from_iter(args.iter().enumerate().map(|(i, a)| match a.as_type() {
            Some(t)
                if i < n_trait && (i == 0 || self.holds(t, Unknown::Yes, &mut HashSet::new())) =>
            {
                tcx.types.unit.into()
            }
            _ => a,
        }))
    }

    /// The function that a call of `f` with `args` runs, with its generic arguments: `f`, or for
    /// a trait method the impl's method or the trait's default method that the call resolves to.
    /// `None` if the call does not resolve here (through `dyn`, or a type parameter's impl).
    fn resolved_callee(
        &self,
        f: DefId,
        args: GenericArgsRef<'tcx>,
    ) -> Option<(DefId, GenericArgsRef<'tcx>)> {
        let tcx = self.tcx;
        if tcx.trait_of_assoc(f).is_none() {
            return Some((f, args));
        }
        let args = tcx.erase_and_anonymize_regions(args);
        match Instance::try_resolve(tcx, self.typing_env(), f, args) {
            Ok(Some(instance)) => match instance.def {
                InstanceKind::Virtual(..) => None,
                InstanceKind::Item(d) | InstanceKind::Intrinsic(d) => Some((d, instance.args)),
                // (compiler-made impls, such as `Clone` for tuples: their components' impls
                // are checked as instantiations of the trait's bound)
                _ => Some((instance.def_id(), instance.args)),
            },
            _ => None,
        }
    }

    /// The result `result_ty` of a call of a function value: Verus does not know which function
    /// it is, and it may be one that Verus does not verify, which returns a place to verified
    /// code (a type parameter that the result lends goes into the summary).
    fn function_value_result(&self, result_ty: Ty<'tcx>) -> R {
        if self.lends(result_ty, false, &mut HashSet::new()) {
            return err_with(
                HELP_FN_VALUE,
                "the result of a function value here: Verus does not know which function it is, and it may be one that Verus does not verify, which returns a place where verified code could store a raw pointer that code may read later",
            );
        }
        self.lend_types(&[result_ty]);
        Ok(())
    }

    /// The check at a call of `f` with the generic arguments `args`, whose arguments (a method
    /// call's receiver first) have the types `arg_tys` and whose result has the type
    /// `result_ty`: verified code must not hand a raw pointer to code that Verus does not verify,
    /// and the instantiations of the callee's bounds must not run such code with one
    fn check_call(
        &self,
        f: DefId,
        args: GenericArgsRef<'tcx>,
        arg_tys: &[Ty<'tcx>],
        result_ty: Ty<'tcx>,
    ) -> R {
        let tcx = self.tcx;
        // (a spec or proof function does not run)
        if !is_exec_fn(tcx, f) {
            return Ok(());
        }
        // A call of a closure, function item or function value (through the `Fn` traits):
        // the function that it runs is that of `Self`
        if let Some(tr) = tcx.trait_of_assoc(f)
            && tcx.is_fn_trait(tr)
            && args.len() >= 2
        {
            let mut callee = args.type_at(0);
            while let TyKind::Ref(_, inner, _) = callee.kind() {
                callee = *inner;
            }
            let call_args = args.type_at(1);
            let elems: Vec<Ty<'tcx>> = match call_args.kind() {
                TyKind::Tuple(ts) => ts.iter().collect(),
                _ => vec![call_args],
            };
            let unknown_fn = || -> R {
                self.hand_params(&elems)?;
                if elems.iter().any(|t| self.hands(*t, Unknown::ExceptParams)) {
                    return err(
                        "handing a raw pointer to a function value here: Verus does not know which function it is, and it may be one that Verus does not verify",
                    );
                }
                self.function_value_result(result_ty)
            };
            match callee.kind() {
                TyKind::FnDef(d, fargs) => {
                    return self.check_call(*d, fargs.skip_binder(), &elems, result_ty);
                }
                TyKind::Closure(d, _) => {
                    return if self.handed_to(*d) == HandedTo::Verified {
                        Ok(())
                    } else {
                        unknown_fn()
                    };
                }
                TyKind::Dynamic(..) | TyKind::FnPtr(..) => return unknown_fn(),
                TyKind::Alias(_, al)
                    if matches!(al.kind, rustc_middle::ty::AliasTyKind::Opaque { .. }) =>
                {
                    let rustc_middle::ty::AliasTyKind::Opaque { def_id } = al.kind else {
                        unreachable!()
                    };
                    return match self.opaque_hidden_by_verified(def_id, al.args).map(|t| *t.kind())
                    {
                        Some(TyKind::Closure(d, _)) if self.handed_to(d) == HandedTo::Verified => {
                            Ok(())
                        }
                        // (an opaque type that a verified function defines as a function item)
                        Some(TyKind::FnDef(d, fargs)) => {
                            self.check_call(d, fargs.skip_binder(), &elems, result_ty)
                        }
                        _ => unknown_fn(),
                    };
                }
                // (a value of a type parameter, `F: Fn(T)`: the function is chosen where the type
                // is known, and checked there, as the impl of the bound `F: Fn(T)`)
                TyKind::Param(_) | TyKind::Alias(..) => return Ok(()),
                // (`Box<F>` and other impls of the `Fn` traits: the impl's bound on `F` is
                // checked as an instantiation)
                _ => {}
            }
        }
        match self.resolved_callee(f, args) {
            Some((g, gargs)) => {
                match self.handed_to(g) {
                    // (a verified callee may hand values of its type parameters to such code: its
                    // summary is checked against the call's type arguments)
                    HandedTo::Verified => self.record_use(g, gargs, None, &Inst::default())?,
                    // (the claim covers what the callee writes through the pointers it is handed,
                    // not a place that its result or a callback's parameter lends to verified
                    // code; the type parameters of the calling function in them go into its
                    // summary)
                    HandedTo::Trusted => {
                        self.trusted_callee_runs(g, gargs, arg_tys, result_ty, None, None)?
                    }
                    HandedTo::Std if std_impl_for_raw_ptr(tcx, g) => {}
                    // (a std function's result that borrows from a `dyn` value, which code that
                    // Verus does not verify may have made: `downcast_mut::<*mut u8>()` on its
                    // `&mut dyn Any`. The result counts as lending by what it says, `dyn` types
                    // by their traits: a result that only contains a `dyn` value, `vec![b]`
                    // for `b: Box<dyn Tr>`, borrows nothing from one)
                    HandedTo::Std
                        if arg_tys.iter().any(|t| {
                            t.walk().any(|a| {
                                a.as_type().is_some_and(|t| matches!(t.kind(), TyKind::Dynamic(..)))
                            })
                        }) && self.with_dyn_by_traits(|| {
                            self.lends(result_ty, false, &mut HashSet::new())
                        }) =>
                    {
                        return err_place(&format!(
                            "the result of `{}` here, which borrows from a `dyn` value: verified code could store a raw pointer where code that Verus does not verify may read it later",
                            tcx.def_path_str(g)
                        ));
                    }
                    HandedTo::Std => {
                        // the declared parameter types, std's own type parameters not counting
                        let declared =
                            tcx.fn_sig(g).instantiate_identity().skip_norm_wip().skip_binder();
                        if declared.inputs().iter().any(|t| self.hands(*t, Unknown::No)) {
                            return err(&format!(
                                "handing a raw pointer to `{}`, which Verus does not verify",
                                tcx.def_path_str(g)
                            ));
                        }
                    }
                    HandedTo::Unverified => {
                        let name = tcx.def_path_str(g);
                        if arg_tys.iter().any(|t| self.hands(*t, Unknown::ExceptParams)) {
                            return err(&format!(
                                "handing a raw pointer to `{name}`, which Verus does not verify"
                            ));
                        }
                        // a method of its bounds that verified code implements may hand it one
                        if !self.bounds_signatures_hold_no_raw_ptr(g, gargs) {
                            return err(&format!(
                                "a call of `{name}`, which Verus does not verify, with types whose trait methods may hand it a raw pointer"
                            ));
                        }
                        if self.lends(result_ty, false, &mut HashSet::new()) {
                            return err_place(&format!(
                                "the result of `{name}`, which Verus does not verify: verified code could store a raw pointer where that code may read it later"
                            ));
                        }
                        // The calling function's type parameters in the arguments and in the
                        // callee's bounds (whose methods may hand it values of them) go into its
                        // summary, and a result that may lend a place into the lending summary
                        let mut tys: Vec<Ty<'tcx>> = arg_tys.to_vec();
                        tys.extend(self.bound_types(g, gargs));
                        self.hand_params(&tys)?;
                        self.lend_types(&[result_ty]);
                    }
                }
                self.check_instantiation(g, gargs, 0)
            }
            None => {
                // An impl that is not known here: the call's arguments other than `Self` and the
                // trait's type arguments (which are checked where they are known). With a type
                // parameter as `Self`, the calling function's type parameters count as holding
                // no raw pointer here: where its callers instantiate one with a type that holds
                // one, they check the impls of all of its bounds (`check_instantiation`), so the
                // impl that runs here too. With a `dyn` type or an opaque type as `Self`, no
                // instantiation selects the impl, so they count.
                let name = tcx.def_path_str(f);
                let self_is_dyn = tcx.trait_of_assoc(f).is_some()
                    && args.types().next().is_some_and(|t| {
                        matches!(t.kind(), TyKind::Dynamic(..))
                            || matches!(t.kind(), TyKind::Alias(_, al)
                                if matches!(al.kind, rustc_middle::ty::AliasTyKind::Opaque { .. }))
                    });
                let at_call = fold_unit_projections(
                    tcx,
                    tcx.fn_sig(f)
                        .instantiate(tcx, self.without_deferred_args(f, args))
                        .skip_norm_wip()
                        .skip_binder(),
                );
                if self_is_dyn {
                    self.hand_params(at_call.inputs())?;
                    self.lend_types(&[at_call.output()]);
                }
                if at_call.inputs().iter().any(|t| self.hands(*t, Unknown::ExceptParams)) {
                    return err(&format!(
                        "handing a raw pointer to `{name}`, whose impl here Verus does not know (it may be one that Verus does not verify)"
                    ));
                }
                if self.lends(at_call.output(), false, &mut HashSet::new()) {
                    return err_place(&format!(
                        "the result of `{name}`, whose impl here Verus does not know: verified code could store a raw pointer where code that Verus does not verify may read it later"
                    ));
                }
                self.check_instantiation(f, args, 0)
            }
        }
    }

    /// The types in the bounds of `g` whose traits have executable methods, with the generic
    /// arguments `gargs`
    fn bound_types(&self, g: DefId, gargs: GenericArgsRef<'tcx>) -> Vec<Ty<'tcx>> {
        let tcx = self.tcx;
        let mut out = vec![];
        for clause in tcx.param_env(g).caller_bounds().into_iter() {
            let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                .instantiate(tcx, gargs)
                .skip_norm_wip();
            let Some(t) = clause.as_trait_clause() else {
                continue;
            };
            let trait_ref = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
            let has_fns = tcx
                .associated_items(trait_ref.def_id)
                .in_definition_order()
                .any(|i| i.is_fn() && is_exec_fn(tcx, i.def_id));
            if has_fns || tcx.is_fn_trait(trait_ref.def_id) {
                out.extend(trait_ref.args.types());
            }
        }
        out
    }

    /// Do the methods of `g`'s bounds, with the bounds' types for the generic arguments `gargs`,
    /// all have signatures that hold no raw pointer? (`g` is code that Verus does not verify:
    /// through such a method, implemented by verified code, it could get a raw pointer of
    /// verified code's.) Their own type parameters, and the calling function's, count as holding
    /// none.
    fn bounds_signatures_hold_no_raw_ptr(&self, g: DefId, gargs: GenericArgsRef<'tcx>) -> bool {
        let tcx = self.tcx;
        for clause in tcx.param_env(g).caller_bounds().into_iter() {
            let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                .instantiate(tcx, gargs)
                .skip_norm_wip();
            let Some(t) = clause.as_trait_clause() else {
                continue;
            };
            let trait_ref = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
            let n_trait = trait_ref.args.len();
            for item in tcx.associated_items(trait_ref.def_id).in_definition_order() {
                if !item.is_fn() || !is_exec_fn(tcx, item.def_id) {
                    continue;
                }
                // (the method's own type parameters are chosen by the code that calls it, `g`,
                // with values of its own: they count as holding no raw pointer of verified code's)
                let identity = rustc_middle::ty::GenericArgs::identity_for_item(tcx, item.def_id);
                let own = identity.iter().skip(n_trait);
                let method_args = tcx.mk_args_from_iter(trait_ref.args.iter().chain(own));
                let sig = tcx.fn_sig(item.def_id).instantiate(tcx, method_args).skip_norm_wip();
                let sig = tcx.instantiate_bound_regions_with_erased(sig);
                for t in sig.inputs_and_output.iter() {
                    let outer = self.in_bound_signature.replace(true);
                    let holds =
                        self.holds(self.normalize(t), Unknown::ExceptParams, &mut HashSet::new());
                    self.in_bound_signature.set(outer);
                    if holds {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Does an associated type of the trait reference `tr` (of the trait or its supertraits),
    /// normalized, hold a raw pointer? A value of it may reach the methods of the impl that `tr`
    /// selects (`T: Has` with `T = H` and `<H as Has>::Out = *mut u8`, through
    /// `fn put(&self, u: T::Out)`).
    /// An associated type with its own type parameters counts as holding one. `unknown` says how
    /// the types that this pass cannot inspect count.
    fn assoc_types_hold(&self, tr: TraitRef<'tcx>, unknown: Unknown) -> bool {
        let tcx = self.tcx;
        let mut traits = vec![tr];
        for clause in tcx.param_env(tr.def_id).caller_bounds().into_iter() {
            let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                .instantiate(tcx, tr.args)
                .skip_norm_wip();
            if let Some(t) = clause.as_trait_clause() {
                let sup = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
                if sup.self_ty() == tr.self_ty() && sup.def_id != tr.def_id {
                    traits.push(sup);
                }
            }
        }
        traits.iter().any(|t| {
            tcx.associated_items(t.def_id).in_definition_order().any(|item| {
                if !matches!(item.kind, rustc_middle::ty::AssocKind::Type { .. }) {
                    return false;
                }
                if tcx
                    .generics_of(item.def_id)
                    .own_params
                    .iter()
                    .any(|p| !matches!(p.kind, rustc_middle::ty::GenericParamDefKind::Lifetime))
                {
                    return true;
                }
                let args = tcx.mk_args_from_iter(
                    t.args.iter().chain(
                        rustc_middle::ty::GenericArgs::identity_for_item(tcx, item.def_id)
                            .iter()
                            .skip(t.args.len())
                            .map(|a| match a.kind() {
                                rustc_middle::ty::GenericArgKind::Lifetime(_) => {
                                    tcx.lifetimes.re_erased.into()
                                }
                                _ => a,
                            }),
                    ),
                );
                let proj = Ty::new_projection_from_args(
                    tcx,
                    rustc_middle::ty::IsRigid::No,
                    item.def_id,
                    args,
                );
                self.holds(self.normalize(proj), unknown, &mut HashSet::new())
            })
        })
    }

    /// The type parameters (by index) of the function `callee` whose bounds, instantiated with
    /// `cargs`, have an associated type that holds a raw pointer (`T: Has` with `T = H` and
    /// `<H as Has>::Out = *mut u8`): a value of that associated type may pass to the code that
    /// the summary of `callee` says it hands values of `T` to. If `cargs` are only the arguments
    /// of the parent (an impl method's, `record_use` with `unknown_from`), the parent's bounds.
    fn params_with_raw_assoc_types(
        &self,
        callee: DefId,
        cargs: GenericArgsRef<'tcx>,
    ) -> BTreeSet<u32> {
        let tcx = self.tcx;
        let generics = tcx.generics_of(callee);
        let bounds_of = if generics.count() == cargs.len() {
            Some(callee)
        } else {
            generics.parent.filter(|p| tcx.generics_of(*p).count() == cargs.len())
        };
        let mut out = BTreeSet::new();
        let Some(bounds_of) = bounds_of else {
            return out;
        };
        for clause in tcx.param_env(bounds_of).caller_bounds().into_iter() {
            let Some(t) = clause.as_trait_clause() else {
                continue;
            };
            let identity = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
            let mut ps = BTreeSet::new();
            for a in identity.args.types() {
                ps.extend(self.mentioned_params(a));
            }
            if ps.is_empty() {
                continue;
            }
            let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                .instantiate(tcx, cargs)
                .skip_norm_wip();
            let Some(t) = clause.as_trait_clause() else {
                continue;
            };
            let tr = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
            // (with the bounds of the associated types, transitively: `type A: Tr2` adds
            // `<T as Tr>::A: Tr2`, whose associated types a value may reach; a nesting that Verus
            // gives up on counts as holding one)
            let holds = match self.with_item_bounds(vec![tr]) {
                Ok(trs) => trs.iter().any(|t| self.assoc_types_hold(*t, Unknown::ExceptParams)),
                Err(_) => true,
            };
            if holds {
                out.extend(ps);
            }
        }
        out
    }

    /// `trs`, and the trait references that the bounds of the associated types of their traits
    /// (and supertraits) add (`type Out: Sink`: `<T as Has>::Out: Sink`), transitively. A bound
    /// of an associated type selects an impl that no bound of the callee or the impl names.
    fn with_item_bounds(&self, trs: Vec<TraitRef<'tcx>>) -> Result<Vec<TraitRef<'tcx>>, Why> {
        let tcx = self.tcx;
        let typing_env = self.typing_env();
        let norm = |tr: TraitRef<'tcx>| {
            tcx.try_normalize_erasing_regions(typing_env, Unnormalized::new_wip(tr)).unwrap_or(tr)
        };
        let mut seen: HashSet<TraitRef<'tcx>> = HashSet::new();
        let mut out = vec![];
        let mut work: Vec<TraitRef<'tcx>> = trs.into_iter().map(norm).collect();
        while let Some(tr) = work.pop() {
            if !seen.insert(tr) {
                continue;
            }
            if seen.len() > 64 {
                return err(
                    "code that Verus did not examine (the bounds of associated types are nested too deeply)",
                );
            }
            out.push(tr);
            let mut traits = vec![tr];
            for clause in tcx.param_env(tr.def_id).caller_bounds().into_iter() {
                let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                    .instantiate(tcx, tr.args)
                    .skip_norm_wip();
                if let Some(t) = clause.as_trait_clause() {
                    let sup = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
                    if sup.self_ty() == tr.self_ty() && sup.def_id != tr.def_id {
                        traits.push(sup);
                    }
                }
            }
            for t in traits {
                for item in tcx.associated_items(t.def_id).in_definition_order() {
                    if !matches!(item.kind, rustc_middle::ty::AssocKind::Type { .. }) {
                        continue;
                    }
                    let args = tcx.mk_args_from_iter(
                        t.args.iter().chain(
                            rustc_middle::ty::GenericArgs::identity_for_item(tcx, item.def_id)
                                .iter()
                                .skip(t.args.len())
                                .map(|a| match a.kind() {
                                    rustc_middle::ty::GenericArgKind::Lifetime(_) => {
                                        tcx.lifetimes.re_erased.into()
                                    }
                                    _ => a,
                                }),
                        ),
                    );
                    for clause in
                        tcx.item_bounds(item.def_id).instantiate(tcx, args).skip_norm_wip()
                    {
                        if let Some(c) = clause.as_trait_clause() {
                            work.push(norm(tcx.instantiate_bound_regions_with_erased(c).trait_ref));
                        }
                    }
                }
            }
        }
        Ok(out)
    }

    /// The instantiation of the bounds of `g` with the generic arguments `gargs`: where a type
    /// argument, a bound's type, or an associated type of a bound holds a raw pointer (`T: Tr`
    /// with `T = Holder`), the impls that the bounds select may be run by `g` with a value of
    /// that type, so they must not run code that Verus does not verify with one (`check_impl`);
    /// and the drop glue of the type arguments, which `g` may run, must not run such a `Drop`
    /// impl (`check_drop_glue`). (A type parameter of the calling function counts as holding
    /// one: `g` may run the impl with a value of it.)
    fn check_instantiation(&self, g: DefId, gargs: GenericArgsRef<'tcx>, depth: usize) -> R {
        let tcx = self.tcx;
        if depth > MAX_DEPTH {
            return err(
                "code that Verus did not examine (the instantiations are nested too deeply)",
            );
        }
        if gargs.len() != tcx.generics_of(g).count() {
            return err(
                "a call whose generic arguments Verus does not match to the callee's parameters",
            );
        }
        let holds = |t: Ty<'tcx>| self.holds(t, Unknown::Yes, &mut HashSet::new());
        let mut any_raw = false;
        for t in gargs.types() {
            // (the drop glue of every type argument: a future's state holds no raw pointer by its
            // `Output`)
            self.check_drop_glue(t, depth)?;
            if holds(t) {
                any_raw = true;
            }
            // (a verified generic function item among them, which `g` may call: the impls of its
            // own bounds)
            for a in t.walk() {
                if let Some(TyKind::FnDef(d, fargs)) = a.as_type().map(|u| *u.kind())
                    && is_exec_fn(tcx, d)
                    && let Some((f, fargs)) = self.resolved_callee(d, fargs.skip_binder())
                    && self.handed_to(f) == HandedTo::Verified
                {
                    self.check_instantiation(f, fargs, depth + 1)?;
                }
            }
        }
        let trait_refs: Vec<TraitRef<'tcx>> = tcx
            .param_env(g)
            .caller_bounds()
            .into_iter()
            .filter_map(|clause| {
                let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                    .instantiate(tcx, gargs)
                    .skip_norm_wip();
                clause
                    .as_trait_clause()
                    .map(|t| tcx.instantiate_bound_regions_with_erased(t).trait_ref)
            })
            .collect();
        let trait_refs = self.with_item_bounds(trait_refs)?;
        // (a raw pointer that a type argument supplies through an associated type)
        any_raw |= trait_refs.iter().any(|tr| self.assoc_types_hold(*tr, Unknown::Yes));
        let mut inst = self.inst_of(gargs.types(), |t| self.hands(t, Unknown::ExceptParams));
        inst.raw |= trait_refs.iter().any(|tr| self.assoc_types_hold(*tr, Unknown::ExceptParams));
        for trait_ref in trait_refs {
            // (with any type argument that holds a raw pointer, every bound counts: `g` may hand
            // the value to a method of another bound, `t.m(u)` with `U = *mut u8`)
            if any_raw || trait_ref.args.types().any(holds) {
                self.check_impl(trait_ref, depth, &inst)?;
            }
        }
        Ok(())
    }

    /// The impl that `trait_ref` selects, where a value that holds a raw pointer may reach its
    /// methods: it must not run code that Verus does not verify with one. std's impls count as
    /// std's functions do; an impl of another crate must have no method that Verus does not
    /// verify whose parameters hold a raw pointer, unless it claims
    /// `#[verifier::writes_no_tracked_memory]` or takes a permission. The impl's own bounds are
    /// checked in turn.
    fn check_impl(&self, trait_ref: TraitRef<'tcx>, depth: usize, inst: &Inst) -> R {
        use rustc_middle::traits::ImplSource;
        let tcx = self.tcx;
        // (the trait reference's own arguments and associated types select the impl too:
        // `H: Sink<*mut u8>` hands `*mut u8` to `put(&self, u: U)`)
        let inst = &{
            let own =
                self.inst_of(trait_ref.args.types(), |t| self.hands(t, Unknown::ExceptParams));
            let mut inst = inst.clone();
            inst.raw |= own.raw || self.assoc_types_hold(trait_ref, Unknown::ExceptParams);
            inst.params.extend(own.params);
            inst
        };
        let printed = || {
            format!("{}", rustc_middle::ty::print::PrintTraitRefExt::print_trait_sugared(trait_ref))
        };
        // (a trait without executable methods runs no code; auto traits and markers)
        let has_fns = |tr: DefId| {
            tcx.associated_items(tr)
                .in_definition_order()
                .any(|i| i.is_fn() && is_exec_fn(tcx, i.def_id))
        };
        let is_fn_trait = tcx.is_fn_trait(trait_ref.def_id);
        let is_clone = tcx.lang_items().clone_trait() == Some(trait_ref.def_id);
        // A value that holds a raw pointer, of a type that implements `Any` (or `Error`, which has
        // `downcast_ref`, or a trait with one of them as a supertrait), can be downcast from a
        // `dyn` value back to its type, by code that Verus does not verify too: it would get the
        // raw pointer
        if is_downcast_trait(tcx, trait_ref.def_id)
            && self.holds(trait_ref.self_ty(), Unknown::Yes, &mut HashSet::new())
        {
            let ps = self.mentioned_params(trait_ref.self_ty());
            if self.holds(trait_ref.self_ty(), Unknown::ExceptParams, &mut HashSet::new()) {
                return err(&format!(
                    "this use of `{}` here, for a type that holds a raw pointer: a `dyn` value of it could be downcast back to the type by code that Verus does not verify, which would get the pointer",
                    printed()
                ));
            }
            self.add_hands(&ps);
        }
        if !has_fns(trait_ref.def_id) && !is_fn_trait {
            return Ok(());
        }
        let fail_with = |help: fn(&str) -> R, what: String| -> R {
            help(&format!(
                "this use of `{}` here, which may hand a raw pointer to {what}",
                printed()
            ))
        };
        let fail = |what: String| -> R { fail_with(err, what) };
        let fail_place = |what: String| -> R { fail_with(err_place, what) };
        if depth > MAX_DEPTH {
            return fail(
                "code that Verus did not examine (the impls are nested too deeply)".to_string(),
            );
        }
        let trait_ref = self.reveal_verified_opaques(trait_ref);
        if trait_ref.args.types().any(|t| t.has_opaque_types()) {
            if let TyKind::Alias(_, al) = trait_ref.self_ty().kind()
                && let rustc_middle::ty::AliasTyKind::Opaque { def_id } = al.kind
                && let rustc_hir::OpaqueTyOrigin::AsyncFn { .. } = tcx.opaque_ty_origin(def_id)
                && tcx.lang_items().future_trait() == Some(trait_ref.def_id)
            {
                // (an `async fn`'s future implements `Future` by its body, which is checked)
                return Ok(());
            }
            return fail(
                "the impl of an opaque type, which Verus does not examine here".to_string(),
            );
        }
        let typing_env = self.typing_env();
        let Ok(trait_ref) =
            tcx.try_normalize_erasing_regions(typing_env, Unnormalized::new_wip(trait_ref))
        else {
            return fail("code that Verus could not find (the impl did not resolve)".to_string());
        };
        let candidate = tcx.codegen_select_candidate(rustc_middle::ty::PseudoCanonicalInput {
            typing_env,
            value: trait_ref,
        });
        let holds = |t: Ty<'tcx>| self.holds(t, Unknown::Yes, &mut HashSet::new());
        match candidate {
            Ok(ImplSource::UserDefined(data)) => {
                let impl_did = data.impl_def_id;
                if !is_std_or_builtin(tcx, impl_did) {
                    // each method that the impl defines, or inherits from the trait's defaults
                    for item in tcx.associated_items(trait_ref.def_id).in_definition_order() {
                        if !item.is_fn() || !is_exec_fn(tcx, item.def_id) {
                            continue;
                        }
                        let leaf = tcx
                            .trait_def(trait_ref.def_id)
                            .ancestors(tcx, impl_did)
                            .ok()
                            .and_then(|a| a.leaf_def(tcx, item.def_id));
                        let Some(leaf) = leaf else {
                            return fail("code that Verus did not examine".to_string());
                        };
                        let m = leaf.item.def_id;
                        let trusted = match self.handed_to(m) {
                            HandedTo::Verified => {
                                // (its summary, with the impl's or the trait's arguments; its own
                                // type arguments are chosen by the calls through the bound, which
                                // Verus does not see here)
                                let parent_args = if leaf.item.container_id(tcx) == trait_ref.def_id
                                {
                                    trait_ref.args
                                } else {
                                    data.args
                                };
                                self.record_use(
                                    m,
                                    parent_args,
                                    Some(parent_args.len() as u32),
                                    inst,
                                )?;
                                continue;
                            }
                            h => h == HandedTo::Trusted,
                        };
                        if leaf.item.container_id(tcx) == trait_ref.def_id
                            && is_std_or_builtin(tcx, trait_ref.def_id)
                        {
                            // std's default method (it calls the impl's methods, checked here)
                            continue;
                        }
                        let declared =
                            tcx.fn_sig(m).instantiate_identity().skip_norm_wip().skip_binder();
                        // (the impl's and the method's own type parameters, as the callers
                        // instantiate them: with the calling function's type parameters in the
                        // types that select the impl, it may be a raw pointer; a trusted method
                        // gets the pointers, and its result and what it owns or chooses are
                        // checked below)
                        if !trusted
                            && declared
                                .inputs()
                                .iter()
                                .any(|t| self.hands(*t, Unknown::ExceptParams))
                        {
                            return fail(format!(
                                "`{}`, which Verus does not verify",
                                tcx.def_path_str(m)
                            ));
                        }
                        if !trusted
                            && declared.inputs().iter().any(|t| self.hands(*t, Unknown::Yes))
                        {
                            self.hands_if_params(inst, || {
                                fail(format!(
                                    "`{}`, which Verus does not verify",
                                    tcx.def_path_str(m)
                                ))
                            })?;
                        }
                        // (its result, with the impl's arguments and the stand-in for the
                        // method's own type parameters, which the code that calls it chooses)
                        let owner_args = if leaf.item.container_id(tcx) == impl_did {
                            data.args
                        } else {
                            trait_ref.args
                        };
                        let own = rustc_middle::ty::GenericArgs::identity_for_item(tcx, m)
                            .iter()
                            .skip(tcx.generics_of(m).parent_count)
                            .map(|a| match a.as_type() {
                                Some(_) => self.lending_place().into(),
                                None => a,
                            });
                        let margs = tcx.mk_args_from_iter(owner_args.iter().chain(own));
                        let out =
                            tcx.fn_sig(m).instantiate(tcx, margs).skip_norm_wip().skip_binder();
                        if trusted {
                            self.trusted_callee_runs(
                                m,
                                margs,
                                out.inputs(),
                                self.normalize(out.output()),
                                Some(&printed()),
                                Some(inst),
                            )?;
                        } else {
                            let result = self.trusted_result_ty(m, self.normalize(out.output()));
                            let fail_lends = || {
                                fail_place(format!(
                                    "`{}`, which Verus does not verify and whose result could let verified code store a raw pointer where that code may read it later",
                                    tcx.def_path_str(m)
                                ))
                            };
                            if self.lends(result, false, &mut HashSet::new()) {
                                return fail_lends();
                            }
                            if self.lends(result, true, &mut HashSet::new()) {
                                self.hands_if_params(inst, fail_lends)?;
                            }
                            self.lend_types(&[result]);
                        }
                    }
                }
                let trs: Vec<TraitRef<'tcx>> = tcx
                    .param_env(impl_did)
                    .caller_bounds()
                    .into_iter()
                    .filter_map(|clause| {
                        let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                            .instantiate(tcx, data.args)
                            .skip_norm_wip();
                        clause
                            .as_trait_clause()
                            .map(|t| tcx.instantiate_bound_regions_with_erased(t).trait_ref)
                    })
                    .collect();
                let trs = self.with_item_bounds(trs)?;
                let any_raw = data.args.types().any(holds)
                    || trs.iter().any(|tr| self.assoc_types_hold(*tr, Unknown::Yes));
                for tr in trs {
                    if any_raw || tr.args.types().any(holds) {
                        self.check_impl(tr, depth + 1, inst)?;
                    }
                }
                Ok(())
            }
            // a bound of the calling function: its callers check the instantiation
            Ok(ImplSource::Param(_)) => Ok(()),
            // The impl of a `dyn` value's type: checked where verified code made the value (the
            // coercion), or code that Verus does not verify made it, with values of its own. The
            // trait's other type arguments are values that pass to that impl (`dyn Fn(*mut u8)`
            // called through `Box<dyn Fn(*mut u8)>`'s impl of `Fn`); a type parameter of the
            // calling function among them counts, since no instantiation selects this impl
            Ok(ImplSource::Builtin(
                rustc_trait_selection::traits::BuiltinImplSource::Object(_)
                | rustc_trait_selection::traits::BuiltinImplSource::TraitUpcasting(_),
                _,
            )) => {
                // (a type parameter of the calling function among them goes into its summary: no
                // instantiation selects this impl)
                for t in trait_ref.args.types().skip(1) {
                    if self.hands(t, Unknown::ExceptParams) {
                        return fail(
                            "the impl of a `dyn` value, which may be one that Verus does not verify"
                                .to_string(),
                        );
                    }
                    if self.hands(t, Unknown::Yes) {
                        self.add_hands(&self.mentioned_params(t));
                    }
                }
                Ok(())
            }
            Ok(ImplSource::Builtin(..)) => {
                let self_ty = trait_ref.self_ty();
                if is_fn_trait {
                    // calling a closure, function item or function pointer
                    return match self_ty.kind() {
                        TyKind::Closure(d, _) if self.handed_to(*d) == HandedTo::Verified => Ok(()),
                        TyKind::FnDef(d, fargs) => match self.handed_to(*d) {
                            // (its summary, and the impls of its bounds, which it runs)
                            HandedTo::Verified => {
                                let fa = fargs.skip_binder();
                                self.record_use(*d, fa, None, &Inst::default())?;
                                self.check_instantiation(*d, fa, depth + 1)
                            }
                            h => {
                                let sig = tcx
                                    .fn_sig(*d)
                                    .instantiate(tcx, fargs.skip_binder())
                                    .skip_norm_wip()
                                    .skip_binder();
                                // (a trusted function gets the pointers; its result and what it
                                // owns or chooses are checked)
                                if h == HandedTo::Trusted {
                                    return self.trusted_callee_runs(
                                        *d,
                                        fargs.skip_binder(),
                                        sig.inputs(),
                                        self.normalize(sig.output()),
                                        Some(&printed()),
                                        Some(inst),
                                    );
                                }
                                let fail_d = || {
                                    fail(format!(
                                        "`{}`, which Verus does not verify",
                                        tcx.def_path_str(*d)
                                    ))
                                };
                                if sig
                                    .inputs()
                                    .iter()
                                    .any(|t| self.hands(*t, Unknown::ExceptParams))
                                {
                                    return fail_d();
                                }
                                if sig.inputs().iter().any(|t| self.hands(*t, Unknown::Yes)) {
                                    self.hands_if_params(inst, fail_d)?;
                                }
                                let out = self.trusted_result_ty(*d, self.normalize(sig.output()));
                                let fail_lends = || {
                                    fail_place(format!(
                                        "`{}`, which Verus does not verify and whose result could let verified code store a raw pointer where that code may read it later",
                                        tcx.def_path_str(*d)
                                    ))
                                };
                                if self.lends(out, false, &mut HashSet::new()) {
                                    return fail_lends();
                                }
                                if self.lends(out, true, &mut HashSet::new()) {
                                    self.hands_if_params(inst, fail_lends)?;
                                }
                                self.lend_types(&[out]);
                                Ok(())
                            }
                        },
                        _ => fail("a function that Verus does not know".to_string()),
                    };
                }
                if is_clone {
                    // a built-in `Clone` (tuples, arrays, closures) clones the components
                    let comps: Vec<Ty<'tcx>> = match self_ty.kind() {
                        TyKind::Tuple(ts) => ts.iter().collect(),
                        TyKind::Array(t, _) => vec![*t],
                        TyKind::Closure(_, cargs) => {
                            cargs.as_closure().upvar_tys().iter().collect()
                        }
                        _ => vec![],
                    };
                    for c in comps {
                        let tr = TraitRef::new(tcx, trait_ref.def_id, [c]);
                        self.check_impl(tr, depth + 1, inst)?;
                    }
                }
                // (other built-in impls run no code of a crate's: `Sized`, `Copy`, pointer
                // metadata, discriminants, ...)
                Ok(())
            }
            Err(_) => fail("code that Verus could not find (the impl did not resolve)".to_string()),
        }
    }

    /// The generic arguments of the `Drop` impl `drop_fn` that dropping a value of type `t` runs
    /// (the impl's parameters, in the impl's order, which may differ from the datatype's)
    fn drop_impl_args(&self, t: Ty<'tcx>, drop_fn: DefId) -> Option<GenericArgsRef<'tcx>> {
        let tcx = self.tcx;
        let trait_fn = tcx.associated_item(drop_fn).trait_item_def_id()?;
        let args = tcx.erase_and_anonymize_regions(tcx.mk_args(&[t.into()]));
        match Instance::try_resolve(tcx, self.typing_env(), trait_fn, args) {
            Ok(Some(instance)) if instance.def_id() == drop_fn => Some(instance.args),
            _ => None,
        }
    }

    /// The drop glue of a value of type `ty`: it must not run a `Drop` impl that Verus does not
    /// verify of a type that holds a raw pointer (std's drop no raw pointer they hold: they own
    /// their contents, and are parametric in their type arguments)
    fn check_drop_glue(&self, ty: Ty<'tcx>, depth: usize) -> R {
        let tcx = self.tcx;
        let ty = self.reveal_verified_opaques(ty);
        let mut glue = vec![];
        crate::mir_drops::drop_glue_of(tcx, self.typing_env(), ty, &mut HashSet::new(), &mut glue);
        for g in glue {
            // A future's state: its captures and the values it keeps across `await` points,
            // which dropping it drops
            if let crate::mir_drops::DropGlue::Unknown(t) = g
                && let TyKind::Coroutine(def, cargs) = t.kind()
            {
                // (a future whose state is being walked further up is checked there)
                if !self.drop_coroutines.borrow_mut().insert(t) {
                    continue;
                }
                let saved = tcx.coroutine_hidden_types(*def).instantiate(tcx, *cargs);
                let saved = tcx.instantiate_bound_regions_with_erased(saved.skip_norm_wip());
                let r = cargs
                    .as_coroutine()
                    .upvar_tys()
                    .iter()
                    .chain(saved.types.iter())
                    .try_for_each(|u| self.check_drop_glue(u, depth));
                self.drop_coroutines.borrow_mut().remove(&t);
                r?;
                continue;
            }
            // (other unknown glue: a type parameter's, checked where it is instantiated; a `dyn`
            // value's, checked where verified code made the value)
            if let crate::mir_drops::DropGlue::Impl(t, drop_fn) = g {
                if is_std_or_builtin(tcx, drop_fn) {
                    continue;
                }
                match self.handed_to(drop_fn) {
                    // (a trusted `Drop` impl gets `&mut self`: an out-parameter, and a value that it
                    // owns)
                    HandedTo::Trusted => {
                        let Some(args) = self.drop_impl_args(t, drop_fn) else {
                            return err(&format!(
                                "dropping a value of type `{t}` here, whose `Drop` impl Verus does not verify and did not resolve"
                            ));
                        };
                        let place = Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, t);
                        self.trusted_callee_runs(
                            drop_fn,
                            args,
                            &[place],
                            tcx.types.unit,
                            None,
                            None,
                        )?;
                        continue;
                    }
                    // A verified `Drop` impl: its summary and the impls of its bounds, with the
                    // impl's own arguments (its parameters may be in another order than the
                    // datatype's)
                    HandedTo::Verified => {
                        let Some(args) = self.drop_impl_args(t, drop_fn) else {
                            return err(&format!(
                                "dropping a value of type `{t}` here, whose `Drop` impl Verus did not resolve"
                            ));
                        };
                        self.record_use(drop_fn, args, None, &Inst::default())?;
                        self.check_instantiation(drop_fn, args, depth + 1)?;
                        continue;
                    }
                    _ => {}
                }
                if self.holds(t, Unknown::ExceptParams, &mut HashSet::new()) {
                    return err(&format!(
                        "dropping a value of type `{t}` here, whose `Drop` impl Verus does not verify and which holds a raw pointer"
                    ));
                }
                // (with a type parameter of the calling function in the type, it may hold one)
                if self.holds(t, Unknown::Yes, &mut HashSet::new()) {
                    self.add_hands(&self.mentioned_params(t));
                }
            }
        }
        Ok(())
    }

    /// An unsizing coercion from the type `from` to the type `to` (`&A as &dyn Tr`, `Box<A>` to
    /// `Box<dyn Tr>`): if `A` holds a raw pointer, the `dyn` value's methods and drop glue are
    /// `A`'s, which must not run code that Verus does not verify with it
    fn check_unsize(&self, from: Ty<'tcx>, to: Ty<'tcx>) -> R {
        let tcx = self.tcx;
        let Some((a, dyn_ty)) = unsize_source_and_dyn(from, to) else {
            return Ok(());
        };
        // (a function item counts by its signature: `ext::<T> as &dyn Fn(T)`)
        // (or the `dyn` type's trait arguments do: `&h as &dyn Sink<*mut u8>`)
        if !self.hands(a, Unknown::Yes) && !self.dyn_holds_by_traits(dyn_ty, &mut HashSet::new()) {
            return Ok(());
        }
        let inst = self.inst_of(std::iter::once(a), |t| self.hands(t, Unknown::ExceptParams));
        self.check_drop_glue(a, 0)?;
        let TyKind::Dynamic(preds, ..) = dyn_ty.kind() else {
            return Ok(());
        };
        if let Some(principal) = preds.principal() {
            let tr = tcx.instantiate_bound_regions_with_erased(principal).with_self_ty(tcx, a);
            self.check_impl(tr, 0, &inst)?;
            // (the supertraits' methods can be called through the `dyn` value too)
            for clause in tcx.param_env(tr.def_id).caller_bounds().into_iter() {
                let clause = rustc_middle::ty::EarlyBinder::bind(tcx, clause)
                    .instantiate(tcx, tr.args)
                    .skip_norm_wip();
                if let Some(t) = clause.as_trait_clause() {
                    let sup = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
                    self.check_impl(sup, 0, &inst)?;
                }
            }
        }
        Ok(())
    }

    /// The opaque types (`-> impl Tr`) that the verified function `def` defines: where the hidden
    /// type holds a raw pointer, the impls of the opaque type's bounds for it, and its drop glue,
    /// are the opaque value's, which must not run code that Verus does not verify with one (as
    /// for a coercion to `dyn`)
    fn check_opaque_defs(
        &self,
        def: rustc_span::def_id::LocalDefId,
        out: &mut Vec<HandoverFinding>,
    ) {
        let tcx = self.tcx;
        for (opaque, hidden) in tcx.typeck(def).hidden_types.iter() {
            let def_id = opaque.to_def_id();
            if !matches!(tcx.opaque_ty_origin(def_id), rustc_hir::OpaqueTyOrigin::FnReturn { .. }) {
                continue;
            }
            let ty = hidden.ty.instantiate_identity().skip_norm_wip();
            if !self.holds(ty, Unknown::Yes, &mut HashSet::new()) {
                continue;
            }
            self.span.set(hidden.span);
            let inst = self.inst_of(std::iter::once(ty), |t| self.hands(t, Unknown::ExceptParams));
            let mut r = self.check_drop_glue(ty, 0);
            if r.is_ok() {
                for clause in tcx.item_bounds(def_id).instantiate_identity().skip_norm_wip().iter()
                {
                    if let Some(t) = clause.as_trait_clause() {
                        let tr = tcx.instantiate_bound_regions_with_erased(t).trait_ref;
                        let tr = TraitRef::new(
                            tcx,
                            tr.def_id,
                            std::iter::once(rustc_middle::ty::GenericArg::from(ty))
                                .chain(tr.args.iter().skip(1)),
                        );
                        r = self.check_impl(tr, 0, &inst);
                        if r.is_err() {
                            break;
                        }
                    }
                }
            }
            if let Err(why) = r {
                out.push(HandoverFinding { span: hidden.span, msg: why.msg, help: why.help });
            }
        }
    }

    /// The uses of verified functions as values (a function item that is cast to a function
    /// pointer, or passed as a `Fn` argument): their summaries apply to the item's type arguments,
    /// also where the callee that runs it is not known (the call of a function item is a use
    /// where it is called)
    fn check_fn_values(&self, body: &Body<'tcx>) {
        struct Values<'a, 'tcx> {
            body: &'a Body<'tcx>,
            found: Vec<(Span, DefId, GenericArgsRef<'tcx>)>,
        }
        impl<'tcx> rustc_middle::mir::visit::Visitor<'tcx> for Values<'_, 'tcx> {
            fn visit_terminator(
                &mut self,
                term: &rustc_middle::mir::Terminator<'tcx>,
                location: rustc_middle::mir::Location,
            ) {
                match &term.kind {
                    // (the function that a call runs is a use of its own: `check_call`)
                    TerminatorKind::Call { args, .. } | TerminatorKind::TailCall { args, .. } => {
                        for a in args.iter() {
                            self.visit_operand(&a.node, location);
                        }
                    }
                    _ => self.super_terminator(term, location),
                }
            }
            fn visit_operand(
                &mut self,
                op: &rustc_middle::mir::Operand<'tcx>,
                location: rustc_middle::mir::Location,
            ) {
                if let rustc_middle::mir::Operand::Constant(c) = op
                    && let TyKind::FnDef(d, args) = c.const_.ty().kind()
                {
                    self.found.push((self.body.source_info(location).span, *d, args.skip_binder()));
                }
            }
        }
        let mut v = Values { body, found: vec![] };
        rustc_middle::mir::visit::Visitor::visit_body(&mut v, body);
        for (span, f, args) in v.found {
            if !is_exec_fn(self.tcx, f) {
                continue;
            }
            self.span.set(span);
            if let Some((g, gargs)) = self.resolved_callee(f, args)
                && self.handed_to(g) == HandedTo::Verified
            {
                let _ = self.record_use(g, gargs, None, &Inst::default());
            }
        }
    }

    /// The local of `body` that holds a `Context` supplied by an executor that Verus does not
    /// verify: the `cx` parameter of a verified `Future::poll` impl, the resume argument of a
    /// verified `async` body. A parameter of any other function, of a closure, or a field of a
    /// parameter does not count: verified code may call those with a `Context` that it made.
    fn context_root(&self, body: &Body<'tcx>) -> Option<rustc_middle::mir::Local> {
        let tcx = self.tcx;
        let def = body.source.def_id();
        let n = body.arg_count;
        if n < 2 {
            return None;
        }
        let l = rustc_middle::mir::Local::from_usize(n);
        let is_async = tcx.is_coroutine(def) && tcx.coroutine_is_async(def);
        let is_poll_impl = n == 2
            && matches!(tcx.def_kind(def), DefKind::AssocFn)
            && tcx.opt_associated_item(def).is_some_and(|i| {
                i.trait_item_def_id().is_some_and(|t| {
                    tcx.is_lang_item(t, rustc_hir::attrs::lang_items::LangItem::FuturePoll)
                })
            })
            && is_context_ref(tcx, body.local_decls[l].ty);
        (is_async || is_poll_impl).then_some(l)
    }

    /// Does the local `l` of `body` hold a `Context` that an executor supplied (`context_root`,
    /// or the `get_context` of an `async` body's resume argument), as opposed to one that the
    /// body or its caller made (`Context::from_waker`)? Every assignment to `l` must copy or
    /// borrow such a local, and the root must not escape (`context_root_confined`).
    fn received_context(
        &self,
        body: &Body<'tcx>,
        l: rustc_middle::mir::Local,
        visiting: &mut HashSet<rustc_middle::mir::Local>,
    ) -> bool {
        // (a local that is being checked: a resume argument that a `yield` copies back and forth)
        if !visiting.insert(l) {
            return true;
        }
        let r = self.received_context_defs(body, l, visiting);
        visiting.remove(&l);
        r
    }

    fn received_context_defs(
        &self,
        body: &Body<'tcx>,
        l: rustc_middle::mir::Local,
        visiting: &mut HashSet<rustc_middle::mir::Local>,
    ) -> bool {
        let tcx = self.tcx;
        let is_root = self.context_root(body) == Some(l);
        let mut defined = false;
        for (_, data) in body.basic_blocks.iter_enumerated() {
            for stmt in data.statements.iter() {
                if let StatementKind::Assign(assign) = &stmt.kind
                    && assign.0.local == l
                {
                    defined = true;
                    if !assign.0.projection.is_empty() {
                        return false;
                    }
                    let ops: Vec<&Operand<'tcx>> = match &assign.1 {
                        Rvalue::Use(op, ..) | Rvalue::Cast(_, op, _) => vec![op],
                        Rvalue::Ref(_, _, pl) => {
                            if !only_derefs(tcx, body, pl)
                                || !self.received_context(body, pl.local, visiting)
                            {
                                return false;
                            }
                            vec![]
                        }
                        // (`ResumeTy(ptr)`)
                        Rvalue::Aggregate(_, ops) if !ops.is_empty() => ops.iter().collect(),
                        _ => return false,
                    };
                    for op in ops {
                        match op {
                            Operand::Copy(pl) | Operand::Move(pl) => {
                                if !only_derefs(tcx, body, pl)
                                    || !self.received_context(body, pl.local, visiting)
                                {
                                    return false;
                                }
                            }
                            _ => return false,
                        }
                    }
                }
            }
            if let TerminatorKind::Call { func, args, destination, .. } = &data.terminator().kind
                && destination.local == l
            {
                defined = true;
                // (`get_context(resume argument)`; the ties of Verus's lifetime check return
                // their first argument)
                let passes_first = match func.ty(body, tcx).kind() {
                    TyKind::FnDef(f, _)
                        if tcx.is_lang_item(
                            *f,
                            rustc_hir::attrs::lang_items::LangItem::GetContext,
                        ) =>
                    {
                        true
                    }
                    TyKind::FnDef(f, _)
                        if matches!(
                            self.verus_items.id_to_name.get(f),
                            Some(VerusItem::MutableReferenceTie)
                                | Some(VerusItem::TwoPhaseMutableReferenceTie)
                        ) =>
                    {
                        true
                    }
                    _ => false,
                };
                match args.first().map(|a| &a.node) {
                    Some(Operand::Copy(pl) | Operand::Move(pl))
                        if passes_first
                            && only_derefs(tcx, body, pl)
                            && self.received_context(body, pl.local, visiting) => {}
                    _ => return false,
                }
            }
        }
        is_root || defined
    }

    /// Does the received `Context` of `body` (`context_root`) only flow where `received_context`
    /// follows it, and end as the `Context` argument of a call of `Future::poll`? Anything else
    /// (a call of another function, which may write a `Context` that it made through it, a store
    /// through it, a use that this does not know) makes it not received: fail closed.
    ///
    /// With `shared_ok`, a shared reborrow of the `Context` (`&*cx`: `cx.waker()`) is not followed:
    /// nothing can be written through it.
    fn context_root_confined(&self, body: &Body<'tcx>, shared_ok: bool) -> bool {
        match self.context_root(body) {
            Some(root) => self.confined_from(body, root, shared_ok),
            None => false,
        }
    }

    /// `context_root_confined` with the parameter `root` of `body` as the root
    fn confined_from(
        &self,
        body: &Body<'tcx>,
        root: rustc_middle::mir::Local,
        shared_ok: bool,
    ) -> bool {
        let tcx = self.tcx;
        let mut fam: HashSet<rustc_middle::mir::Local> = HashSet::new();
        fam.insert(root);
        let mentions = |fam: &HashSet<rustc_middle::mir::Local>,
                        f: &mut dyn FnMut(&mut Mentions<'_>)| {
            let mut m = Mentions { fam, hit: false };
            f(&mut m);
            m.hit
        };
        loop {
            let before = fam.len();
            let mut new = vec![];
            for (bb, data) in body.basic_blocks.iter_enumerated() {
                for (i, stmt) in data.statements.iter().enumerate() {
                    let loc = rustc_middle::mir::Location { block: bb, statement_index: i };
                    if !mentions(&fam, &mut |m| {
                        rustc_middle::mir::visit::Visitor::visit_statement(m, stmt, loc)
                    }) {
                        continue;
                    }
                    match &stmt.kind {
                        StatementKind::Assign(assign)
                            if shared_ok
                                && assign.0.projection.is_empty()
                                && matches!(
                                    &assign.1,
                                    Rvalue::Ref(_, rustc_middle::mir::BorrowKind::Shared, pl)
                                        if only_derefs(tcx, body, pl)
                                            && fam.contains(&pl.local)
                                ) => {}
                        StatementKind::Assign(assign)
                            if assign.0.projection.is_empty()
                                && matches!(
                                    &assign.1,
                                    Rvalue::Use(..)
                                        | Rvalue::Cast(..)
                                        | Rvalue::Ref(..)
                                        | Rvalue::Aggregate(..)
                                ) =>
                        {
                            new.push(assign.0.local)
                        }
                        // (a `yield`'s resume argument, copied back: `_2 = move _N` is the
                        // assignment above)
                        _ => return false,
                    }
                }
                let term = data.terminator();
                let loc = rustc_middle::mir::Location {
                    block: bb,
                    statement_index: data.statements.len(),
                };
                if !mentions(&fam, &mut |m| {
                    rustc_middle::mir::visit::Visitor::visit_terminator(m, term, loc)
                }) {
                    continue;
                }
                match &term.kind {
                    TerminatorKind::Call { func, args, destination, .. } => {
                        let fam_arg = |a: &rustc_span::Spanned<Operand<'tcx>>| {
                            matches!(&a.node, Operand::Copy(pl) | Operand::Move(pl)
                                if only_derefs(tcx, body, pl) && fam.contains(&pl.local))
                        };
                        let kind = match func.ty(body, tcx).kind() {
                            TyKind::FnDef(f, _)
                                if tcx.is_lang_item(
                                    *f,
                                    rustc_hir::attrs::lang_items::LangItem::GetContext,
                                ) || matches!(
                                    self.verus_items.id_to_name.get(f),
                                    Some(VerusItem::MutableReferenceTie)
                                        | Some(VerusItem::TwoPhaseMutableReferenceTie)
                                ) =>
                            {
                                1
                            }
                            TyKind::FnDef(f, _)
                                if tcx.is_lang_item(
                                    *f,
                                    rustc_hir::attrs::lang_items::LangItem::FuturePoll,
                                ) =>
                            {
                                2
                            }
                            _ => return false,
                        };
                        let only_at = if kind == 1 { 0 } else { 1 };
                        if args.len() <= only_at
                            || !fam_arg(&args[only_at])
                            || args.iter().enumerate().any(|(i, a)| {
                                i != only_at
                                    && mentions(&fam, &mut |m| {
                                        rustc_middle::mir::visit::Visitor::visit_operand(
                                            m, &a.node, loc,
                                        )
                                    })
                            })
                            || (kind == 2 && fam.contains(&destination.local))
                        {
                            return false;
                        }
                        if kind == 1 {
                            new.push(destination.local);
                        }
                    }
                    // (the argument that an executor passes in)
                    TerminatorKind::Yield { value, resume_arg, .. }
                        if !mentions(&fam, &mut |m| {
                            rustc_middle::mir::visit::Visitor::visit_operand(m, value, loc)
                        }) && resume_arg.projection.is_empty() => {}
                    _ => return false,
                }
            }
            fam.extend(new);
            if fam.len() == before {
                return true;
            }
        }
    }

    /// Does a value of type `ty` hold a `&mut Context`: is it one, or does it contain one in a
    /// type argument, a field (also of a closure or `async` body's captures), a tuple or a
    /// reference?
    fn holds_mut_context(&self, ty: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        let tcx = self.tcx;
        if !seen.insert(ty) {
            return false;
        }
        if is_context_ref(tcx, ty) && matches!(ty.kind(), TyKind::Ref(_, _, Mutability::Mut)) {
            return true;
        }
        match ty.kind() {
            TyKind::Adt(adt, args) => {
                args.types().any(|t| self.holds_mut_context(t, seen))
                    || adt.all_fields().any(|f| {
                        let fty = f.ty(tcx, args).skip_norm_wip();
                        self.holds_mut_context(fty, seen)
                    })
            }
            TyKind::Ref(_, t, _)
            | TyKind::RawPtr(t, _)
            | TyKind::Slice(t)
            | TyKind::Array(t, _) => self.holds_mut_context(*t, seen),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.holds_mut_context(t, seen)),
            TyKind::Closure(_, args) | TyKind::Coroutine(_, args) => {
                args.types().any(|t| self.holds_mut_context(t, seen))
            }
            _ => false,
        }
    }

    /// The argument types of a call in `body`: for `Future::poll`, a `Context` argument that the
    /// body received does not count (the `.await` of a future that Verus does not verify passes on
    /// the resume argument, and a `poll` that delegates passes on its parameter; where verified
    /// code made the `Context`, it counts)
    fn call_arg_tys(
        &self,
        body: &Body<'tcx>,
        func: &Operand<'tcx>,
        args: &[rustc_span::Spanned<Operand<'tcx>>],
    ) -> Vec<Ty<'tcx>> {
        let tcx = self.tcx;
        let is_poll = matches!(func.ty(body, tcx).kind(),
            TyKind::FnDef(f, _) if tcx.is_lang_item(*f, rustc_hir::attrs::lang_items::LangItem::FuturePoll));
        args.iter()
            .map(|a| {
                let ty = a.node.ty(body, tcx);
                if is_poll
                    && is_context_ref(tcx, ty)
                    && let Operand::Copy(pl) | Operand::Move(pl) = &a.node
                    && only_derefs(tcx, body, pl)
                    && self.received_context(body, pl.local, &mut HashSet::new())
                    // (a shared reborrow of the root, `cx.waker()`, writes nothing: it does not
                    // count against the `Context` that is handed on)
                    && self.context_root_confined(body, true)
                {
                    return tcx.types.unit;
                }
                ty
            })
            .collect()
    }

    /// A call of `Future::poll` whose `Context` argument is one that was made (it is not the
    /// received one): the callee may be a `poll` that Verus verifies, which passes the `Context` on
    /// to code that it does not verify, so the call counts as handing the `Context` over
    fn poll_made_context(
        &self,
        body: &Body<'tcx>,
        func: &Operand<'tcx>,
        arg_tys: &[Ty<'tcx>],
    ) -> R {
        let tcx = self.tcx;
        if let TyKind::FnDef(f, _) = func.ty(body, tcx).kind()
            && tcx.is_lang_item(*f, rustc_hir::attrs::lang_items::LangItem::FuturePoll)
            && arg_tys.iter().any(|t| is_context_ref(tcx, *t) && self.hands(*t, Unknown::Yes))
        {
            return err(
                "handing a raw pointer to `Future::poll` here: its `Context` is one that verified code made or got from a verified function, and the `poll` that runs may pass it on to code that Verus does not verify",
            );
        }
        Ok(())
    }

    /// A verified `Drop` impl of a type that lends a place (the same measure as for the results of
    /// trusted code, `lends`, with every own type parameter of the impl counted as lending): its
    /// `&mut self` may be a value that code that Verus does not verify owned and changed, so that
    /// the `Drop` impl stores a raw pointer into a place that this code reads later. The type that
    /// the impl is for is measured as the impl declares it, so a hidden type (a projection that
    /// rustc cannot normalize) lends too.
    fn verified_drop_lends(&self, did: DefId) -> Option<HandoverFinding> {
        let tcx = self.tcx;
        let imp = tcx.trait_impl_of_assoc(did)?;
        let trait_id = tcx.impl_trait_ref(imp).skip_binder().def_id;
        if !tcx.is_lang_item(trait_id, rustc_hir::attrs::lang_items::LangItem::Drop) {
            return None;
        }
        let lending = self.lending_place();
        let args = tcx.mk_args_from_iter(
            rustc_middle::ty::GenericArgs::identity_for_item(tcx, imp)
                .iter()
                .map(|a| if a.as_type().is_some() { lending.into() } else { a }),
        );
        let ty = tcx.type_of(imp).instantiate(tcx, args).skip_norm_wip();
        if !self.lends(ty, true, &mut HashSet::new()) {
            return None;
        }
        let ty = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
        Some(HandoverFinding {
            span: tcx.def_span(did),
            msg: format!(
                "Verus does not support a `Drop` impl in verified code for `{ty}`, which lends a place (a mutable reference to, or a value with interior mutability that holds, a raw pointer, in a field or type argument, or a type parameter or hidden type that could be one): code that Verus does not verify may own a value of this type and change it, so that its `drop` stores a raw pointer where that code may read it later, and then that code could write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`)"
            ),
            help: HELP_DROP,
        })
    }

    /// The checks in the MIR `body`
    fn check_body(&self, body: &Body<'tcx>, out: &mut Vec<HandoverFinding>) {
        let tcx = self.tcx;
        self.check_fn_values(body);
        let mut report = |span: Span, r: R| {
            if let Err(why) = r {
                out.push(HandoverFinding { span, msg: why.msg, help: why.help });
            }
        };
        // The `Context` that an executor supplied must stay what it was, whether or not this body
        // polls with it: a verified `poll` or `async` body that writes a made `Context` through
        // it, or keeps it, would make the executor (or a later `poll`) hold a pointer that
        // verified code tracks
        if self.context_root(body).is_some() && !self.context_root_confined(body, true) {
            report(
                body.span,
                err(
                    "a verified `Future::poll` or `async` body that writes through the `Context` it received, keeps it, or hands it to anything but the `Context` argument of `Future::poll`: the code that runs next (the executor, a later `poll`) may then hold a `Context` that verified code made",
                ),
            );
        }
        // A verified function, with a parameter other than the root that holds a `&mut Context`
        // (also in a field, a tuple or a reference; a root's `Self` with such a field): unverified
        // code may call it with the `Context` that the executor supplied, so the parameter is
        // confined the same way
        {
            let root = self.context_root(body);
            for i in 1..=body.arg_count {
                let l = rustc_middle::mir::Local::from_usize(i);
                if Some(l) != root
                    && self.holds_mut_context(body.local_decls[l].ty, &mut HashSet::new())
                    && !self.confined_from(body, l, true)
                {
                    report(
                        body.span,
                        err(
                            "a verified function with a parameter that holds a `&mut Context` and that writes through it, keeps it, or hands it to anything but the `Context` argument of `Future::poll`: code that Verus does not verify may call it with the `Context` that the executor supplied, and then the executor (or a later `poll`) may hold a `Context` that verified code made",
                        ),
                    );
                    break;
                }
            }
        }
        for (_, data) in body.basic_blocks.iter_enumerated() {
            for stmt in data.statements.iter() {
                self.span.set(stmt.source_info.span);
                if let StatementKind::Assign(assign) = &stmt.kind
                    && let Rvalue::Cast(
                        CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                        op,
                        to,
                    ) = &assign.1
                {
                    report(stmt.source_info.span, self.check_unsize(op.ty(body, tcx), *to));
                }
            }
            let term = data.terminator();
            let span = term.source_info.span;
            self.span.set(span);
            match &term.kind {
                TerminatorKind::Call { func, args, destination, .. } => {
                    let arg_tys = self.call_arg_tys(body, func, args);
                    let result_ty = destination.ty(body, tcx).ty;
                    let r = match func.ty(body, tcx).kind() {
                        TyKind::FnDef(f, fargs) => {
                            self.check_call(*f, fargs.skip_binder(), &arg_tys, result_ty)
                        }
                        // (a function pointer: any function)
                        _ => {
                            if arg_tys.iter().any(|t| self.hands(*t, Unknown::Yes)) {
                                err(
                                    "handing a raw pointer to a function value here: Verus does not know which function it is, and it may be one that Verus does not verify",
                                )
                            } else {
                                self.function_value_result(result_ty)
                            }
                        }
                    };
                    report(span, r.and_then(|_| self.poll_made_context(body, func, &arg_tys)));
                }
                TerminatorKind::TailCall { func, args, .. } => {
                    let arg_tys = self.call_arg_tys(body, func, args);
                    let result_ty = body.return_ty();
                    let r = match func.ty(body, tcx).kind() {
                        TyKind::FnDef(f, fargs) => {
                            self.check_call(*f, fargs.skip_binder(), &arg_tys, result_ty)
                        }
                        _ => {
                            if arg_tys.iter().any(|t| self.hands(*t, Unknown::Yes)) {
                                err(
                                    "handing a raw pointer to a function value here: Verus does not know which function it is, and it may be one that Verus does not verify",
                                )
                            } else {
                                self.function_value_result(result_ty)
                            }
                        }
                    };
                    report(span, r.and_then(|_| self.poll_made_context(body, func, &arg_tys)));
                }
                TerminatorKind::Drop { place, .. } => {
                    report(span, self.check_drop_glue(place.ty(body, tcx).ty, 0));
                }
                _ => {}
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Export and import of the lending summaries
// ---------------------------------------------------------------------------------------------

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// `t` in the form that a summary exports (`RawPtrLentTy`): the structure that the measures
    /// look at, with a datatype named by its stable path hash. A type that it does not describe
    /// (a function type, a `dyn` type, a projection, an opaque type, a datatype with a const
    /// parameter) becomes `Lends` (every use is rejected) if it mentions a type parameter or may
    /// hold a raw pointer: stricter than the type.
    fn encode_ty(&self, t: Ty<'tcx>) -> RawPtrLentTy {
        use RawPtrLentTy as L;
        let tcx = self.tcx;
        // (what the encoding does not describe lends: every use is rejected, also where the
        // instantiating type would be accepted)
        let fallback = |t: Ty<'tcx>| {
            if !self.mentioned_params(t).is_empty()
                || self.holds(t, Unknown::Yes, &mut HashSet::new())
                || self.lends(t, true, &mut HashSet::new())
            {
                L::Lends
            } else {
                L::Plain
            }
        };
        match t.kind() {
            TyKind::Param(p) => L::Param(p.index),
            TyKind::Ref(_, u, m) => L::Ref(*m == Mutability::Mut, Arc::new(self.encode_ty(*u))),
            TyKind::RawPtr(u, m) => L::RawPtr(*m == Mutability::Mut, Arc::new(self.encode_ty(*u))),
            TyKind::Tuple(ts) => L::Tuple(ts.iter().map(|u| self.encode_ty(u)).collect()),
            TyKind::Array(u, _) | TyKind::Slice(u) | TyKind::Pat(u, _) => {
                L::Slice(Arc::new(self.encode_ty(*u)))
            }
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never => L::Plain,
            TyKind::Closure(_, cargs) => {
                L::Tuple(cargs.as_closure().upvar_tys().iter().map(|u| self.encode_ty(u)).collect())
            }
            TyKind::Adt(adt, args) => {
                if adt.is_phantom_data() || self.is_ghost_wrapper(adt.did()) {
                    return L::Plain;
                }
                let no_consts = tcx.generics_of(adt.did()).own_params.iter().all(|p| {
                    !matches!(p.kind, rustc_middle::ty::GenericParamDefKind::Const { .. })
                });
                if !no_consts {
                    return fallback(t);
                }
                let (hi, lo) = tcx.def_path_hash(adt.did()).0.split();
                L::Adt(hi.as_u64(), lo.as_u64(), args.types().map(|u| self.encode_ty(u)).collect())
            }
            _ => fallback(t),
        }
    }

    /// The exported form of a lending entry: one `Opaque` for each set of type parameters,
    /// `Lends` if every use is rejected, and its type if it mentions a type parameter
    fn encode_lent(&self, lt: &LentTy<'tcx>, out: &mut Vec<RawPtrLentTy>) {
        if lt.always {
            out.push(RawPtrLentTy::Lends);
        }
        for set in lt.opaque.iter() {
            out.push(RawPtrLentTy::Opaque(set.iter().copied().collect()));
        }
        if !self.mentioned_params(lt.ty).is_empty() {
            out.push(self.encode_ty(lt.ty));
        }
    }
}

/// The type parameters that an exported type mentions
fn encoded_params(t: &RawPtrLentTy, out: &mut BTreeSet<u32>) {
    use RawPtrLentTy as L;
    match t {
        L::Param(i) => {
            out.insert(*i);
        }
        L::Ref(_, u) | L::RawPtr(_, u) | L::Slice(u) => encoded_params(u, out),
        L::Tuple(ts) | L::Adt(_, _, ts) => ts.iter().for_each(|u| encoded_params(u, out)),
        L::Opaque(ps) => out.extend(ps.iter().copied()),
        L::Plain | L::Lends => {}
    }
}

/// The datatype that a stable path hash names, if the crate that defines it is loaded and has it
fn resolve_adt<'tcx>(
    tcx: TyCtxt<'tcx>,
    hi: u64,
    lo: u64,
) -> Option<rustc_middle::ty::AdtDef<'tcx>> {
    let hash = rustc_span::def_id::DefPathHash(
        rustc_data_structures::fingerprint::Fingerprint::new(hi, lo),
    );
    let krate = hash.stable_crate_id();
    let loaded = std::iter::once(rustc_hir::def_id::LOCAL_CRATE)
        .chain(tcx.crates(()).iter().copied())
        .any(|c| tcx.stable_crate_id(c) == krate);
    if !loaded {
        return None;
    }
    let did = tcx.def_path_hash_to_def_id(hash)?;
    matches!(tcx.def_kind(did), DefKind::Struct | DefKind::Enum | DefKind::Union)
        .then(|| tcx.adt_def(did))
}

/// An imported lending entry as a type (`encode_ty`'s inverse). What the type does not describe
/// goes into `opaque` and `always`. A datatype that is not found, or whose type parameters
/// differ (an export that does not match the crate), is treated as a type that Verus does not
/// describe.
fn decode_lent<'tcx>(tcx: TyCtxt<'tcx>, t: &RawPtrLentTy) -> LentTy<'tcx> {
    use RawPtrLentTy as L;
    fn go<'tcx>(tcx: TyCtxt<'tcx>, t: &L, entry: &mut LentTy<'tcx>) -> Ty<'tcx> {
        let mutbl = |m: &bool| if *m { Mutability::Mut } else { Mutability::Not };
        match t {
            L::Param(i) => Ty::new_param(tcx, *i, rustc_span::Symbol::intern("T")),
            L::Ref(m, u) => {
                let u = go(tcx, u, entry);
                Ty::new_ref(tcx, tcx.lifetimes.re_erased, u, mutbl(m))
            }
            L::RawPtr(m, u) => {
                let u = go(tcx, u, entry);
                Ty::new_ptr(tcx, u, mutbl(m))
            }
            L::Tuple(ts) => {
                let ts: Vec<Ty<'tcx>> = ts.iter().map(|u| go(tcx, u, entry)).collect();
                Ty::new_tup(tcx, &ts)
            }
            L::Slice(u) => {
                let u = go(tcx, u, entry);
                Ty::new_slice(tcx, u)
            }
            L::Plain => tcx.types.unit,
            L::Adt(hi, lo, args) => {
                let is_type = |p: &rustc_middle::ty::GenericParamDef| {
                    matches!(p.kind, rustc_middle::ty::GenericParamDefKind::Type { .. })
                };
                let adt = resolve_adt(tcx, *hi, *lo).filter(|adt| {
                    let own = &tcx.generics_of(adt.did()).own_params;
                    own.iter().filter(|p| is_type(p)).count() == args.len()
                        && own.iter().all(|p| {
                            !matches!(p.kind, rustc_middle::ty::GenericParamDefKind::Const { .. })
                        })
                });
                let Some(adt) = adt else {
                    let mut ps = BTreeSet::new();
                    args.iter().for_each(|u| encoded_params(u, &mut ps));
                    if ps.is_empty() {
                        entry.always = true;
                    } else {
                        entry.opaque.push(ps);
                    }
                    return tcx.types.unit;
                };
                let mut tys = args.iter().map(|u| go(tcx, u, entry));
                let gargs: Vec<rustc_middle::ty::GenericArg<'tcx>> = tcx
                    .generics_of(adt.did())
                    .own_params
                    .iter()
                    .map(|p| match p.kind {
                        rustc_middle::ty::GenericParamDefKind::Lifetime => {
                            tcx.lifetimes.re_erased.into()
                        }
                        _ => tys.next().expect("type arguments").into(),
                    })
                    .collect();
                Ty::new_adt(tcx, adt, tcx.mk_args(&gargs))
            }
            L::Opaque(ps) => {
                entry.opaque.push(ps.iter().copied().collect());
                tcx.types.unit
            }
            L::Lends => {
                entry.always = true;
                tcx.types.unit
            }
        }
    }
    let mut entry = LentTy { ty: tcx.types.unit, opaque: vec![], always: false };
    let ty = go(tcx, t, &mut entry);
    entry.ty = ty;
    entry
}

/// The hand-over check of the crate's verified bodies: the findings, and the summaries of the
/// crate's functions (by path, for the functions that hand values of some type parameter), to be
/// exported with them (a function without one counts as handing every type parameter)
pub(crate) fn check_handover<'tcx>(
    tcx: TyCtxt<'tcx>,
    krate: &Krate,
    all: &[Krate],
    verus_items: &VerusItems,
    compiling_vstd_as_core: bool,
    def_id_to_vir_path: impl Fn(DefId) -> Path,
) -> (Vec<HandoverFinding>, HashMap<Path, Vec<u32>>, HashMap<Path, Vec<RawPtrLentTy>>) {
    let mut funs = HashMap::new();
    let mut imported_hands = HashMap::new();
    let mut imported_lent = HashMap::new();
    // (the functions that claim `returns_permission_place`, by the path of the item that states it)
    let mut claimed: HashSet<Path> = HashSet::new();
    let mut claimed_runs: HashSet<Path> = HashSet::new();
    // The local crate and the imported crates as they are, then the merged crate (pruned to what
    // the local crate uses): a verified function that the local crate does not mention is known
    // too
    for f in all.iter().flat_map(|k| k.functions.iter()).chain(krate.functions.iter()) {
        if let Some(ps) = &f.x.attrs.type_params_handed_to_unverified {
            imported_hands.insert(f.x.name.path.clone(), (**ps).clone());
        }
        if let Some(ls) = &f.x.attrs.raw_ptr_lent_types {
            let mut entries: Vec<LentTy<'tcx>> = vec![];
            for l in ls.iter() {
                let e = decode_lent(tcx, l);
                if e.always || !e.opaque.is_empty() || !matches!(l, RawPtrLentTy::Plain) {
                    entries.push(e);
                }
            }
            imported_lent.insert(f.x.name.path.clone(), entries);
        }
        let stated = f.x.proxy.as_ref().map_or(f.x.name.path.clone(), |p| p.x.clone());
        if f.x.attrs.returns_permission_place {
            claimed.insert(stated.clone());
        }
        if f.x.attrs.only_runs_its_closure {
            claimed_runs.insert(stated);
        }
        funs.insert(
            f.x.name.path.clone(),
            FunInfo {
                exec: f.x.mode == Mode::Exec,
                external_body: f.x.attrs.is_external_body,
                proxy: f.x.proxy.is_some(),
                has_body: f.x.body.is_some(),
                claims_no_tracked_writes: f.x.attrs.writes_no_tracked_memory,
                claims_permission_place: f.x.attrs.returns_permission_place,
                claims_only_runs_closure: f.x.attrs.only_runs_its_closure,
            },
        );
    }
    let mut cx = Cx {
        tcx,
        verus_items,
        funs,
        imported_hands,
        imported_lent,
        path_of: &def_id_to_vir_path,
        compiling_vstd_as_core,
        body_id: rustc_span::def_id::CRATE_DEF_ID.to_def_id(),
        dyn_method_depth: std::cell::Cell::new(0),
        dyn_by_traits: std::cell::Cell::new(false),
        span: std::cell::Cell::new(rustc_span::DUMMY_SP),
        facts: Default::default(),
        in_bound_signature: std::cell::Cell::new(false),
        erasing: std::cell::RefCell::new(HashMap::new()),
        drop_coroutines: std::cell::RefCell::new(HashSet::new()),
    };
    let mut findings = vec![];
    for local in tcx.hir_body_owners() {
        let did: DefId = local.to_def_id();
        match tcx.def_kind(did) {
            DefKind::Fn | DefKind::AssocFn => {
                // The claim is about a place that a permission argument tracks
                if claimed.contains(&def_id_to_vir_path(did)) && !cx.takes_permission(did) {
                    findings.push(HandoverFinding {
                        span: tcx.def_span(did),
                        msg: "`#[verifier::returns_permission_place]` is only allowed on a function that takes a permission (a parameter whose own type is `Tracked<P>`, `Tracked<&P>` or `Tracked<&mut P>` for one of vstd's permission types `P`, such as `Tracked<&mut PointsTo<T>>`): the claim says that the reference that the function returns points into memory that such a permission tracks".to_string(),
                        help: HELP_CLAIM,
                    });
                }
                // The claim is about a closure that the function runs or a handle that it
                // consumes
                if claimed_runs.contains(&def_id_to_vir_path(did)) {
                    cx.body_id = did;
                    let sig = tcx.fn_sig(did).instantiate_identity().skip_norm_wip().skip_binder();
                    if !sig.inputs().iter().any(|t| cx.is_callable_arg(*t) || cx.is_handle(*t)) {
                        findings.push(HandoverFinding {
                            span: tcx.def_span(did),
                            msg: "`#[verifier::only_runs_its_closure]` is only allowed on a function that takes a closure (a type parameter with a `Fn` bound, a function pointer, a `dyn Fn`) or a handle (an opaque datatype by value, such as vstd's `JoinHandle<Ret>`): the claim says that the function moves the closure to a new thread, runs it and returns its result, and keeps nothing that it was given".to_string(),
                            help: HELP_CLAIM_RUNS,
                        });
                    }
                }
                if !cx.is_verified_fn(did) {
                    continue;
                }
                cx.body_id = did;
                findings.extend(cx.verified_drop_lends(did));
                cx.check_opaque_defs(local, &mut findings);
            }
            DefKind::Closure => {
                let root = tcx.typeck_root_def_id(did);
                if !matches!(tcx.def_kind(root), DefKind::Fn | DefKind::AssocFn)
                    || !cx.is_verified_fn(root)
                {
                    continue;
                }
                cx.body_id = did;
            }
            DefKind::Static { .. } => {
                // A static that Verus knows: verified code could store a raw pointer in it
                // (through interior mutability: an `AtomicPtr`, a `Mutex`), where code that
                // Verus does not verify may read it
                if !cx.funs.contains_key(&def_id_to_vir_path(did)) {
                    continue;
                }
                cx.body_id = did;
                let ty = tcx.type_of(did).instantiate_identity().skip_norm_wip();
                if cx.holds(ty, Unknown::ExceptParams, &mut HashSet::new()) {
                    findings.push(HandoverFinding {
                        span: tcx.def_span(did),
                        help: HELP,
                        msg: format!(
                            "Verus does not support a static of type `{ty}` in verified code: verified code could store a raw pointer in it, where code that Verus does not verify may read it, and write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`)"
                        ),
                    });
                }
                continue;
            }
            _ => continue,
        }
        let body = tcx.mir_drops_elaborated_and_const_checked(local);
        let body = body.borrow();
        cx.check_body(&body, &mut findings);
    }
    let (hands, lent) = cx.finish_summaries(&mut findings);
    let mut export = HashMap::new();
    for (did, ps) in hands.iter() {
        if did.is_local() && !ps.is_empty() {
            export.insert(def_id_to_vir_path(*did), ps.iter().copied().collect());
        }
    }
    let mut lent_export = HashMap::new();
    for (did, entries) in lent.iter() {
        if !did.is_local() || entries.is_empty() {
            continue;
        }
        let mut enc: Vec<RawPtrLentTy> = vec![];
        for e in entries.iter() {
            cx.encode_lent(e, &mut enc);
        }
        enc.sort_by_key(|e| format!("{e:?}"));
        enc.dedup();
        lent_export.insert(def_id_to_vir_path(*did), enc);
    }
    (findings, export, lent_export)
}

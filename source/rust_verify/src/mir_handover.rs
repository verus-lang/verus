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
//! except to code that takes a permission (a `Tracked` argument holding a value of an opaque
//! tracked datatype, such as `Tracked<&mut PointsTo<T>>`: it is trusted to write tracked memory
//! only through the permissions it takes) or that claims the trusted attribute
//! `#[verifier::writes_no_tracked_memory]` (through the raw pointers that it is handed it writes
//! no memory that a permission tracks, and it hands them to no other such code).
//!
//! A value hands a raw pointer if its type holds one: in a field, a type argument, a tuple, an
//! array, behind a reference, as a std `NonNull`; a closure by its captures; a
//! future by its `Output`; a `dyn` value by its traits' type arguments and associated types and by
//! the signatures of the methods that can be called on it (code that gets the value can call
//! them, and the hidden type's impl may return a raw pointer); and a callable value (a function
//! item, closure) by its signature (the code could call it and get a raw pointer, or have it
//! write one into a place). The pass checks, in the MIR of each verified executable function and
//! of the closures and async blocks in it, where such a value passes to code that Verus does not
//! verify:
//!
//! - a call's arguments: direct calls, trait methods (with the impl that the call selects),
//!   operators and implicit calls (`Deref`, `Index`, ...), calls of closures and function values;
//!   a call through a `dyn` value, or of a trait method whose impl is not known at the call,
//!   counts by the arguments that the impl gets (other than `Self` and the trait's type
//!   arguments, which the coercion to `dyn` and the callers check);
//! - the references to places that such code returns (`-> &'static mut *mut u8`: verified code
//!   could store a raw pointer there, where that code may read it later);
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
//! (`FunctionAttrsX::type_params_handed_to_unverified`), so they hold across crates. A call that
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
//! The assumption that remains is about pointers that such code makes itself (from a reference,
//! an address, or memory it reaches) and about code that Verus does not verify and that calls
//! verified code (as for preconditions, Verus relies on such callers): through such pointers, and
//! through raw pointers that verified functions return to it, it writes no memory whose contents
//! verified code tracks through a permission.
//!
//! The MIR this pass reads is the one Verus builds for lifetime checking (as `mir_drops`'s), which
//! has no ghost variables; calls of spec and proof functions, which do not run, are skipped.

use crate::verus_items::{BuiltinTypeItem, VerusItem, VerusItems};
use rustc_hir::def::DefKind;
use rustc_middle::mir::{Body, CastKind, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    GenericArgsRef, Instance, InstanceKind, Mutability, TraitRef, Ty, TyCtxt, TyKind, TypeFoldable,
    TypeVisitableExt, TypingEnv, Unnormalized,
};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::{BTreeSet, HashMap, HashSet};
use vir::ast::{Krate, Mode, Path};

pub(crate) struct HandoverFinding {
    pub span: Span,
    pub msg: String,
}

/// The help text for each finding
pub(crate) const HELP: &str = "pass the pointer's permission to the function, or, if the function writes through the raw pointers it is handed no memory that a permission tracks (only memory it allocated, for example), mark it `#[verifier::writes_no_tracked_memory]`, a trusted claim";

type R = Result<(), String>;

/// How deep `check_impl`, `check_instantiation` and `check_drop_glue` nest before they fail
const MAX_DEPTH: usize = 8;

/// The message of a finding (`what` says how the pointer is handed over)
fn err<A>(what: &str) -> Result<A, String> {
    Err(format!(
        "Verus does not support {what}: that code could write through the pointer into memory whose contents verified code tracks through a permission (a `PointsTo`), and Verus would keep assuming the old contents"
    ))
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
}

/// What the pass records about the type parameters of verified functions while it checks their
/// bodies, for the summaries (see the module comment)
#[derive(Default)]
struct HandFacts {
    /// the type parameters (by index) whose values each function's body hands to code that Verus
    /// does not verify (other than std)
    direct: HashMap<DefId, BTreeSet<u32>>,
    /// the uses of verified functions with their type arguments
    uses: Vec<HandUse>,
}

/// A call (or other use) of a verified function
struct HandUse {
    span: Span,
    /// the function whose body has the use (for a closure, the function that defines it)
    caller: DefId,
    callee: DefId,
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
    path_of: &'a dyn Fn(DefId) -> Path,
    /// the body being checked (a function, or a closure or async block in one)
    body_id: DefId,
    /// the span of the site being checked (for the uses that the summaries check later)
    span: std::cell::Cell<Span>,
    facts: std::cell::RefCell<HandFacts>,
    /// How many `dyn` types' method signatures `holds` is inside (to bound the walk)
    dyn_method_depth: std::cell::Cell<u32>,
    /// The futures whose state `check_drop_glue` is walking (a recursive `async fn`'s future
    /// holds its own type, boxed)
    drop_coroutines: std::cell::RefCell<HashSet<Ty<'tcx>>>,
}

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

/// Is `did` one of std's containers that own their elements (a value of one that code returns
/// is the only handle to its elements, so that code keeps no pointer to them)? The other std
/// datatypes may share what their type arguments hold (`mpsc::Sender`, `UniqueRc`'s `Weak`), so
/// `lends` counts them by their type arguments.
fn is_owning_std_container<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> bool {
    use rustc_hir::attrs::lang_items::LangItem;
    [
        LangItem::OwnedBox,
        LangItem::Option,
        LangItem::Pin,
        LangItem::UnsafeCell,
        LangItem::ManuallyDrop,
        LangItem::MaybeUninit,
    ]
    .iter()
    .any(|l| tcx.is_lang_item(did, *l))
        || [
            "Result",
            "Vec",
            "VecDeque",
            "BTreeMap",
            "BTreeSet",
            "BinaryHeap",
            "LinkedList",
            "HashMap",
            "HashSet",
            "Cell",
            "RefCell",
            "Mutex",
            "RwLock",
        ]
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

/// `args` with `Self` and the trait's type arguments of the trait method `f` replaced by `()`
/// (for a call whose impl is not known: the impl that runs is chosen where they are known, and
/// the instantiation or the coercion to `dyn` checks it there)
fn without_trait_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    f: DefId,
    args: GenericArgsRef<'tcx>,
) -> GenericArgsRef<'tcx> {
    let n_trait = tcx.trait_of_assoc(f).map(|t| tcx.generics_of(t).count()).unwrap_or(0);
    tcx.mk_args_from_iter(args.iter().enumerate().map(|(i, a)| match a.kind() {
        rustc_middle::ty::GenericArgKind::Type(_) if i < n_trait => tcx.types.unit.into(),
        _ => a,
    }))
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

    /// Does `g` take a permission: a `Tracked` argument that holds a value of an opaque tracked
    /// datatype (`Tracked<&mut PointsTo<T>>`, `Tracked<PointsToRaw>`, a cell's permission)?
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
            }
            _ => false,
        };
        let sig = tcx.fn_sig(g).instantiate_identity().skip_norm_wip().skip_binder();
        sig.inputs().iter().any(|t| {
            t.walk().any(|a| match a.as_type().map(|u| *u.kind()) {
                Some(TyKind::Adt(adt, args)) => {
                    matches!(
                        self.verus_items.id_to_name.get(&adt.did()),
                        Some(VerusItem::BuiltinType(BuiltinTypeItem::Tracked))
                    ) && args
                        .types()
                        .any(|x| x.walk().any(|b| b.as_type().is_some_and(is_permission)))
                }
                _ => false,
            })
        })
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
        if self.info(g).is_some_and(|i| i.claims_no_tracked_writes) || self.takes_permission(g) {
            return HandedTo::Trusted;
        }
        if is_std_or_builtin(tcx, g) {
            return HandedTo::Std;
        }
        if self.is_verified_fn(g) {
            return HandedTo::Verified;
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
                    return args.types().any(|t| self.holds(t, unknown, visited));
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
            TyKind::Alias(..) if unknown != Unknown::No => {
                let t = self.normalize(ty);
                if t != ty && !matches!(t.kind(), TyKind::Alias(..)) {
                    self.holds(t, unknown, visited)
                } else {
                    unknown == Unknown::Yes
                }
            }
            TyKind::Param(_) | TyKind::Alias(..) => unknown == Unknown::Yes,
            // A `dyn` value that verified code made hides a value whose impls of the `dyn` type's
            // traits the coercion checked, and that cannot be downcast if it holds a raw pointer;
            // one that other code made hides that code's values. So it hands out a raw pointer
            // through its traits' arguments and associated types (`dyn Fn(*mut u8)`), and through
            // the signatures of its traits' methods: code that gets the value can call them, and
            // the hidden type's impl, verified code's, may return a raw pointer or store one
            // through a parameter (`dyn Get` with `fn get(&self) -> *mut u8`)
            TyKind::Dynamic(preds, ..) => {
                let in_preds = preds.iter().any(|p| {
                    let p = tcx.instantiate_bound_regions_with_erased(p);
                    let mut tys: Vec<Ty<'tcx>> = vec![];
                    match p {
                        rustc_middle::ty::ExistentialPredicate::Trait(t) => {
                            tys.extend(t.args.types())
                        }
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
                        let erased = rustc_middle::ty::fold_regions(tcx, erased, |_, _| {
                            tcx.lifetimes.re_erased
                        });
                        if erased != ty && !visited.insert(erased) {
                            return false;
                        }
                        let depth = self.dyn_method_depth.get();
                        if depth >= 4 {
                            return true;
                        }
                        self.dyn_method_depth.set(depth + 1);
                        let tr = tcx
                            .instantiate_bound_regions_with_erased(principal)
                            .with_self_ty(tcx, erased);
                        let r = self.trait_methods_mention_raw_ptr(tr, visited);
                        self.dyn_method_depth.set(depth);
                        r
                    })
            }
            TyKind::Closure(..) | TyKind::CoroutineClosure(..) | TyKind::Coroutine(..) => {
                unknown != Unknown::No
            }
            _ => true,
        }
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
    /// to, or an `Rc`/`Arc` (or their `Weak`) of, such a value with interior mutability
    /// (`&AtomicPtr<u8>`, `Arc<Mutex<*mut u8>>`), or a std datatype other than an owning
    /// container with such a value as a type argument (`mpsc::Sender<*mut u8>`,
    /// `MutexGuard<'a, *mut u8>`, `IterMut<'a, *mut u8>`)? (`dyn` values count as holding one; behind such a reference, type
    /// parameters, projections and opaque types do if `unknown_lends`, and projections and opaque
    /// types also elsewhere.)
    fn lends(&self, ty: Ty<'tcx>, unknown_lends: bool, visited: &mut HashSet<Ty<'tcx>>) -> bool {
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
                if is_std_or_builtin(tcx, adt.did()) {
                    // A std datatype counts by its type arguments. `Rc` and `Arc` (and their
                    // `Weak`) give shared access only, so they lend a value with interior
                    // mutability. A container that owns its elements lends none of its own.
                    // Any other (a channel's sender, a guard, an iterator, `UniqueRc`) may keep
                    // a handle to the place that holds its type arguments' values.
                    let did = adt.did();
                    let shared = ["Rc", "Arc", "RcWeak", "ArcWeak"]
                        .iter()
                        .any(|n| is_diag_item(tcx, did, n));
                    let owning = is_owning_std_container(tcx, did);
                    return args.types().any(|t| {
                        (shared && holds_shared(t))
                            || (!shared && !owning && holds(t))
                            || self.lends(t, unknown_lends, visited)
                    });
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
            TyKind::Alias(..) => unknown_lends,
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
        if args.is_empty() && unknown_from.is_none() {
            return Ok(());
        }
        let span = self.span.get();
        self.facts.borrow_mut().uses.push(HandUse {
            span,
            caller: self.caller(),
            callee,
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
    fn finish_summaries(&self, out: &mut Vec<HandoverFinding>) -> HashMap<DefId, BTreeSet<u32>> {
        let tcx = self.tcx;
        let facts = self.facts.borrow();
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
                out.push(HandoverFinding { span: u.span, msg });
            }
        }
        hands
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
                Ok(())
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
                    HandedTo::Trusted => {}
                    HandedTo::Std if std_impl_for_raw_ptr(tcx, g) => {}
                    // (a std function's result that borrows from a `dyn` value, which code that
                    // Verus does not verify may have made: `downcast_mut::<*mut u8>()` on its
                    // `&mut dyn Any`)
                    HandedTo::Std
                        if arg_tys.iter().any(|t| {
                            t.walk().any(|a| {
                                a.as_type().is_some_and(|t| matches!(t.kind(), TyKind::Dynamic(..)))
                            })
                        }) && self.lends(result_ty, false, &mut HashSet::new()) =>
                    {
                        return err(&format!(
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
                            return err(&format!(
                                "the result of `{name}`, which Verus does not verify: verified code could store a raw pointer where that code may read it later"
                            ));
                        }
                        // The calling function's type parameters in the arguments, in the
                        // callee's bounds (whose methods may hand it values of them), and in a
                        // result that may lend a place
                        let mut tys: Vec<Ty<'tcx>> = arg_tys.to_vec();
                        tys.extend(self.bound_types(g, gargs));
                        if self.lends(result_ty, true, &mut HashSet::new()) {
                            tys.push(result_ty);
                        }
                        self.hand_params(&tys)?;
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
                let at_call = tcx
                    .fn_sig(f)
                    .instantiate(tcx, without_trait_args(tcx, f, args))
                    .skip_norm_wip()
                    .skip_binder();
                if self_is_dyn {
                    let mut tys: Vec<Ty<'tcx>> = at_call.inputs().to_vec();
                    if self.lends(at_call.output(), true, &mut HashSet::new()) {
                        tys.push(at_call.output());
                    }
                    self.hand_params(&tys)?;
                }
                if at_call.inputs().iter().any(|t| self.hands(*t, Unknown::ExceptParams)) {
                    return err(&format!(
                        "handing a raw pointer to `{name}`, whose impl here Verus does not know (it may be one that Verus does not verify)"
                    ));
                }
                if self.lends(at_call.output(), false, &mut HashSet::new()) {
                    return err(&format!(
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
                    if self.holds(self.normalize(t), Unknown::ExceptParams, &mut HashSet::new()) {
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
            if self.assoc_types_hold(tr, Unknown::ExceptParams) {
                out.extend(ps);
            }
        }
        out
    }

    /// `trs`, and the trait references that the bounds of the associated types of their traits
    /// (and supertraits) add (`type Out: Sink`: `<T as Has>::Out: Sink`), transitively. A bound
    /// of an associated type selects an impl that no bound of the callee or the impl names.
    fn with_item_bounds(&self, trs: Vec<TraitRef<'tcx>>) -> Result<Vec<TraitRef<'tcx>>, String> {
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
        let fail = |what: String| -> R {
            err(&format!(
                "this use of `{}` here, which may hand a raw pointer to {what}",
                printed()
            ))
        };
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
                        match self.handed_to(m) {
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
                            HandedTo::Trusted => continue,
                            _ => {}
                        }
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
                        // types that select the impl, it may be a raw pointer)
                        if declared.inputs().iter().any(|t| self.hands(*t, Unknown::ExceptParams)) {
                            return fail(format!(
                                "`{}`, which Verus does not verify",
                                tcx.def_path_str(m)
                            ));
                        }
                        if declared.inputs().iter().any(|t| self.hands(*t, Unknown::Yes)) {
                            self.hands_if_params(inst, || {
                                fail(format!(
                                    "`{}`, which Verus does not verify",
                                    tcx.def_path_str(m)
                                ))
                            })?;
                        }
                        // (its result, with the impl's arguments)
                        let owner_args = if leaf.item.container_id(tcx) == impl_did {
                            data.args
                        } else {
                            trait_ref.args
                        };
                        let own = rustc_middle::ty::GenericArgs::identity_for_item(tcx, m)
                            .iter()
                            .skip(tcx.generics_of(m).parent_count);
                        let margs = tcx.mk_args_from_iter(owner_args.iter().chain(own));
                        let out =
                            tcx.fn_sig(m).instantiate(tcx, margs).skip_norm_wip().skip_binder();
                        let out = self.normalize(out.output());
                        let fail_lends = || {
                            fail(format!(
                                "`{}`, which Verus does not verify and whose result could let verified code store a raw pointer where that code may read it later",
                                tcx.def_path_str(m)
                            ))
                        };
                        if self.lends(out, false, &mut HashSet::new()) {
                            return fail_lends();
                        }
                        if self.lends(out, true, &mut HashSet::new()) {
                            self.hands_if_params(inst, fail_lends)?;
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
                            HandedTo::Trusted => Ok(()),
                            _ => {
                                let sig = tcx
                                    .fn_sig(*d)
                                    .instantiate(tcx, fargs.skip_binder())
                                    .skip_norm_wip()
                                    .skip_binder();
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
                                let out = self.normalize(sig.output());
                                let fail_lends = || {
                                    fail(format!(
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
                    HandedTo::Trusted => continue,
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
        if !self.hands(a, Unknown::Yes) && !self.holds(dyn_ty, Unknown::Yes, &mut HashSet::new()) {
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
            if let Err(msg) = r {
                out.push(HandoverFinding { span: hidden.span, msg });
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

    /// The checks in the MIR `body`
    fn check_body(&self, body: &Body<'tcx>, out: &mut Vec<HandoverFinding>) {
        let tcx = self.tcx;
        self.check_fn_values(body);
        let mut report = |span: Span, r: R| {
            if let Err(msg) = r {
                out.push(HandoverFinding { span, msg });
            }
        };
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
                    let arg_tys: Vec<Ty<'tcx>> =
                        args.iter().map(|a| a.node.ty(body, tcx)).collect();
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
                                Ok(())
                            }
                        }
                    };
                    report(span, r);
                }
                TerminatorKind::TailCall { func, args, .. } => {
                    let arg_tys: Vec<Ty<'tcx>> =
                        args.iter().map(|a| a.node.ty(body, tcx)).collect();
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
                                Ok(())
                            }
                        }
                    };
                    report(span, r);
                }
                TerminatorKind::Drop { place, .. } => {
                    report(span, self.check_drop_glue(place.ty(body, tcx).ty, 0));
                }
                _ => {}
            }
        }
    }
}

/// The hand-over check of the crate's verified bodies: the findings, and the summaries of the
/// crate's functions (by path, for the functions that hand values of some type parameter), to be
/// exported with them (a function without one counts as handing every type parameter)
pub(crate) fn check_handover<'tcx>(
    tcx: TyCtxt<'tcx>,
    krate: &Krate,
    verus_items: &VerusItems,
    def_id_to_vir_path: impl Fn(DefId) -> Path,
) -> (Vec<HandoverFinding>, HashMap<Path, Vec<u32>>) {
    let mut funs = HashMap::new();
    let mut imported_hands = HashMap::new();
    for f in krate.functions.iter() {
        if let Some(ps) = &f.x.attrs.type_params_handed_to_unverified {
            imported_hands.insert(f.x.name.path.clone(), (**ps).clone());
        }
        funs.insert(
            f.x.name.path.clone(),
            FunInfo {
                exec: f.x.mode == Mode::Exec,
                external_body: f.x.attrs.is_external_body,
                proxy: f.x.proxy.is_some(),
                has_body: f.x.body.is_some(),
                claims_no_tracked_writes: f.x.attrs.writes_no_tracked_memory,
            },
        );
    }
    let mut cx = Cx {
        tcx,
        verus_items,
        funs,
        imported_hands,
        path_of: &def_id_to_vir_path,
        body_id: rustc_span::def_id::CRATE_DEF_ID.to_def_id(),
        dyn_method_depth: std::cell::Cell::new(0),
        span: std::cell::Cell::new(rustc_span::DUMMY_SP),
        facts: Default::default(),
        drop_coroutines: std::cell::RefCell::new(HashSet::new()),
    };
    let mut findings = vec![];
    for local in tcx.hir_body_owners() {
        let did: DefId = local.to_def_id();
        match tcx.def_kind(did) {
            DefKind::Fn | DefKind::AssocFn => {
                if !cx.is_verified_fn(did) {
                    continue;
                }
                cx.body_id = did;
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
    let hands = cx.finish_summaries(&mut findings);
    let mut export = HashMap::new();
    for (did, ps) in hands.iter() {
        if did.is_local() && !ps.is_empty() {
            export.insert(def_id_to_vir_path(*did), ps.iter().copied().collect());
        }
    }
    (findings, export)
}

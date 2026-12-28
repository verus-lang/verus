//! Compute when an opaque type implements an auto trait.
//!
//! The walk follows rustc's auto-trait rule through closures, coroutines, opaque types, fields,
//! elements, and explicit impls. The remaining obligations are the requirements.
//!
//! GHOST and EXEC are separate sessions, so requirements use cross-pass definition and type
//! keys. Unsupported or ambiguous cases return `Unknown`.

use rustc_data_structures::fx::{FxIndexMap, FxIndexSet};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, DefPathHash, LocalDefId};
use rustc_hir::{Movability, Mutability, OpaqueTyOrigin};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_infer::traits::{Obligation, ObligationCause};
use rustc_macros::{Decodable, Encodable};
use rustc_middle::traits::EvaluationResult;
use rustc_middle::ty::print::with_forced_trimmed_paths;
use rustc_middle::ty::{self, Ty, TyCtxt, TypeVisitableExt, Upcast};
use rustc_span::{FileName, RelativeBytePos};
use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt;
use rustc_trait_selection::traits::query::normalize::QueryNormalizeExt;
use rustc_trait_selection::traits::{ImplSource, ObligationCtxt, SelectionContext, TraitQueryMode};
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Bounds the obligations visited by one requirement walk and the nodes stored in one key.
/// Exceeding it makes the condition `Unknown`.
const OBLIGATION_BUDGET: usize = 1024;

/// Bounds structural recursion. At this depth the current obligation becomes a requirement.
const MAX_DEPTH: usize = 32;

/// Identifies the same byte position in a source file in both compiler passes.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Encodable, Decodable)]
pub(crate) struct SourcePosition {
    file: FileName,
    pos: RelativeBytePos,
}

/// The definition kinds that can appear in a root key or a requirement key.
/// Unsupported kinds do not receive a key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Encodable, Decodable)]
enum DefinitionKind {
    /// One free-function root
    Function,
    /// One method root
    AssociatedFunction,
    /// One type-alias root, `F` in `type F = impl Fn();`
    TypeAlias,
    Struct,
    Enum,
    Union,
    ForeignType,
    Trait,
    /// `Tr::Assoc`, or one associated-type root, `Out` in `type Out = impl Fn();`
    AssociatedType,
    /// `N` in `dyn Tr<N = 3>`
    AssociatedConst,
}

impl DefinitionKind {
    /// One supported kind, or `None`, e.g. `DefKind::Struct -> DefinitionKind::Struct`
    fn of(def_kind: DefKind) -> Option<DefinitionKind> {
        let kind = match def_kind {
            DefKind::Fn => DefinitionKind::Function,
            DefKind::AssocFn => DefinitionKind::AssociatedFunction,
            DefKind::TyAlias => DefinitionKind::TypeAlias,
            DefKind::Struct => DefinitionKind::Struct,
            DefKind::Enum => DefinitionKind::Enum,
            DefKind::Union => DefinitionKind::Union,
            DefKind::ForeignTy => DefinitionKind::ForeignType,
            DefKind::Trait => DefinitionKind::Trait,
            DefKind::AssocTy => DefinitionKind::AssociatedType,
            DefKind::AssocConst => DefinitionKind::AssociatedConst,
            _ => return None,
        };
        Some(kind)
    }
}

/// Identifies one named definition in the current crate across the two compiler passes.
/// A key can still repeat, e.g. for a struct that one macro declares in two function bodies.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Encodable, Decodable)]
pub(crate) struct LocalDefinitionKey {
    /// `m` for `m::Foo`, `Tr` for `Tr::Assoc`, `Foo<T>` for a method of `impl<T> Foo<T>`, and
    /// `<Foo<T> as Tr>` for a method of `impl<T> Tr for Foo<T>`
    owner: DefinitionOwner,
    /// `(lib.rs, 200)` for `struct Foo<T>` at byte offset 200 of `lib.rs`
    position: SourcePosition,
    /// `DefinitionKind::Struct` for `struct Foo<T>`, `DefinitionKind::AssociatedType` for
    /// `Tr::Assoc`
    kind: DefinitionKind,
    /// `"Foo"` for `struct Foo<T>`, `"Assoc"` for `Tr::Assoc`
    name: String,
}

/// The module, trait, or impl that contains one local definition.
/// A method's own `DefPathHash` can differ between the passes, because a ghost-only `impl`
/// block renumbers the later ones.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Encodable, Decodable)]
enum DefinitionOwner {
    /// The `DefPathHash` of `m` for `m::Foo`, also when `Foo` is declared in a function body
    Module(DefPathHash),
    /// `Tr` for `Tr::Assoc`
    Trait(Box<LocalDefinitionKey>),
    /// The self type `Foo<T>` for a method of `impl<T> Foo<T>`
    InherentImpl(Box<StableTypeKey>),
    /// The trait reference `<Foo<T> as Tr>` for a method of `impl<T> Tr for Foo<T>`
    TraitImpl(Box<StableTypeKey>),
}

/// Identifies one named definition across the two compiler passes.
/// External definitions use their `DefPathHash`, local ones a `LocalDefinitionKey`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Encodable, Decodable)]
enum DefinitionKey {
    /// `core::marker::Send`, keyed by its `DefPathHash`
    External(DefPathHash),
    /// One current-crate definition, such as `Foo<T>`
    Local(LocalDefinitionKey),
}

/// A structural representation of a requirement type that can be compared across passes.
/// Types that cannot be represented safely make the condition `Unknown`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Encodable, Decodable)]
enum StableTypeKey {
    Primitive(String),
    /// One named type or projection with its arguments
    Named(DefinitionKey, Vec<StableTypeKey>),
    Tuple(Vec<StableTypeKey>),
    Array(Box<StableTypeKey>, Box<StableTypeKey>),
    Slice(Box<StableTypeKey>),
    Ref(Box<StableTypeKey>, Box<StableTypeKey>, Mutability),
    RawPtr(Box<StableTypeKey>, Mutability),
    Dynamic(Vec<StableTypeKey>, Box<StableTypeKey>),
    /// `Item = T` in a `dyn` type
    DynProjection(DefinitionKey, Vec<StableTypeKey>, Box<StableTypeKey>),
    TypeParam {
        index: u32,
        name: String,
    },
    RegionParam {
        index: u32,
        name: String,
    },
    ConstParam {
        index: u32,
        name: String,
    },
    Static,
    /// One witness region, numbered by first appearance
    WitnessRegion(usize),
    /// One region bound inside the type, e.g. `'a` in `dyn for<'a> Fn(&'a u8)`
    InnerBound {
        debruijn: u32,
        var: u32,
    },
    Usize(u64),
    /// `3u8` in `Foo<3u8>`, as its type and bits
    Scalar(String, u128),
    /// One erased region under `--no-lifetime`
    ErasedRegion,
}

/// One pair of auto trait requiremnt for a type.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Encodable, Decodable)]
pub(crate) struct AutoTraitRequirement {
    /// `Sync` in `T: Sync`
    auto_trait: DefinitionKey,
    /// `T` in `T: Sync`
    ty: StableTypeKey,
}

/// Records whether the walk reached a requirement at a leaf type or at the depth limit.
/// A difference in only depth-limited requirements is not enough for a definite mismatch.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Encodable, Decodable)]
pub(crate) enum RequirementKind {
    /// The structural rule stops at this type
    Leaf,
    /// The walk stopped at the depth limit
    DepthLimit,
}

/// Describes for which generic instantiations one type implements one auto trait.
#[derive(Clone, Encodable, Decodable)]
pub(crate) enum AutoTraitCondition {
    /// Every instantiation implements it, such as `u64: Send`
    Always,
    /// No instantiation implements it, such as `Rc<u64>: Send`
    Never,
    /// Every requirement must hold, such as `T: Send` for `Tracked<T>: Send`
    Conditional(BTreeMap<AutoTraitRequirement, RequirementKind>),
    /// Verus cannot compute the condition
    Unknown(UnknownReason),
}

/// Explains why Verus could not compute or compare an auto-trait condition.
#[derive(Clone, Encodable, Decodable)]
pub(crate) enum UnknownReason {
    /// An explicit impl has conditions that Verus cannot safely expand
    ExplicitImpl { trait_name: String, ty: String },
    /// A requirement type has no stable representation shared by both passes
    UnsupportedType(String),
    /// The requirement walk, recursion depth, or key exceeded its complexity limit
    TooLarge,
    /// A coroutine witness contains unsupported higher-ranked region assumptions
    WitnessAssumptions,
}

/// The result of checking whether the verified and compiled conditions match.
pub(crate) enum Comparison {
    Safe,
    Unknown(UnknownReason),
    /// The conditions differ; `verified` and `verified_only` select the causes the error names
    Mismatch {
        verified: AutoTraitCondition,
        /// Verified requirements missing from the compiled condition
        verified_only: BTreeSet<AutoTraitRequirement>,
    },
}

/// Identifies whether a diagnostic constituent is an upvar or a saved coroutine value.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ConstituentKind {
    Upvar,
    Witness,
}

/// One closure upvar or saved coroutine value whose condition may explain a mismatch.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Constituent<'tcx> {
    pub(crate) def_id: LocalDefId,
    pub(crate) kind: ConstituentKind,
    pub(crate) index: usize,
    pub(crate) ty: Ty<'tcx>,
}

impl AutoTraitCondition {
    /// Conjoin one more condition, e.g. `Always AND X = X` and `Never AND X = Never`
    fn extend(&mut self, other: AutoTraitCondition) {
        match (&mut *self, other) {
            (AutoTraitCondition::Never, _) => {}
            (_, AutoTraitCondition::Never) => *self = AutoTraitCondition::Never,
            (AutoTraitCondition::Unknown(_), _) => {}
            (_, other @ AutoTraitCondition::Unknown(_)) => *self = other,
            (_, AutoTraitCondition::Always) => {}
            (AutoTraitCondition::Always, other @ AutoTraitCondition::Conditional(_)) => {
                *self = other;
            }
            (
                AutoTraitCondition::Conditional(requirements),
                AutoTraitCondition::Conditional(other),
            ) => {
                for (requirement, kind) in other {
                    let existing = requirements.entry(requirement).or_insert(kind);
                    *existing = (*existing).min(kind);
                }
            }
        }
    }

    /// Whether every instantiation implements the trait, e.g. `u64: Send`
    pub(crate) fn is_always(&self) -> bool {
        matches!(self, AutoTraitCondition::Always)
    }
}

impl UnknownReason {
    /// The note that explains this reason in the cannot-check warning
    pub(crate) fn note(&self) -> String {
        match self {
            UnknownReason::ExplicitImpl { trait_name, ty } => {
                format!("Verus cannot compare the conditions of the `{trait_name}` impl for `{ty}`")
            }
            UnknownReason::UnsupportedType(ty) => {
                format!("Verus cannot match `{ty}` before and after ghost code is erased")
            }
            UnknownReason::TooLarge => {
                "the type is too large for Verus to compare its auto traits".to_string()
            }
            UnknownReason::WitnessAssumptions => {
                "Verus does not support `-Zhigher-ranked-assumptions` in this check".to_string()
            }
        }
    }
}

/// Checks whether the verified and compiled conditions match.
/// For example, verified `{T: Send}` vs compiled `{}` is a mismatch missing `T: Send`.
pub(crate) fn compare(verified: &AutoTraitCondition, compiled: &AutoTraitCondition) -> Comparison {
    match (verified, compiled) {
        (AutoTraitCondition::Unknown(reason), _) | (_, AutoTraitCondition::Unknown(reason)) => {
            return Comparison::Unknown(reason.clone());
        }
        (AutoTraitCondition::Always, AutoTraitCondition::Always)
        | (AutoTraitCondition::Never, AutoTraitCondition::Never) => return Comparison::Safe,
        (AutoTraitCondition::Conditional(verified), AutoTraitCondition::Conditional(compiled))
            if verified.keys().eq(compiled.keys()) =>
        {
            return Comparison::Safe;
        }
        _ => {}
    }
    // `Always` and `Never` have no requirements
    let no_requirements = BTreeMap::new();
    let verified_requirements = match verified {
        AutoTraitCondition::Conditional(requirements) => requirements,
        _ => &no_requirements,
    };
    let compiled_requirements = match compiled {
        AutoTraitCondition::Conditional(requirements) => requirements,
        _ => &no_requirements,
    };
    let verified_only: Vec<_> = verified_requirements
        .iter()
        .filter(|(requirement, _)| !compiled_requirements.contains_key(requirement))
        .collect();
    let compiled_only: Vec<_> = compiled_requirements
        .iter()
        .filter(|(requirement, _)| !verified_requirements.contains_key(requirement))
        .collect();
    let mut differing = verified_only.iter().chain(&compiled_only).peekable();
    // `Always` vs `Never` differs without any differing requirement
    if differing.peek().is_some()
        && differing.all(|(_, kind)| **kind == RequirementKind::DepthLimit)
    {
        return Comparison::Unknown(UnknownReason::TooLarge);
    }
    let verified_only = match compiled {
        // No verified requirement explains a compiled `Never`
        AutoTraitCondition::Never => BTreeSet::new(),
        _ => verified_only.into_iter().map(|(requirement, _)| requirement.clone()).collect(),
    };
    Comparison::Mismatch { verified: verified.clone(), verified_only }
}

/// The item that declares `opaque`, e.g. `f` for the future of `async fn f()` and `F` for
/// `type F = impl Fn();`.
pub(crate) fn opaque_parent(tcx: TyCtxt<'_>, opaque: LocalDefId) -> LocalDefId {
    match tcx.opaque_ty_origin(opaque.to_def_id()) {
        OpaqueTyOrigin::FnReturn { parent, .. }
        | OpaqueTyOrigin::AsyncFn { parent, .. }
        | OpaqueTyOrigin::TyAlias { parent, .. } => parent.expect_local(),
    }
}

/// The file and file-relative start of the span of `def_id`, e.g. `(lib.rs, 200)`.
pub(crate) fn source_position(tcx: TyCtxt<'_>, def_id: LocalDefId) -> SourcePosition {
    let lo = tcx.def_span(def_id).lo();
    let file = tcx.sess.source_map().lookup_source_file(lo);
    SourcePosition { file: file.name.clone(), pos: file.relative_position(lo) }
}

/// Builds a cross-pass key for one named and supported local definition.
/// For example, `struct Foo<T>` at byte 200 of `lib.rs` in module `m` has
/// `(Module(m), (lib.rs, 200), Struct, "Foo")`.
pub(crate) fn local_definition_key(
    tcx: TyCtxt<'_>,
    def_id: LocalDefId,
) -> Option<LocalDefinitionKey> {
    let kind = DefinitionKind::of(tcx.def_kind(def_id))?;
    let name = tcx.opt_item_name(def_id.to_def_id())?.to_string();
    let owner = definition_owner(tcx, def_id)?;
    Some(LocalDefinitionKey { owner, position: source_position(tcx, def_id), kind, name })
}

/// The owner of one local definition.
/// For example, a method of `impl<T> Tr for Foo<T>` has `TraitImpl(<Foo<T> as Tr>)`.
fn definition_owner(tcx: TyCtxt<'_>, def_id: LocalDefId) -> Option<DefinitionOwner> {
    let module = tcx.def_path_hash(tcx.parent_module_from_def_id(def_id).to_def_id());
    let owner = match tcx.assoc_parent(def_id.to_def_id()) {
        None => DefinitionOwner::Module(module),
        Some((trait_def_id, DefKind::Trait)) => {
            let trait_key = local_definition_key(tcx, trait_def_id.expect_local())?;
            DefinitionOwner::Trait(Box::new(trait_key))
        }
        Some((impl_def_id, DefKind::Impl { of_trait: false })) => {
            let self_ty = tcx.type_of(impl_def_id).instantiate_identity().skip_normalization();
            match KeyBuilder::new(tcx, None, false).ty_key(self_ty) {
                Some(key) => DefinitionOwner::InherentImpl(Box::new(key)),
                // A self type without a key, such as `Foo<fn()>`, falls back to the module
                None => DefinitionOwner::Module(module),
            }
        }
        Some((impl_def_id, DefKind::Impl { of_trait: true })) => {
            let trait_ref =
                tcx.impl_trait_ref(impl_def_id).instantiate_identity().skip_normalization();
            let mut builder = KeyBuilder::new(tcx, None, false);
            match (builder.definition_key(trait_ref.def_id), builder.arg_keys(trait_ref.args)) {
                (Some(trait_key), Some(args)) => {
                    DefinitionOwner::TraitImpl(Box::new(StableTypeKey::Named(trait_key, args)))
                }
                // A trait reference without a key, such as `<fn() as Tr>`, uses the module
                _ => DefinitionOwner::Module(module),
            }
        }
        _ => return None,
    };
    Some(owner)
}

/// Renders a type for diagnostics with trimmed paths and erased regions, e.g. `Rc<u64>`.
pub(crate) fn display_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> String {
    with_forced_trimmed_paths!(tcx.erase_and_anonymize_regions(ty).to_string())
}

/// Gives definitions their `DefinitionKey`; a local key must be unique in the current pass.
pub(crate) struct LocalDefinitions<'tcx> {
    tcx: TyCtxt<'tcx>,
    counts: OnceCell<HashMap<LocalDefinitionKey, usize>>,
}

impl<'tcx> LocalDefinitions<'tcx> {
    /// Defers counting the local keys until the first `key` lookup
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        LocalDefinitions { tcx, counts: OnceCell::new() }
    }

    /// One unique definition key, or `None`, e.g. `External(..)` for `Send`
    /// A local key shared by two macro-generated items gives `None`
    fn key(&self, def_id: DefId) -> Option<DefinitionKey> {
        let tcx = self.tcx;
        let Some(def_id) = def_id.as_local() else {
            return Some(DefinitionKey::External(tcx.def_path_hash(def_id)));
        };
        let counts = self.counts.get_or_init(|| {
            let mut counts = HashMap::new();
            for def_id in tcx.hir_crate_items(()).definitions() {
                if let Some(key) = local_definition_key(tcx, def_id) {
                    *counts.entry(key).or_insert(0) += 1;
                }
            }
            counts
        });
        let key = local_definition_key(tcx, def_id)?;
        (counts.get(&key) == Some(&1)).then_some(DefinitionKey::Local(key))
    }
}

/// Computes the auto-trait condition of one opaque type by following rustc's structural rule.
struct RequirementCollector<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    parent: LocalDefId,
    local_definitions: &'a LocalDefinitions<'tcx>,
    erase_regions: bool,
    depth_limit: usize,
    /// The witness regions entered so far
    bound_vars: Vec<ty::BoundVariableKind<'tcx>>,
    /// `None` while this obligation is being expanded
    visited: HashMap<(Ty<'tcx>, DefId), Option<AutoTraitCondition>>,
    /// Optional diagnostic output from the verified pass.
    /// Maps each captured or saved value to the condition it contributes, so errors can name it.
    diagnostic_conditions: Option<&'a mut FxIndexMap<Constituent<'tcx>, AutoTraitCondition>>,
}

impl<'a, 'tcx> RequirementCollector<'a, 'tcx> {
    /// Wrap `value` in a binder over the witness regions entered so far
    fn bind<T: ty::TypeVisitable<TyCtxt<'tcx>>>(&self, value: T) -> ty::Binder<'tcx, T> {
        ty::Binder::bind_with_vars(value, self.tcx.mk_bound_variable_kinds(&self.bound_vars))
    }

    /// Compute one `ty: trait_def_id` condition, cached in `visited`
    /// For `struct Node<T>(T, Option<Box<Node<T>>>)`, `Node<T>: Send` is `T: Send`
    fn requirements(
        &mut self,
        ty: Ty<'tcx>,
        trait_def_id: DefId,
        depth: usize,
    ) -> AutoTraitCondition {
        // No entry: unseen; `None`: being computed; `Some(condition)`: complete
        match self.visited.get(&(ty, trait_def_id)) {
            Some(Some(condition)) => return condition.clone(),
            // Auto traits are coinductive, so a repeated obligation holds if the others do,
            // e.g. `(Node<T>, Send)` reached again while computing `(Node<T>, Send)`
            Some(None) => return AutoTraitCondition::Always,
            None => {}
        }
        if self.visited.len() >= OBLIGATION_BUDGET {
            return AutoTraitCondition::Unknown(UnknownReason::TooLarge);
        }
        self.visited.insert((ty, trait_def_id), None);
        let condition = self.requirements_uncached(ty, trait_def_id, depth);
        self.visited.insert((ty, trait_def_id), Some(condition.clone()));
        condition
    }

    /// Expand one obligation by rustc's auto-trait rule, e.g. `Tracked<T>: Send` to `T: Send`
    fn requirements_uncached(
        &mut self,
        ty: Ty<'tcx>,
        trait_def_id: DefId,
        depth: usize,
    ) -> AutoTraitCondition {
        let tcx = self.tcx;
        if matches!(ty.kind(), ty::Infer(_) | ty::Error(_) | ty::UnsafeBinder(_)) {
            let name = display_ty(tcx, ty);
            return AutoTraitCondition::Unknown(UnknownReason::UnsupportedType(name));
        }
        if self.holds_unconditionally(ty, trait_def_id) {
            return AutoTraitCondition::Always;
        }
        if depth >= self.depth_limit {
            return self.leaf(ty, trait_def_id, RequirementKind::DepthLimit);
        }
        let depth = depth + 1;
        // rustc does not look for explicit impls for these types
        match *ty.kind() {
            ty::Coroutine(def_id, args) => {
                if tcx.lang_items().unpin_trait() == Some(trait_def_id) {
                    return match tcx.coroutine_movability(def_id) {
                        Movability::Static => AutoTraitCondition::Never,
                        Movability::Movable => AutoTraitCondition::Always,
                    };
                }
                let upvar_tys = args.as_coroutine().upvar_tys();
                let mut condition = self.condition_from_constituents(
                    def_id,
                    ConstituentKind::Upvar,
                    upvar_tys,
                    trait_def_id,
                    depth,
                );
                let witness = Ty::new_coroutine_witness_for_coroutine(tcx, def_id, args);
                condition.extend(self.requirements(witness, trait_def_id, depth));
                return condition;
            }
            ty::CoroutineWitness(def_id, args) => {
                let witness = tcx.coroutine_hidden_types(def_id);
                // Only `-Zhigher-ranked-assumptions` computes these, and ignoring them could
                // reject a future that holds
                if !witness.skip_binder().skip_binder().assumptions.is_empty() {
                    return AutoTraitCondition::Unknown(UnknownReason::WitnessAssumptions);
                }
                // The witness regions join the walk's binder before `args` is instantiated,
                // because `args` can contain regions of that binder
                let offset = self.bound_vars.len() as u32;
                self.bound_vars.extend(witness.skip_binder().bound_vars());
                let witness = witness.map_bound(|witness| {
                    tcx.instantiate_bound_regions_uncached(witness, |region| {
                        let var = ty::BoundVar::from_u32(region.var.as_u32() + offset);
                        let region = ty::BoundRegion { var, kind: region.kind };
                        ty::Region::new_bound(tcx, ty::INNERMOST, region)
                    })
                });
                let witness = witness.instantiate(tcx, args).skip_norm_wip();
                return self.condition_from_constituents(
                    def_id,
                    ConstituentKind::Witness,
                    witness.types,
                    trait_def_id,
                    depth,
                );
            }
            ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id }, args, .. }) => {
                let hidden_ty = tcx.type_of(def_id).instantiate(tcx, args).skip_normalization();
                return self.requirements(self.normalize(hidden_ty), trait_def_id, depth);
            }
            _ => {}
        }
        let mut has_impl = false;
        tcx.for_each_relevant_impl(trait_def_id, ty, |_| has_impl = true);
        if has_impl {
            return self.explicit_impl_requirements(ty, trait_def_id, depth);
        }
        let constituents: Vec<Ty<'tcx>> = match *ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::Str
            | ty::Never
            | ty::FnDef(..)
            | ty::FnPtr(..) => vec![],
            ty::Closure(def_id, args) => {
                let upvar_tys = args.as_closure().upvar_tys();
                return self.condition_from_constituents(
                    def_id,
                    ConstituentKind::Upvar,
                    upvar_tys,
                    trait_def_id,
                    depth,
                );
            }
            ty::CoroutineClosure(def_id, args) => {
                let upvar_tys = args.as_coroutine_closure().upvar_tys();
                return self.condition_from_constituents(
                    def_id,
                    ConstituentKind::Upvar,
                    upvar_tys,
                    trait_def_id,
                    depth,
                );
            }
            ty::Adt(..)
                if tcx.trait_def(trait_def_id).safety.is_unsafe() && ty.has_unsafe_fields() =>
            {
                return AutoTraitCondition::Never;
            }
            ty::Adt(def, args) if def.is_phantom_data() => args.types().collect(),
            ty::Adt(def, args) => {
                def.all_fields().map(|field| field.ty(tcx, args).skip_norm_wip()).collect()
            }
            ty::Tuple(tys) => tys.to_vec(),
            ty::Array(ty, _)
            | ty::Slice(ty)
            | ty::Pat(ty, _)
            | ty::Ref(_, ty, _)
            | ty::RawPtr(ty, _) => vec![ty],
            _ => return self.leaf(ty, trait_def_id, RequirementKind::Leaf),
        };
        let mut condition = AutoTraitCondition::Always;
        for ty in constituents {
            condition.extend(self.requirements(self.normalize(ty), trait_def_id, depth));
        }
        condition
    }

    /// Reduce each upvar or saved value to a condition, then combine the results.
    /// For `Send`, `[T, u64]` reduces to `T: Send`.
    fn condition_from_constituents(
        &mut self,
        def_id: DefId,
        kind: ConstituentKind,
        tys: impl IntoIterator<Item = Ty<'tcx>>,
        trait_def_id: DefId,
        depth: usize,
    ) -> AutoTraitCondition {
        let mut combined_condition = AutoTraitCondition::Always;
        for (index, ty) in tys.into_iter().enumerate() {
            let ty = self.normalize(ty);
            let constituent_condition = self.requirements(ty, trait_def_id, depth);
            self.record_diagnostic_condition(def_id, kind, index, ty, &constituent_condition);
            combined_condition.extend(constituent_condition);
        }
        combined_condition
    }

    /// Record the condition of one local captured or saved value for diagnostics.
    fn record_diagnostic_condition(
        &mut self,
        def_id: DefId,
        kind: ConstituentKind,
        index: usize,
        ty: Ty<'tcx>,
        condition: &AutoTraitCondition,
    ) {
        let tcx = self.tcx;
        let Some(diagnostic_conditions) = &mut self.diagnostic_conditions else {
            return;
        };
        let Some(def_id) = def_id.as_local() else {
            return;
        };
        // Erase regions so that the same value merges across the checked traits
        let ty = ty::fold_regions(tcx, ty, |_, _| tcx.lifetimes.re_erased);
        let constituent = Constituent { def_id, kind, index, ty };
        let recorded_condition =
            diagnostic_conditions.entry(constituent).or_insert(AutoTraitCondition::Always);
        recorded_condition.extend(condition.clone());
    }

    /// Compute one condition from an explicit impl
    /// For `unsafe impl<T: Sync> Send for Foo<T>`, `Foo<T>: Send` requires `T: Sync`
    fn explicit_impl_requirements(
        &mut self,
        ty: Ty<'tcx>,
        trait_def_id: DefId,
        depth: usize,
    ) -> AutoTraitCondition {
        if self.never_holds(ty, trait_def_id) {
            return AutoTraitCondition::Never;
        }
        // An impl can differ between the passes (for example, through `cfg`), so an impl that
        // cannot be expanded gives `Unknown` rather than a requirement on `ty`
        let Some(where_clauses) = self.explicit_impl_auto_trait_clauses(ty, trait_def_id) else {
            return AutoTraitCondition::Unknown(UnknownReason::ExplicitImpl {
                trait_name: self.tcx.item_name(trait_def_id).to_string(),
                ty: display_ty(self.tcx, ty),
            });
        };
        let mut condition = AutoTraitCondition::Always;
        for (ty, trait_def_id) in where_clauses {
            condition.extend(self.requirements(self.normalize(ty), trait_def_id, depth));
        }
        condition
    }

    /// The usable auto-trait clauses of one selected positive impl
    /// `[(T, Sync)]` for `unsafe impl<T: Sync> Send for Foo<T>`; `None` if it cannot be expanded
    fn explicit_impl_auto_trait_clauses(
        &self,
        ty: Ty<'tcx>,
        trait_def_id: DefId,
    ) -> Option<Vec<(Ty<'tcx>, DefId)>> {
        let tcx = self.tcx;
        let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(self.typing_env);
        let trait_ref = ty::TraitRef::new(tcx, trait_def_id, [ty]);
        let clause = ty::TraitClause { trait_ref, polarity: ty::ClausePolarity::Positive };
        let obligation =
            Obligation::new(tcx, ObligationCause::dummy(), param_env, self.bind(clause));
        // Canonical mode reports overflow as an error instead of aborting compilation
        let mut selcx = SelectionContext::with_query_mode(&infcx, TraitQueryMode::Canonical);
        let Ok(Some(ImplSource::UserDefined(data))) = selcx.poly_select(&obligation) else {
            return None;
        };
        if tcx.impl_polarity(data.impl_def_id) != ty::ImplPolarity::Positive {
            return None;
        }
        let ocx = ObligationCtxt::new(&infcx);
        let mut auto_trait_clauses = Vec::new();
        for obligation in data.nested {
            let predicate = infcx.deeply_resolve_ignoring_regions(obligation.predicate);
            match predicate.as_trait_clause() {
                Some(clause)
                    if tcx.trait_is_auto(clause.def_id())
                        && clause.polarity() == ty::ClausePolarity::Positive =>
                {
                    // `poly_select` instantiates the witness regions with placeholders
                    let self_ty = clause.no_bound_vars()?.self_ty();
                    let self_ty =
                        ty::fold_regions(tcx, self_ty, |region, debruijn| match region.kind() {
                            ty::RePlaceholder(placeholder) => {
                                ty::Region::new_bound(tcx, debruijn, placeholder.bound)
                            }
                            _ => region,
                        });
                    if self_ty.has_infer() {
                        return None;
                    }
                    auto_trait_clauses.push((self_ty, clause.def_id()));
                }
                _ => {
                    let evaluation = infcx.evaluate_obligation(&obligation);
                    if !evaluation.is_ok_and(|evaluation| evaluation.must_apply_modulo_regions()) {
                        return None;
                    }
                    ocx.register_obligation(obligation);
                }
            }
        }
        if !ocx.evaluate_obligations_error_on_ambiguity().no_errors() {
            return None;
        }
        let assumed_wf_tys = (!ty.has_escaping_bound_vars()).then_some(ty);
        if !ocx.resolve_regions(self.parent, param_env, assumed_wf_tys).is_empty() {
            return None;
        }
        Some(auto_trait_clauses)
    }

    /// Whether every instantiation implements the trait, e.g. `u64: Send`
    fn holds_unconditionally(&self, ty: Ty<'tcx>, trait_def_id: DefId) -> bool {
        let tcx = self.tcx;
        let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(self.typing_env);
        let predicate: ty::Predicate<'tcx> =
            self.bind(ty::TraitRef::new(tcx, trait_def_id, [ty])).upcast(tcx);
        let obligation = Obligation::new(tcx, ObligationCause::dummy(), param_env, predicate);
        match infcx.evaluate_obligation(&obligation) {
            Ok(EvaluationResult::EvaluatedToOk) => true,
            Ok(evaluation) if evaluation.must_apply_modulo_regions() => {
                let ocx = ObligationCtxt::new(&infcx);
                ocx.register_obligation(obligation);
                let assumed_wf_tys = (!ty.has_escaping_bound_vars()).then_some(ty);
                ocx.evaluate_obligations_error_on_ambiguity().no_errors()
                    && ocx.resolve_regions(self.parent, param_env, assumed_wf_tys).is_empty()
            }
            _ => false,
        }
    }

    /// Whether no instantiation implements the trait, e.g. `Rc<u64>: Send`
    fn never_holds(&self, ty: Ty<'tcx>, trait_def_id: DefId) -> bool {
        let tcx = self.tcx;
        let trait_ref = ty::TraitRef::new(tcx, trait_def_id, [ty]);
        let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(self.typing_env);
        let clause = ty::TraitClause { trait_ref, polarity: ty::ClausePolarity::Negative };
        let negative = Obligation::new(tcx, ObligationCause::dummy(), param_env, self.bind(clause));
        let mut selcx = SelectionContext::with_query_mode(&infcx, TraitQueryMode::Canonical);
        // rustc requires a negative auto-trait impl to cover every instance of its type
        if let Ok(Some(ImplSource::UserDefined(data))) = selcx.poly_select(&negative)
            && tcx.impl_polarity(data.impl_def_id) == ty::ImplPolarity::Negative
        {
            return true;
        }
        // Witness regions are bound: with `unsafe impl Send for Foo<'static>`, a `Foo` held
        // across an `.await` is never `Send`. Under `--no-lifetime`, the verified types have
        // `'static` for every region.
        let closed_region = |region: ty::Region<'tcx>| {
            matches!(region.kind(), ty::ReStatic | ty::ReBound(..)) && !self.erase_regions
        };
        let closed = !ty.has_param()
            && !ty.has_infer()
            && !ty.has_placeholders()
            && ty.walk().all(|arg| arg.as_region().is_none_or(closed_region));
        if !closed {
            return false;
        }
        // Overflow is an `Err`, not `EvaluatedToErr`: a crate with a higher recursion limit can
        // prove the trait
        let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(self.typing_env);
        let predicate: ty::Predicate<'tcx> = self.bind(trait_ref).upcast(tcx);
        let positive = Obligation::new(tcx, ObligationCause::dummy(), param_env, predicate);
        infcx.evaluate_obligation(&positive) == Ok(EvaluationResult::EvaluatedToErr)
    }

    /// Keep one leaf requirement or return `Never`/`Unknown`, e.g. `T: Send` becomes `{T: Send}`
    fn leaf(&self, ty: Ty<'tcx>, trait_def_id: DefId, kind: RequirementKind) -> AutoTraitCondition {
        if self.never_holds(ty, trait_def_id) {
            return AutoTraitCondition::Never;
        }
        let mut builder =
            KeyBuilder::new(self.tcx, Some(self.local_definitions), self.erase_regions);
        let auto_trait = self.local_definitions.key(trait_def_id);
        match (auto_trait, builder.ty_key(ty)) {
            (Some(auto_trait), Some(ty)) => {
                let requirement = AutoTraitRequirement { auto_trait, ty };
                AutoTraitCondition::Conditional(BTreeMap::from([(requirement, kind)]))
            }
            // A type at the depth limit can be large, or contain closures and futures
            _ if kind == RequirementKind::DepthLimit || builder.size > OBLIGATION_BUDGET => {
                AutoTraitCondition::Unknown(UnknownReason::TooLarge)
            }
            _ => {
                let name = display_ty(self.tcx, ty);
                AutoTraitCondition::Unknown(UnknownReason::UnsupportedType(name))
            }
        }
    }

    /// Normalize aliases, e.g. `<Vec<u8> as IntoIterator>::Item` to `u8`, or keep `ty` on failure
    fn normalize(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        if !ty.has_aliases() {
            return ty;
        }
        let (infcx, param_env) = self.tcx.infer_ctxt().build_with_typing_env(self.typing_env);
        match infcx.at(&ObligationCause::dummy(), param_env).query_normalize(self.bind(ty)) {
            Ok(normalized) if !normalized.value.has_infer() => normalized.value.skip_binder(),
            _ => ty,
        }
    }
}

/// Converts one requirement type, impl self type, or impl trait reference into its cross-pass
/// structural key.
struct KeyBuilder<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    /// `None` for an impl self type or trait reference, which is part of the keys that
    /// `LocalDefinitions` counts
    local_definitions: Option<&'a LocalDefinitions<'tcx>>,
    erase_regions: bool,
    witness_regions: FxIndexSet<ty::BoundVar>,
    binder_depth: u32,
    size: usize,
}

impl<'a, 'tcx> KeyBuilder<'a, 'tcx> {
    /// Starts a key with no witness regions and no size used
    fn new(
        tcx: TyCtxt<'tcx>,
        local_definitions: Option<&'a LocalDefinitions<'tcx>>,
        erase_regions: bool,
    ) -> Self {
        KeyBuilder {
            tcx,
            local_definitions,
            erase_regions,
            witness_regions: FxIndexSet::default(),
            binder_depth: 0,
            size: 0,
        }
    }

    /// The key of one definition, e.g. `External(..)` for `Send`
    fn definition_key(&self, def_id: DefId) -> Option<DefinitionKey> {
        if let Some(local_definitions) = self.local_definitions {
            return local_definitions.key(def_id);
        }
        match def_id.as_local() {
            Some(def_id) => Some(DefinitionKey::Local(local_definition_key(self.tcx, def_id)?)),
            None => Some(DefinitionKey::External(self.tcx.def_path_hash(def_id))),
        }
    }

    /// The key of one type, or `None` if it is unsupported or too large
    /// For example, `Foo<T>` is `Named(Local(Foo), [TypeParam { name: "T", .. }])`
    fn ty_key(&mut self, ty: Ty<'tcx>) -> Option<StableTypeKey> {
        self.size += 1;
        if self.size > OBLIGATION_BUDGET {
            return None;
        }
        let key = match *ty.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => {
                StableTypeKey::Primitive(ty.to_string())
            }
            ty::Adt(def, args) => {
                StableTypeKey::Named(self.definition_key(def.did())?, self.arg_keys(args)?)
            }
            ty::Foreign(def_id) => StableTypeKey::Named(self.definition_key(def_id)?, vec![]),
            ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) => {
                StableTypeKey::Named(self.definition_key(def_id)?, self.arg_keys(args)?)
            }
            ty::Tuple(tys) => {
                StableTypeKey::Tuple(tys.iter().map(|ty| self.ty_key(ty)).collect::<Option<_>>()?)
            }
            ty::Array(ty, len) => {
                StableTypeKey::Array(Box::new(self.ty_key(ty)?), Box::new(self.const_key(len)?))
            }
            ty::Slice(ty) => StableTypeKey::Slice(Box::new(self.ty_key(ty)?)),
            ty::Ref(region, ty, mutability) => StableTypeKey::Ref(
                Box::new(self.region_key(region)?),
                Box::new(self.ty_key(ty)?),
                mutability,
            ),
            ty::RawPtr(ty, mutability) => {
                StableTypeKey::RawPtr(Box::new(self.ty_key(ty)?), mutability)
            }
            ty::Dynamic(predicates, region) => {
                let mut keys = Vec::new();
                self.binder_depth += 1;
                for predicate in predicates.iter() {
                    keys.push(self.existential_predicate_key(predicate.skip_binder())?);
                }
                self.binder_depth -= 1;
                StableTypeKey::Dynamic(keys, Box::new(self.region_key(region)?))
            }
            ty::Param(param) => {
                StableTypeKey::TypeParam { index: param.index, name: param.name.to_string() }
            }
            _ => return None,
        };
        Some(key)
    }

    /// The key of one `dyn` predicate, e.g. `Item = T` in `dyn Iterator<Item = T> + Send`
    fn existential_predicate_key(
        &mut self,
        predicate: ty::ExistentialPredicate<'tcx>,
    ) -> Option<StableTypeKey> {
        let key = match predicate {
            ty::ExistentialPredicate::Trait(trait_ref) => StableTypeKey::Named(
                self.definition_key(trait_ref.def_id)?,
                self.arg_keys(trait_ref.args)?,
            ),
            ty::ExistentialPredicate::Projection(projection) => {
                let term = match projection.term.kind() {
                    ty::TermKind::Ty(ty) => self.ty_key(ty)?,
                    ty::TermKind::Const(constant) => self.const_key(constant)?,
                };
                StableTypeKey::DynProjection(
                    self.definition_key(projection.def_id)?,
                    self.arg_keys(projection.args)?,
                    Box::new(term),
                )
            }
            ty::ExistentialPredicate::AutoTrait(def_id) => {
                StableTypeKey::Named(self.definition_key(def_id)?, vec![])
            }
        };
        Some(key)
    }

    /// The keys of generic arguments in order, e.g. `'a`, `T`, `N` for `Foo<'a, T, N>`
    fn arg_keys(&mut self, args: ty::GenericArgsRef<'tcx>) -> Option<Vec<StableTypeKey>> {
        args.iter()
            .map(|arg| match arg.kind() {
                ty::GenericArgKind::Type(ty) => self.ty_key(ty),
                ty::GenericArgKind::Lifetime(region) => self.region_key(region),
                ty::GenericArgKind::Const(constant) => self.const_key(constant),
            })
            .collect()
    }

    /// The key of one region, e.g. `RegionParam { name: "'a", .. }` for `'a`, or `None`
    fn region_key(&mut self, region: ty::Region<'tcx>) -> Option<StableTypeKey> {
        if self.erase_regions {
            return Some(StableTypeKey::ErasedRegion);
        }
        let key = match region.kind() {
            ty::ReStatic => StableTypeKey::Static,
            ty::ReEarlyParam(param) => {
                StableTypeKey::RegionParam { index: param.index, name: param.name.to_string() }
            }
            ty::ReBound(ty::BoundVarIndexKind::Bound(debruijn), bound)
                if debruijn.as_u32() < self.binder_depth =>
            {
                StableTypeKey::InnerBound { debruijn: debruijn.as_u32(), var: bound.var.as_u32() }
            }
            ty::ReBound(ty::BoundVarIndexKind::Bound(debruijn), bound)
                if debruijn.as_u32() == self.binder_depth =>
            {
                let (index, _) = self.witness_regions.insert_full(bound.var);
                StableTypeKey::WitnessRegion(index)
            }
            _ => return None,
        };
        Some(key)
    }

    /// The key of one const, e.g. `ConstParam { name: "N", .. }` for `N`, `Usize(3)` for `3usize`,
    /// and `Scalar("u8", 3)` for `3u8`
    fn const_key(&mut self, constant: ty::Const<'tcx>) -> Option<StableTypeKey> {
        match constant.kind() {
            ty::ConstKind::Param(param) => {
                Some(StableTypeKey::ConstParam { index: param.index, name: param.name.to_string() })
            }
            ty::ConstKind::Value(value) if value.ty.is_usize() => {
                value.try_to_target_usize(self.tcx).map(StableTypeKey::Usize)
            }
            ty::ConstKind::Value(value)
                if matches!(value.ty.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_)) =>
            {
                let bits = value.try_to_leaf()?.to_bits_unchecked();
                Some(StableTypeKey::Scalar(value.ty.to_string(), bits))
            }
            _ => None,
        }
    }
}

/// Computes the condition for one `opaque: Trait` obligation and optional constituent details.
/// For example, `Send` of the future of `async fn f<T>(x: T)` is `{T: Send}`.
pub(crate) fn auto_trait_condition<'tcx>(
    tcx: TyCtxt<'tcx>,
    opaque: LocalDefId,
    trait_def_id: DefId,
    local_definitions: &LocalDefinitions<'tcx>,
    erase_regions: bool,
    // Optional diagnostic output from the verified pass.
    // Maps each captured or saved value to the condition it contributes, so errors can name it.
    diagnostic_conditions: Option<&mut FxIndexMap<Constituent<'tcx>, AutoTraitCondition>>,
) -> AutoTraitCondition {
    let args = ty::GenericArgs::identity_for_item(tcx, opaque);
    let root = Ty::new_opaque(tcx, ty::IsRigid::No, opaque.to_def_id(), args);
    let mut collector = RequirementCollector {
        tcx,
        typing_env: ty::TypingEnv::non_body_analysis(tcx, opaque),
        parent: opaque_parent(tcx, opaque),
        local_definitions,
        erase_regions,
        depth_limit: tcx.recursion_limit().0.min(MAX_DEPTH),
        bound_vars: Vec::new(),
        visited: HashMap::new(),
        diagnostic_conditions,
    };
    collector.requirements(root, trait_def_id, 0)
}

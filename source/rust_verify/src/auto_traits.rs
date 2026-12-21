//! Check that erasing ghost code does not change the auto traits of opaque return types.
//!
//! The checked roots are the opaque return types of functions that other crates can reach,
//! including trait methods with a body, such as the future of `pub async fn f` or of
//! `async fn h` in `impl Tr for S`. The opaque types of all type aliases and associated types,
//! such as `impl Fn()` in `type F = impl Fn();`, are roots too, even private ones, because other
//! crates can still reach them, e.g. through a public struct with a private field of type `F`.
//! Both passes reduce each auto trait of a root to a condition.
//! The verified and compiled conditions must match. A definite mismatch is an error; an unknown
//! comparison is a warning.
//!
//! `collect` runs in the verification process and `check` usually in the subprocess of the
//! erased compilation (driver.rs), which reads the encoded GHOST records from its stdin. Missing
//! or malformed records stop that subprocess with an error.
//!
//! Futures under `--no-lifetime` are not checked. A ghost-only difference in a private alias is an
//! error even if no other crate can reach the alias; deciding that would need a walk over every
//! reachable interface. Some values that only spec code uses still count: a closure captures
//! values used in `let ghost` or in a `Ghost(..)` argument, and a future holds values that spec
//! code reads after an `.await`.

use crate::auto_trait_requirements::{
    AutoTraitCondition, Comparison, Constituent, ConstituentKind, LocalDefinitionKey,
    LocalDefinitions, SourcePosition, auto_trait_condition, compare, display_ty,
    local_definition_key, opaque_parent, source_position,
};
use crate::external::CrateItems;
use rustc_data_structures::fx::{FxIndexMap, FxIndexSet};
use rustc_errors::ErrorGuaranteed;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{OpaqueTyOrigin, RpitContext};
use rustc_macros::{Decodable, Encodable};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_serialize::opaque::mem_encoder::MemEncoder;
use rustc_serialize::opaque::{MAGIC_END_BYTES, MemDecoder};
use rustc_serialize::{Decodable, Encodable};
use rustc_span::{Span, sym};
use std::collections::{HashMap, HashSet};
use std::sync::RwLock;
use vir::ast::Mode;
use vir::messages::AstId;

/// One standard auto trait that this checker compares for each root opaque type.
#[derive(Clone, Copy)]
enum CheckedAutoTrait {
    Send,
    Sync,
    Unpin,
    UnwindSafe,
    RefUnwindSafe,
}

impl CheckedAutoTrait {
    const ALL: [CheckedAutoTrait; 5] = [
        CheckedAutoTrait::Send,
        CheckedAutoTrait::Sync,
        CheckedAutoTrait::Unpin,
        CheckedAutoTrait::UnwindSafe,
        CheckedAutoTrait::RefUnwindSafe,
    ];

    /// The trait name used in diagnostics.
    fn name(self) -> &'static str {
        match self {
            CheckedAutoTrait::Send => "Send",
            CheckedAutoTrait::Sync => "Sync",
            CheckedAutoTrait::Unpin => "Unpin",
            CheckedAutoTrait::UnwindSafe => "UnwindSafe",
            CheckedAutoTrait::RefUnwindSafe => "RefUnwindSafe",
        }
    }

    /// The trait definition, or `None` if this crate cannot see it.
    fn def_id(self, tcx: TyCtxt<'_>) -> Option<DefId> {
        match self {
            CheckedAutoTrait::Send => tcx.get_diagnostic_item(sym::Send),
            CheckedAutoTrait::Sync => tcx.lang_items().sync_trait(),
            CheckedAutoTrait::Unpin => tcx.lang_items().unpin_trait(),
            CheckedAutoTrait::UnwindSafe => tcx.get_diagnostic_item(sym::unwind_safe_trait),
            CheckedAutoTrait::RefUnwindSafe => tcx.get_diagnostic_item(sym::ref_unwind_safe_trait),
        }
    }
}

/// Stores one condition per checked auto trait, or `None` if the trait was not checked.
#[derive(Default, Encodable, Decodable)]
struct AutoTraitConditions {
    send: Option<AutoTraitCondition>,
    sync: Option<AutoTraitCondition>,
    unpin: Option<AutoTraitCondition>,
    unwind_safe: Option<AutoTraitCondition>,
    ref_unwind_safe: Option<AutoTraitCondition>,
}

impl AutoTraitConditions {
    /// The field for one checked trait, e.g. `self.send` for `Send`, or `None` if unchecked
    fn get(&self, checked: CheckedAutoTrait) -> Option<&AutoTraitCondition> {
        match checked {
            CheckedAutoTrait::Send => self.send.as_ref(),
            CheckedAutoTrait::Sync => self.sync.as_ref(),
            CheckedAutoTrait::Unpin => self.unpin.as_ref(),
            CheckedAutoTrait::UnwindSafe => self.unwind_safe.as_ref(),
            CheckedAutoTrait::RefUnwindSafe => self.ref_unwind_safe.as_ref(),
        }
    }

    /// Sets the field for one checked trait, e.g. `self.send` for `Send`
    fn insert(&mut self, checked: CheckedAutoTrait, condition: AutoTraitCondition) {
        let slot = match checked {
            CheckedAutoTrait::Send => &mut self.send,
            CheckedAutoTrait::Sync => &mut self.sync,
            CheckedAutoTrait::Unpin => &mut self.unpin,
            CheckedAutoTrait::UnwindSafe => &mut self.unwind_safe,
            CheckedAutoTrait::RefUnwindSafe => &mut self.ref_unwind_safe,
        };
        *slot = Some(condition);
    }
}

/// Stores the conditions, note, and help of one value that may explain a mismatch.
#[derive(Encodable, Decodable)]
struct MismatchCause {
    conditions: AutoTraitConditions,
    note: String,
    help: Option<String>,
}

/// Stores the verified auto-trait conditions and diagnostic causes for one root opaque type.
#[derive(Encodable, Decodable)]
enum GhostRecord {
    Checked {
        conditions: Box<AutoTraitConditions>,
        causes: Vec<MismatchCause>,
    },
    /// `--no-lifetime` builds no GHOST MIR, so a future has no witness
    NoLifetime,
}

/// Stores all verified root records and whether GHOST lifetime checking was available.
#[derive(Encodable, Decodable)]
struct GhostRecords {
    lifetime_checked: bool,
    roots: HashMap<(LocalDefinitionKey, SourcePosition), GhostRecord>,
}

/// Carries verified records from the GHOST pass to the EXEC pass of one `driver::run`.
/// An EXEC subprocess gets them from `decode_ghost_records`.
static GHOST_RECORDS: RwLock<Option<GhostRecords>> = RwLock::new(None);

/// Drops the GHOST records after the EXEC pass, so a later `driver::run` cannot read them.
pub(crate) fn clear() {
    *GHOST_RECORDS.write().unwrap() = None;
}

/// Encodes the GHOST records for the EXEC subprocess, ending with rustc's end marker.
/// The records are `None` if the GHOST pass stopped before `collect`.
pub(crate) fn encode_ghost_records() -> Vec<u8> {
    let mut encoder = MemEncoder::new();
    GHOST_RECORDS.read().unwrap().encode(&mut encoder);
    let mut data = encoder.finish();
    data.extend_from_slice(MAGIC_END_BYTES);
    data
}

/// Installs the GHOST records that `encode_ghost_records` produced in the verification process.
/// Empty, truncated, or extended `data` is an error, so `check` cannot skip the comparison.
pub(crate) fn decode_ghost_records(data: &[u8]) -> Result<(), ()> {
    // `MemDecoder` panics on malformed data
    let decoded = std::panic::catch_unwind(|| {
        let mut decoder = MemDecoder::new(data, 0).ok()?;
        let records = Option::<GhostRecords>::decode(&mut decoder);
        if decoder.remaining() == 0 { Some(records) } else { None }
    });
    let Ok(Some(records)) = decoded else {
        return Err(());
    };
    *GHOST_RECORDS.write().unwrap() = records;
    Ok(())
}

/// Builds the key that matches one root opaque type across the two passes.
/// For example, the future of `pub async fn f` has the key of `f` and the future's position.
fn root_key(tcx: TyCtxt<'_>, opaque: LocalDefId) -> (LocalDefinitionKey, SourcePosition) {
    let parent = opaque_parent(tcx, opaque);
    let Some(key) = local_definition_key(tcx, parent) else {
        panic!("internal error: auto_traits root {parent:?} has no definition key");
    };
    (key, source_position(tcx, opaque))
}

/// Finds opaque return types whose parent function is reachable from another crate, and all
/// type-alias opaque types. For example, the future of `pub async fn f<T>` or of `async fn h` in
/// `impl Tr for S`, and `impl Fn()` in a private `type F = impl Fn();`.
fn root_opaques(tcx: TyCtxt<'_>) -> Vec<LocalDefId> {
    let effective_visibilities = tcx.effective_visibilities(());
    let is_root = |opaque: &LocalDefId| match tcx.opaque_ty_origin(opaque.to_def_id()) {
        OpaqueTyOrigin::FnReturn { parent, in_trait_or_impl }
        | OpaqueTyOrigin::AsyncFn { parent, in_trait_or_impl } => {
            let has_hidden_type = match in_trait_or_impl {
                Some(RpitContext::Trait) => tcx.defaultness(parent).has_value(),
                None | Some(RpitContext::TraitImpl) => true,
            };
            let is_reachable =
                parent.as_local().is_some_and(|parent| effective_visibilities.is_reachable(parent));
            has_hidden_type && is_reachable
        }
        OpaqueTyOrigin::TyAlias { .. } => true,
    };
    tcx.hir_crate_items(()).opaques().filter(is_root).collect()
}

/// Returns the standard auto traits available while compiling this crate.
fn checked_auto_traits(tcx: TyCtxt<'_>) -> Vec<(CheckedAutoTrait, DefId)> {
    CheckedAutoTrait::ALL
        .into_iter()
        .filter_map(|auto_trait| Some((auto_trait, auto_trait.def_id(tcx)?)))
        .collect()
}

/// Records verified conditions after lifetime checking and before GHOST MIR is dropped.
/// Each root, such as the future of `pub async fn f<T>`, gets one record under its `root_key`.
pub(crate) fn collect(tcx: TyCtxt<'_>, crate_items: &CrateItems, lifetime_checked: bool) {
    let traits = checked_auto_traits(tcx);
    let local_definitions = LocalDefinitions::new(tcx);
    let mut roots = HashMap::new();
    let mut duplicates = HashSet::new();
    for opaque in root_opaques(tcx) {
        let key = root_key(tcx, opaque);
        let record =
            record_root(tcx, crate_items, lifetime_checked, &traits, &local_definitions, opaque);
        if roots.insert(key.clone(), record).is_some() {
            duplicates.insert(key);
        }
    }
    // `check` warns that it cannot find these verified roots
    roots.retain(|key, _| !duplicates.contains(key));
    *GHOST_RECORDS.write().unwrap() = Some(GhostRecords { lifetime_checked, roots });
}

/// Computes all verified auto-trait conditions and diagnostic causes for one root opaque type.
/// For `pub async fn f<T>(x: T)`, this records `Send: {T: Send}`, `Sync: {T: Sync}`, and so on.
fn record_root<'tcx>(
    tcx: TyCtxt<'tcx>,
    crate_items: &CrateItems,
    lifetime_checked: bool,
    traits: &[(CheckedAutoTrait, DefId)],
    local_definitions: &LocalDefinitions<'tcx>,
    opaque: LocalDefId,
) -> GhostRecord {
    if !lifetime_checked {
        let hidden_ty = tcx.type_of_opaque_hir_typeck(opaque).instantiate_identity();
        if has_local_coroutine(tcx, hidden_ty.skip_normalization()) {
            return GhostRecord::NoLifetime;
        }
    }
    let mut conditions = AutoTraitConditions::default();
    let mut constituents: FxIndexMap<Constituent<'tcx>, AutoTraitConditions> =
        FxIndexMap::default();
    for &(auto_trait, trait_def_id) in traits {
        let mut diagnostic_conditions = FxIndexMap::default();
        let condition = auto_trait_condition(
            tcx,
            opaque,
            trait_def_id,
            local_definitions,
            !lifetime_checked,
            Some(&mut diagnostic_conditions),
        );
        for (constituent, condition) in diagnostic_conditions {
            constituents.entry(constituent).or_default().insert(auto_trait, condition);
        }
        conditions.insert(auto_trait, condition);
    }
    let parent = opaque_parent(tcx, opaque);
    let causes = constituents
        .into_iter()
        .filter_map(|(constituent, conditions)| {
            mismatch_cause(tcx, crate_items, parent, constituent, conditions)
        })
        .collect();
    GhostRecord::Checked { conditions: Box::new(conditions), causes }
}

/// Builds a diagnostic cause for one constituent, or returns `None` when it cannot name it.
/// For example, a ghost-only capture `x: T` gets a note and a help to use `x` in exec code.
fn mismatch_cause<'tcx>(
    tcx: TyCtxt<'tcx>,
    crate_items: &CrateItems,
    parent: LocalDefId,
    constituent: Constituent<'tcx>,
    conditions: AutoTraitConditions,
) -> Option<MismatchCause> {
    let Constituent { def_id, kind, index, ty } = constituent;
    if CheckedAutoTrait::ALL
        .into_iter()
        .all(|checked| conditions.get(checked).is_none_or(|condition| condition.is_always()))
    {
        return None;
    }
    // Without Verus mode information, we cannot suggest how to retain the value in the EXEC type
    let item = tcx.typeck_root_def_id_local(def_id);
    if kind == ConstituentKind::Witness && !crate_items.has_ghost_mir(item) {
        return None;
    }
    // The closures and futures inside the value name the values that matter
    if contains_local_closure_or_future(ty) {
        return None;
    }
    let (variable, binding_span) = match kind {
        ConstituentKind::Upvar => {
            let Some(capture) = tcx.closure_captures(def_id).get(index) else {
                panic!("internal error: auto_traits capture {index} of {def_id:?}");
            };
            (Some(capture.to_string(tcx)), tcx.hir_span(capture.get_root_variable()))
        }
        ConstituentKind::Witness => {
            let layout = tcx.mir_coroutine_witnesses(def_id);
            let fields = layout.iter().flat_map(|layout| layout.field_tys.iter());
            let Some(field) = fields.filter(|field| !field.ignore_for_traits).nth(index) else {
                panic!("internal error: auto_traits witness field {index} of {def_id:?}");
            };
            // The GHOST MIR holds a spec copy `(Verus spec x)` of each exec variable `x`
            // that spec code reads (see shadow_name in verus_time_travel_prevention.rs)
            let variable = field.debuginfo_name.map(|name| {
                let name = name.as_str();
                let copied = name.strip_prefix("(Verus spec ").and_then(|x| x.strip_suffix(')'));
                copied.unwrap_or(name).to_string()
            });
            (variable, field.source_info.span)
        }
    };
    let type_name = display_ty(tcx, ty);
    let value = match &variable {
        Some(variable) => format!("`{variable}` (type `{type_name}`)"),
        None => format!("a value of type `{type_name}`"),
    };
    let mut note = match kind {
        ConstituentKind::Upvar => format!(
            "{value} is captured only by ghost code, so the compiled closure does not capture it"
        ),
        ConstituentKind::Witness => format!(
            "{value} is held across an `.await` only by ghost code, so it is dropped from the \
             compiled future"
        ),
    };
    if item != parent {
        note += &format!(" (in `{}`)", tcx.def_path_str(item));
    }
    let mode =
        if crate_items.has_ghost_mir(item) { variable_mode(tcx, item, binding_span) } else { None };
    let help = variable.map(|variable| {
        let use_in_exec = match kind {
            ConstituentKind::Upvar => {
                format!("in exec code inside the closure, for example `let _ = &{variable};`")
            }
            ConstituentKind::Witness => {
                format!("in exec code after the await, for example `let _ = {variable};`")
            }
        };
        let wrapper = match mode {
            Some(Mode::Proof) => Some("Tracked"),
            Some(Mode::Spec) => Some("Ghost"),
            _ => None,
        };
        if let Some(wrapper) = wrapper {
            format!(
                "move `{variable}` into a `{wrapper}` with an explicit type \
                 (`let {variable}: {wrapper}<{type_name}> = {wrapper}({variable});`) and use \
                 that {use_in_exec}"
            )
        } else {
            format!("use `{variable}` {use_in_exec}")
        }
    });
    Some(MismatchCause { conditions, note, help })
}

/// Checks whether a type contains a local closure, coroutine, witness, or opaque type.
/// For example, true for `Option<{closure}>` and false for `Option<Rc<u64>>`.
fn contains_local_closure_or_future(ty: Ty<'_>) -> bool {
    ty.walk().any(|arg| {
        arg.as_type().is_some_and(|ty| match *ty.kind() {
            ty::Closure(def_id, _)
            | ty::CoroutineClosure(def_id, _)
            | ty::Coroutine(def_id, _)
            | ty::CoroutineWitness(def_id, _)
            | ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id }, .. }) => def_id.is_local(),
            _ => false,
        })
    })
}

/// Checks whether a type contains a local coroutine, following local opaque types.
/// For example, true for a local `impl Future` whose hidden type is an `async` block.
fn has_local_coroutine<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    // Walks `ty` and the hidden types of its local opaque types; `visited` stops opaque cycles
    fn visit<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, visited: &mut HashSet<Ty<'tcx>>) -> bool {
        let mut walker = ty.walk();
        while let Some(arg) = walker.next() {
            let Some(ty) = arg.as_type() else { continue };
            match *ty.kind() {
                ty::Coroutine(def_id, _) | ty::CoroutineWitness(def_id, _) if def_id.is_local() => {
                    return true;
                }
                ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id }, args, .. })
                    if let Some(def_id) = def_id.as_local() =>
                {
                    walker.skip_current_subtree();
                    if visited.insert(ty) {
                        let hidden = tcx.type_of_opaque_hir_typeck(def_id).instantiate(tcx, args);
                        if visit(tcx, hidden.skip_normalization(), visited) {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    visit(tcx, ty, &mut HashSet::new())
}

/// Finds the Verus mode recorded at uses of one variable binding.
/// For example, `Mode::Proof` for a proof variable `x`, so the help suggests `Tracked`.
fn variable_mode(tcx: TyCtxt<'_>, item: LocalDefId, binding_span: Span) -> Option<Mode> {
    let query = crate::query::get_global_query(tcx)?;
    let (erasure_info, erasure_modes) =
        query.get_erasure_modes_for_def_id(item.to_def_id()).ok()??;
    let uses: HashSet<AstId> = erasure_info
        .local_hir_vir_ids
        .iter()
        .filter_map(|(hir_id, ast_id)| {
            let (_, _, binding) = crate::erase::get_binder_hir_id(tcx, (*hir_id)?)?;
            (tcx.hir_span(binding) == binding_span).then_some(*ast_id)
        })
        .collect();
    let modes = &erasure_modes.local_modes;
    modes.iter().find_map(|(span, (mode, _))| uses.contains(&span.id).then_some(*mode))
}

/// Compares compiled conditions with the verified records and emits errors or warnings.
/// For example, it errors if the verified future needs `T: Send` but the compiled one does not.
pub(crate) fn check(tcx: TyCtxt<'_>) -> Result<(), ErrorGuaranteed> {
    let records = GHOST_RECORDS.read().unwrap();
    // `None` if the GHOST pass had errors before `collect`
    let Some(records) = records.as_ref() else {
        return Ok(());
    };
    let traits = checked_auto_traits(tcx);
    let local_definitions = LocalDefinitions::new(tcx);
    let mut result = Ok(());
    for opaque in root_opaques(tcx) {
        let span = tcx.def_span(opaque_parent(tcx, opaque));
        let description = opaque_description(tcx, opaque);
        match records.roots.get(&root_key(tcx, opaque)) {
            None => {
                let note = format!("Verus cannot find the verified {description}");
                warn_cannot_check(tcx, span, &description, vec![note]);
            }
            Some(GhostRecord::NoLifetime) => {
                let message = format!(
                    "Verus cannot check the auto traits of the compiled {description} without \
                     lifetime checking (`--no-lifetime`)"
                );
                tcx.dcx().struct_span_warn(span, message).emit();
            }
            Some(GhostRecord::Checked { conditions, causes }) => {
                let mut mismatches = Vec::new();
                let mut unknown = FxIndexSet::default();
                for &(auto_trait, trait_def_id) in &traits {
                    let Some(verified) = conditions.get(auto_trait) else {
                        let name = auto_trait.name();
                        panic!("internal error: auto_traits GHOST record without {name}");
                    };
                    let compiled = auto_trait_condition(
                        tcx,
                        opaque,
                        trait_def_id,
                        &local_definitions,
                        !records.lifetime_checked,
                        None,
                    );
                    match compare(verified, &compiled) {
                        Comparison::Safe => {}
                        Comparison::Unknown(reason) => {
                            unknown.insert(reason.note());
                        }
                        comparison => mismatches.push((auto_trait, comparison)),
                    }
                }
                if !mismatches.is_empty() {
                    result = Err(report_mismatches(tcx, span, &description, &mismatches, causes));
                } else if !unknown.is_empty() {
                    warn_cannot_check(tcx, span, &description, unknown.into_iter().collect());
                }
            }
        }
    }
    result
}

/// Names `opaque` in diagnostics: "future returned by `f`", "return type of `g`",
/// "type alias `F`", or "associated type `<S as Mk>::Out`".
fn opaque_description(tcx: TyCtxt<'_>, opaque: LocalDefId) -> String {
    let parent = opaque_parent(tcx, opaque).to_def_id();
    let name = tcx.def_path_str(parent);
    match tcx.opaque_ty_origin(opaque.to_def_id()) {
        OpaqueTyOrigin::AsyncFn { .. } => format!("future returned by `{name}`"),
        OpaqueTyOrigin::FnReturn { .. } => format!("return type of `{name}`"),
        OpaqueTyOrigin::TyAlias { .. } => format!("{} `{name}`", tcx.def_descr(parent)),
    }
}

/// Emits the non-blocking warning used when an auto-trait comparison is incomplete.
fn warn_cannot_check(tcx: TyCtxt<'_>, span: Span, description: &str, notes: Vec<String>) {
    let message = format!(
        "Verus cannot check that the auto traits of the {description} match before and after \
         ghost code is erased"
    );
    let mut diag = tcx.dcx().struct_span_warn(span, message);
    for note in notes {
        diag.note(note);
    }
    let report = match vir::util::get_verus_github_bug_report_url() {
        Some(url) => format!("please report this at {url}"),
        None => "please report this as a Verus issue".to_string(),
    };
    diag.help(format!(
        "if the auto traits differ, using the compiled crate could be unsound, including when it \
         is built with Cargo; {report} so the missing check can be investigated"
    ));
    diag.emit();
}

/// Checks whether one constituent condition contains the requirement behind a mismatch.
/// For example, a capture with `{T: Send}` explains a mismatch missing `T: Send`.
fn causes_mismatch(comparison: &Comparison, condition: &AutoTraitCondition) -> bool {
    let Comparison::Mismatch { verified, verified_only } = comparison else {
        return false;
    };
    match (verified, condition) {
        (AutoTraitCondition::Never, AutoTraitCondition::Never) => true,
        (AutoTraitCondition::Conditional(_), AutoTraitCondition::Conditional(requirements)) => {
            verified_only.iter().any(|requirement| requirements.contains_key(requirement))
        }
        _ => false,
    }
}

/// Emits one error naming the mismatched auto traits of a root and the values that explain them.
/// For example, missing `T: Send` shows the note and help of a ghost-only value of type `T`.
fn report_mismatches(
    tcx: TyCtxt<'_>,
    span: Span,
    description: &str,
    mismatches: &[(CheckedAutoTrait, Comparison)],
    causes: &[MismatchCause],
) -> ErrorGuaranteed {
    let trait_names = mismatches
        .iter()
        .map(|(auto_trait, _)| format!("`{}`", auto_trait.name()))
        .collect::<Vec<_>>()
        .join(", ");
    let message = format!(
        "the auto-trait conditions of the {description} differ before and after ghost code is \
         erased: {trait_names}"
    );
    let mut diag = tcx.dcx().struct_span_err(span, message);
    let mut notes = FxIndexSet::default();
    let mut helps = FxIndexSet::default();
    for cause in causes {
        let causes_any_mismatch = mismatches.iter().any(|(auto_trait, comparison)| {
            cause
                .conditions
                .get(*auto_trait)
                .is_some_and(|condition| causes_mismatch(comparison, condition))
        });
        if !causes_any_mismatch {
            continue;
        }
        notes.insert(cause.note.clone());
        if let Some(help) = &cause.help {
            helps.insert(help.clone());
        }
    }
    for note in notes {
        diag.note(note);
    }
    for help in helps {
        diag.help(help);
    }
    diag.emit_err()
}

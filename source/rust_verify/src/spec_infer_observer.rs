//! The `-V observer=spec-infer` observer: infers a `requires` and `ensures` for each
//! unspecified loop-free exec function (see `vir::spec_infer`) and reports them as JSON.

use serde::Serialize;
use std::any::Any;
use vir::spec_infer::{FunctionReport, Outcome, SourceNames};

pub const SUMMARY_PREFIX: &str = "SPEC-INFER:";

#[derive(Serialize)]
struct CalleeJson {
    name: String,
    has_requires: bool,
    has_ensures: bool,
}

/// A spec function that the clauses call and that has to be added to a type.
#[derive(Serialize)]
struct HelperJson {
    /// The type, as a path in source, and where it is declared.
    #[serde(rename = "type")]
    typ: String,
    type_file: Option<String>,
    type_line: Option<u32>,
    /// For an enum, the variant whose field is read or that is constructed.
    #[serde(skip_serializing_if = "Option::is_none")]
    variant: Option<String>,
    /// The field the function reads; absent for the function that constructs the type.
    #[serde(skip_serializing_if = "Option::is_none")]
    field: Option<String>,
    /// For a field that is a mutable reference: "current" if the function gives what the
    /// field points to, "final" if it gives what the field points to when its borrow ends.
    #[serde(skip_serializing_if = "Option::is_none")]
    reference: Option<&'static str>,
    /// Where the function's body is visible, as written in `open(..)`: "crate" or
    /// "in crate::m"; empty for everywhere. Absent for a `closed` function.
    #[serde(skip_serializing_if = "Option::is_none")]
    open: Option<String>,
    name: String,
}

#[derive(Serialize)]
struct FunctionJson {
    name: String,
    file: Option<String>,
    line: Option<u32>,
    /// "inferred", "skipped" (already has a specification), or "unsupported".
    status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    requires: Option<Vec<String>>,
    /// For an implementation of a trait method: the spec function of the trait that the
    /// `requires` clauses are the body of.
    #[serde(skip_serializing_if = "Option::is_none")]
    requires_fn: Option<String>,
    /// For an implementation of a trait method: the spec function through which the trait
    /// leaves the method's precondition to its implementations, whatever the status.
    #[serde(skip_serializing_if = "Option::is_none")]
    trait_requires_fn: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    ensures: Option<Vec<String>>,
    /// The expression of a `returns` clause.
    #[serde(skip_serializing_if = "Option::is_none")]
    returns: Option<String>,
    /// The name the `ensures` clauses use for the return value.
    #[serde(skip_serializing_if = "Option::is_none")]
    ret_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    callees: Option<Vec<CalleeJson>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    helpers: Vec<HelperJson>,
    /// Every function the body calls, whatever the status.
    all_callees: Vec<CalleeJson>,
}

#[derive(Default)]
pub struct SpecInferObserver {
    reports: Vec<FunctionReport>,
    span_resolver: Option<vir::vir_observer::SpanResolver>,
    source_names: std::sync::Arc<SourceNames>,
}

/// How the source of the crate being compiled names things: whether it has the standard
/// prelude, how it reaches `alloc`, and by which paths each of its types can be named.
pub(crate) fn source_names<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
) -> SourceNames {
    use rustc_hir::def::DefKind;
    use rustc_hir::{ItemKind, UseKind};
    use rustc_middle::ty::Visibility;
    use rustc_span::def_id::{CRATE_DEF_ID, DefId};
    use std::collections::{HashMap, HashSet, VecDeque};

    let root = CRATE_DEF_ID.to_def_id();
    let mut std_prelude = false;
    let mut alloc: Option<&str> = None;
    // What each module of the crate declares or exports: name, item, visibility.
    // The visibility is the module that the name is restricted to, if it is.
    let mut children: HashMap<DefId, Vec<(String, DefId, Option<DefId>)>> = HashMap::new();
    let restricted_to = |vis| match vis {
        Visibility::Public => None,
        Visibility::Restricted(module) => Some(DefId::from(module)),
    };
    for item in crate::util::iter_crate_free_items(tcx) {
        let def_id = item.owner_id.def_id;
        let parent = tcx.local_parent(def_id).to_def_id();
        match &item.kind {
            // The compiler imports the prelude with a `use` of its own.
            ItemKind::Use(path, UseKind::Glob) if parent == root => {
                let names: Vec<&str> = path.segments.iter().map(|s| s.ident.as_str()).collect();
                std_prelude |= names.windows(2).any(|w| w == ["std", "prelude"]);
            }
            ItemKind::ExternCrate(_, ident) if parent == root => match ident.as_str() {
                "alloc" => alloc = Some("alloc"),
                "std" => alloc = alloc.or(Some("std")),
                _ => {}
            },
            _ => {}
        }
        if tcx.def_kind(parent) != DefKind::Mod {
            continue;
        }
        if let Some(name) = tcx.opt_item_name(def_id.to_def_id()) {
            let vis = restricted_to(tcx.visibility(def_id.to_def_id()));
            let entry = (name.to_string(), def_id.to_def_id(), vis);
            children.entry(parent).or_default().push(entry);
        }
    }
    let modules: Vec<DefId> = std::iter::once(root)
        .chain(children.values().flatten().map(|(_, def_id, _)| *def_id))
        .filter(|def_id| tcx.def_kind(*def_id) == DefKind::Mod)
        .collect();
    for module in modules {
        let Some(local) = module.as_local() else {
            continue;
        };
        for child in tcx.module_children_local(local) {
            if let Some(def_id) = child.res.opt_def_id() {
                let entry = (child.ident.to_string(), def_id, restricted_to(child.vis));
                children.entry(module).or_default().push(entry);
            }
        }
    }
    // Every path from the crate's root to a type, with the module inside which all of the
    // path is visible. Shorter paths are found first.
    let mut paths: HashMap<vir::ast::Path, Vec<(String, Option<vir::ast::Path>)>> = HashMap::new();
    let mut seen: HashSet<(DefId, Option<DefId>)> = HashSet::new();
    let mut queue: VecDeque<(DefId, String, Option<DefId>)> = VecDeque::new();
    queue.push_back((root, "crate".to_string(), None));
    while let Some((module, path, scope)) = queue.pop_front() {
        if !seen.insert((module, scope)) {
            continue;
        }
        for (name, def_id, vis) in children.get(&module).into_iter().flatten() {
            let scope = match (*vis, scope) {
                (None, scope) => scope,
                (Some(to), None) => Some(to),
                (Some(to), Some(scope)) if tcx.is_descendant_of(to, scope) => Some(to),
                (Some(to), Some(scope)) if tcx.is_descendant_of(scope, to) => Some(scope),
                _ => continue,
            };
            let scope = scope.filter(|scope| *scope != root);
            let path = format!("{}::{}", path, name);
            match tcx.def_kind(*def_id) {
                DefKind::Mod if def_id.is_local() => queue.push_back((*def_id, path, scope)),
                DefKind::Struct | DefKind::Enum | DefKind::Union if def_id.is_local() => {
                    let to_vir = |def_id: DefId| {
                        crate::rust_to_vir_path::def_id_to_vir_path_option(tcx, verus_items, def_id)
                    };
                    let scope_path = match scope {
                        Some(scope) => match to_vir(scope) {
                            Some(scope) => Some(scope),
                            None => continue,
                        },
                        None => None,
                    };
                    if let Some(typ) = to_vir(*def_id) {
                        paths.entry(typ).or_default().push((path, scope_path));
                    }
                }
                _ => {}
            }
        }
    }
    SourceNames {
        std_prelude,
        alloc: alloc.unwrap_or(if std_prelude { "std" } else { "alloc" }).to_string(),
        paths,
    }
}

impl SpecInferObserver {
    pub fn new() -> Self {
        Default::default()
    }

    pub(crate) fn set_source_names(&mut self, names: std::sync::Arc<SourceNames>) {
        self.source_names = names;
    }

    pub fn summary_json(&self) -> String {
        let functions: Vec<FunctionJson> = self
            .reports
            .iter()
            .map(|report| {
                let location = self.span_resolver.as_ref().and_then(|r| r(&report.span));
                let mut json = FunctionJson {
                    name: report.name.clone(),
                    file: location.as_ref().map(|l| (*l.file).clone()),
                    line: location.as_ref().map(|l| l.line),
                    status: "skipped",
                    reason: None,
                    requires: None,
                    requires_fn: None,
                    trait_requires_fn: report.trait_requires_fn.clone(),
                    ensures: None,
                    returns: None,
                    ret_name: None,
                    callees: None,
                    helpers: Vec::new(),
                    all_callees: report
                        .all_callees
                        .iter()
                        .map(|c| CalleeJson {
                            name: c.name.clone(),
                            has_requires: c.has_requires,
                            has_ensures: c.has_ensures,
                        })
                        .collect(),
                };
                match &report.outcome {
                    Outcome::Skipped => {}
                    Outcome::Unsupported(reason) => {
                        json.status = "unsupported";
                        json.reason = Some(reason.clone());
                    }
                    Outcome::Inferred(spec) => {
                        json.status = "inferred";
                        json.requires = Some(spec.requires.clone());
                        json.requires_fn = spec.requires_fn.clone();
                        json.ensures = Some(spec.ensures.clone());
                        json.returns = spec.returns.clone();
                        json.ret_name = spec.ret_name.clone();
                        json.helpers = spec
                            .helpers
                            .iter()
                            .map(|h| {
                                let location = self.span_resolver.as_ref().and_then(|r| r(&h.span));
                                HelperJson {
                                    typ: h.typ.clone(),
                                    type_file: location.as_ref().map(|l| (*l.file).clone()),
                                    type_line: location.as_ref().map(|l| l.line),
                                    variant: h.variant.clone(),
                                    field: h.field.clone(),
                                    reference: h
                                        .reference
                                        .map(|of_final| if of_final { "final" } else { "current" }),
                                    open: h.open.clone(),
                                    name: h.name.clone(),
                                }
                            })
                            .collect();
                        json.callees = Some(
                            spec.callees
                                .iter()
                                .map(|c| CalleeJson {
                                    name: c.name.clone(),
                                    has_requires: c.has_requires,
                                    has_ensures: c.has_ensures,
                                })
                                .collect(),
                        );
                    }
                }
                json
            })
            .collect();
        format!(
            "{}{}",
            SUMMARY_PREFIX,
            serde_json::to_string(&functions).expect("observer summary serializes")
        )
    }
}

impl vir::vir_observer::VirObserver for SpecInferObserver {
    fn on_span_resolver(&mut self, resolver: &vir::vir_observer::SpanResolver) {
        self.span_resolver = Some(resolver.clone());
    }
    fn on_krate_sst(&mut self, ctx: &vir::context::Ctx, krate: &vir::sst::KrateSst) {
        self.reports = vir::spec_infer::infer_krate(ctx, krate, &self.source_names);
    }
    fn as_any(&self) -> &dyn Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn Any {
        self
    }
}

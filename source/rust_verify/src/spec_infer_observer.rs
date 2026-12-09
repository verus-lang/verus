//! The `-V observer=spec-infer` observer: infers a `requires` and `ensures` for each
//! unspecified loop-free exec function (see `vir::spec_infer`) and reports them as JSON.

use serde::Serialize;
use std::any::Any;
use vir::spec_infer::{FunctionReport, Outcome};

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
}

impl SpecInferObserver {
    pub fn new() -> Self {
        Default::default()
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
        self.reports = vir::spec_infer::infer_krate(ctx, krate);
    }
    fn as_any(&self) -> &dyn Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn Any {
        self
    }
}

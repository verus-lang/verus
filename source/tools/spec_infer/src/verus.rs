//! Running Verus and reading its diagnostics.

use serde::Deserialize;
use std::path::{Path, PathBuf};
use std::process::Command;

const SUMMARY_PREFIX: &str = "SPEC-INFER:";

/// A callee of an analyzed function, as reported by the `spec-infer` observer.
#[derive(Deserialize, Clone, Debug)]
pub struct Callee {
    pub name: String,
    pub has_requires: bool,
    pub has_ensures: bool,
}

/// A spec function that an inferred specification calls and that has to be added to a struct.
#[derive(Deserialize, Clone, Debug)]
pub struct HelperRecord {
    /// The struct, as a path in source, and where it is declared.
    #[serde(rename = "type")]
    pub typ: String,
    pub type_file: Option<String>,
    pub type_line: Option<u32>,
    /// For an enum, the variant whose field is read or that is constructed.
    pub variant: Option<String>,
    /// The field the function reads; absent for the function that constructs the struct.
    pub field: Option<String>,
    /// For a field that is a mutable reference: "current" if the function gives what the
    /// field points to, "final" if it gives what the field points to when its borrow ends.
    pub reference: Option<String>,
    /// Where the function's body is visible, as written in `open(..)`: "crate" or
    /// "in crate::m"; empty for everywhere. Absent for a `closed` function.
    pub open: Option<String>,
    pub name: String,
}

/// The `spec-infer` observer's report for one function.
#[derive(Deserialize, Clone, Debug)]
pub struct Record {
    pub name: String,
    pub file: Option<String>,
    pub line: Option<u32>,
    /// "inferred", "skipped" (already has a specification), or "unsupported".
    pub status: String,
    pub reason: Option<String>,
    #[serde(default)]
    pub requires: Vec<String>,
    /// For an implementation of a trait method: the spec function of the trait that the
    /// `requires` clauses are the body of.
    pub requires_fn: Option<String>,
    /// For an implementation of a trait method: the spec function through which the trait
    /// leaves the method's precondition to its implementations, whatever the status.
    pub trait_requires_fn: Option<String>,
    #[serde(default)]
    pub ensures: Vec<String>,
    pub returns: Option<String>,
    pub ret_name: Option<String>,
    #[serde(default)]
    pub callees: Vec<Callee>,
    #[serde(default)]
    pub helpers: Vec<HelperRecord>,
}

#[derive(Deserialize)]
struct RawSpan {
    file_name: String,
    line_start: usize,
    is_primary: bool,
    #[serde(default)]
    label: Option<String>,
}

/// The labels Verus puts on the place where a function returns without its postcondition.
/// The postcondition itself, which is the primary span, can belong to another function: the
/// trait method that this one implements.
const EXIT_LABELS: [&str; 2] = ["at the end of the function body", "at this exit"];

#[derive(Deserialize)]
struct RawDiagnostic {
    message: String,
    level: String,
    #[serde(default)]
    spans: Vec<RawSpan>,
}

/// An error Verus reported, with the places it points at.
#[derive(Clone, Debug)]
pub struct VerusError {
    pub message: String,
    /// (file, line) of each place the error is about: where a function returns without its
    /// postcondition, if the error says so, and otherwise each primary span.
    pub locations: Vec<(PathBuf, usize)>,
}

pub struct VerusRun {
    /// The observer's reports; empty if Verus stopped before the observer ran.
    pub records: Vec<Record>,
    pub errors: Vec<VerusError>,
    /// Whether Verus got as far as verifying function bodies. False when an earlier error
    /// (for example a quantifier with no trigger) stopped it.
    pub completed: bool,
}

/// Run Verus on `file` with the `spec-infer` observer, verifying as usual.
pub fn run_verus(verus: &Path, file: &Path, extra_args: &[String]) -> Result<VerusRun, String> {
    let output = Command::new(verus)
        .arg(file)
        .args(["--error-format=json", "-V", "observer=spec-infer"])
        .args(extra_args)
        .output()
        .map_err(|e| format!("could not run {}: {}", verus.display(), e))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    let mut records = Vec::new();
    let mut errors = Vec::new();
    for line in stderr.lines() {
        let Ok(diagnostic) = serde_json::from_str::<RawDiagnostic>(line) else {
            continue;
        };
        if let Some(json) = diagnostic.message.strip_prefix(SUMMARY_PREFIX) {
            let mut rs: Vec<Record> = serde_json::from_str(json)
                .map_err(|e| format!("could not read the spec-infer report: {}", e))?;
            records.append(&mut rs);
        } else if diagnostic.level == "error" && !diagnostic.spans.is_empty() {
            let is_exit =
                |s: &&RawSpan| s.label.as_deref().is_some_and(|l| EXIT_LABELS.contains(&l));
            let at_exit = diagnostic.spans.iter().any(|s| is_exit(&s));
            let locations = diagnostic
                .spans
                .iter()
                .filter(|s| if at_exit { is_exit(s) } else { s.is_primary })
                .map(|s| (PathBuf::from(&s.file_name), s.line_start))
                .collect();
            errors.push(VerusError { message: diagnostic.message, locations });
        }
    }
    // Verus reports the modules in an order that changes from run to run. What the tool
    // writes must not depend on it, so the functions are taken in source order.
    records.sort_by(|a, b| (&a.file, a.line, &a.name).cmp(&(&b.file, b.line, &b.name)));
    let completed = stdout.lines().any(|l| l.starts_with("verification results::"));
    if !completed && errors.is_empty() {
        return Err(format!("Verus failed without reporting an error:\n{}{}", stdout, stderr));
    }
    Ok(VerusRun { records, errors, completed })
}

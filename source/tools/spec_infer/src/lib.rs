//! Bottom-up specification inference for a Verus file.
//!
//! Repeatedly runs Verus with the `spec-infer` observer, and writes the inferred `requires`,
//! `ensures` and `returns` clauses into the source of every function whose callees are all
//! specified. Each such round makes the callers of those functions ready for the next one.
//! Every run of Verus also verifies the file, which checks the specifications written in the
//! round before.

pub mod source_edit;
pub mod verus;

use serde::Serialize;
use source_edit::{Clauses, FnLoc};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use verus::{Record, VerusError, VerusRun};

pub struct Config {
    /// The Verus executable.
    pub verus: PathBuf,
    /// The crate root. It and the files of its modules are edited in place.
    pub file: PathBuf,
    /// Extra arguments for every run of Verus.
    pub verus_args: Vec<String>,
}

#[derive(Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    /// The inferred specification was written into the source.
    Applied,
    /// The function already had a specification.
    AlreadySpecified,
    /// The observer cannot analyze the function.
    Unsupported,
    /// A callee has no specification and did not get one, so nothing was written.
    Blocked,
}

#[derive(Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Check {
    /// Verus verifies the function with its specification in place.
    Verified,
    /// Verus reports errors for the function with its specification in place.
    Failed,
}

#[derive(Serialize, Clone, Debug)]
pub struct FunctionReport {
    pub name: String,
    pub file: Option<String>,
    pub status: Status,
    /// The round in which the specification was written, starting at 1.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub round: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub ensures: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub returns: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub check: Option<Check>,
    /// Verus's errors for a function whose check failed.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub errors: Vec<String>,
    /// Why the function is unsupported.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// The unspecified callees of a blocked function.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub blocked_on: Vec<String>,
}

#[derive(Serialize, Clone, Debug)]
pub struct Report {
    /// The number of rounds in which specifications were written.
    pub rounds: usize,
    pub functions: Vec<FunctionReport>,
}

/// A function whose specification this run wrote.
struct Applied {
    record: Record,
    round: usize,
    /// Identifies the function in its file across edits.
    key: (PathBuf, String, usize),
    check: Option<Check>,
    errors: Vec<String>,
    /// The specification stops Verus before verification (for example a quantifier with no
    /// trigger), so it is kept out of the source until the end to let other functions proceed.
    held_back: bool,
}

fn clauses(record: &Record) -> Clauses {
    Clauses {
        requires: record.requires.clone(),
        ensures: record.ensures.clone(),
        returns: record.returns.clone(),
        ret_name: record.ret_name.clone(),
    }
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("could not read {}: {}", path.display(), e))
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("could not write {}: {}", path.display(), e))
}

/// The function `record` reports on, in its file.
fn locate(record: &Record, functions: &[FnLoc]) -> Option<FnLoc> {
    let line = record.line? as usize;
    let ident = record.name.rsplit("::").next()?;
    let named = || functions.iter().filter(|f| f.ident == ident);
    named()
        .find(|f| f.sig_line == line)
        .or_else(|| named().find(|f| f.first_line <= line && line <= f.last_line))
        .cloned()
}

/// Write the specifications of `records` into their files. Returns each record's function key,
/// or an error message for a function that could not be found in the source.
fn apply(records: &[&Record]) -> Result<Vec<Result<(PathBuf, String, usize), String>>, String> {
    let mut by_file: HashMap<PathBuf, Vec<usize>> = HashMap::new();
    let mut results: Vec<Result<(PathBuf, String, usize), String>> = Vec::new();
    for (i, record) in records.iter().enumerate() {
        match &record.file {
            Some(file) => {
                by_file.entry(PathBuf::from(file)).or_default().push(i);
                results.push(Err(String::new()));
            }
            None => results.push(Err("the function's source file is unknown".to_string())),
        }
    }
    for (file, indices) in by_file {
        let text = read(&file)?;
        let functions = source_edit::functions(&text)?;
        let mut edits: Vec<(FnLoc, Clauses)> = Vec::new();
        for i in indices {
            match locate(records[i], &functions) {
                Some(loc) => {
                    results[i] = Ok((file.clone(), loc.ident.clone(), loc.ordinal));
                    edits.push((loc, clauses(records[i])));
                }
                None => {
                    results[i] = Err("could not find the function in its source file".to_string());
                }
            }
        }
        write(&file, &source_edit::insert_clauses(&text, &edits))?;
    }
    Ok(results)
}

/// The errors of `run` that point into each of the given functions.
fn errors_by_function(
    run: &VerusRun,
    keys: &[(PathBuf, String, usize)],
) -> Result<HashMap<(PathBuf, String, usize), Vec<String>>, String> {
    let mut functions_by_file: HashMap<PathBuf, Vec<FnLoc>> = HashMap::new();
    for (file, _, _) in keys {
        if !functions_by_file.contains_key(file) {
            functions_by_file.insert(file.clone(), source_edit::functions(&read(file)?)?);
        }
    }
    let wanted: HashSet<&(PathBuf, String, usize)> = keys.iter().collect();
    let mut found: HashMap<(PathBuf, String, usize), Vec<String>> = HashMap::new();
    for VerusError { message, locations } in run.errors.iter() {
        for (file, line) in locations {
            let Some(functions) = functions_by_file.get(file) else {
                continue;
            };
            // the innermost function containing the line
            let containing = functions
                .iter()
                .filter(|f| f.first_line <= *line && *line <= f.last_line)
                .min_by_key(|f| f.last_line - f.first_line);
            if let Some(f) = containing {
                let key = (file.clone(), f.ident.clone(), f.ordinal);
                if wanted.contains(&key) {
                    let messages = found.entry(key).or_default();
                    if !messages.contains(message) {
                        messages.push(message.clone());
                    }
                }
            }
        }
    }
    Ok(found)
}

pub fn run(config: &Config) -> Result<Report, String> {
    let mut applied: Vec<Applied> = Vec::new();
    // functions the observer inferred a specification for but that could not be written
    let mut not_written: HashMap<String, String> = HashMap::new();
    let mut rounds = 0;
    // What the last round wrote, for undoing part of it: the files' earlier contents and the
    // names of the functions written.
    let mut last_round: Option<(HashMap<PathBuf, String>, Vec<String>)> = None;

    let final_run = loop {
        let run = verus::run_verus(&config.verus, &config.file, &config.verus_args)?;
        let pending: Vec<usize> =
            (0..applied.len()).filter(|i| applied[*i].check.is_none()).collect();
        let pending_keys: Vec<_> = pending.iter().map(|i| applied[*i].key.clone()).collect();
        let mut errors = errors_by_function(&run, &pending_keys)?;

        if !run.completed {
            // Verus stopped before verifying. Take the specifications it objects to back
            // out of the source and try again; they are written back at the end.
            let Some((old_contents, names)) = &last_round else {
                let messages: Vec<&str> = run.errors.iter().map(|e| e.message.as_str()).collect();
                return Err(format!("Verus could not process the file:\n{}", messages.join("\n")));
            };
            let mut any = false;
            for i in pending.iter() {
                if let Some(messages) = errors.remove(&applied[*i].key) {
                    applied[*i].check = Some(Check::Failed);
                    applied[*i].errors = messages;
                    applied[*i].held_back = true;
                    any = true;
                }
            }
            if !any {
                let messages: Vec<&str> = run.errors.iter().map(|e| e.message.as_str()).collect();
                return Err(format!(
                    "Verus could not process the file after specifications were written:\n{}",
                    messages.join("\n")
                ));
            }
            for (file, text) in old_contents.iter() {
                write(file, text)?;
            }
            let keep: Vec<&Record> = applied
                .iter()
                .filter(|a| names.contains(&a.record.name) && !a.held_back)
                .map(|a| &a.record)
                .collect();
            apply(&keep)?;
            continue;
        }

        for i in pending.iter() {
            match errors.remove(&applied[*i].key) {
                Some(messages) => {
                    applied[*i].check = Some(Check::Failed);
                    applied[*i].errors = messages;
                }
                None => applied[*i].check = Some(Check::Verified),
            }
        }

        // A callee counts as specified if the source gives it a specification, or this run
        // wrote one (possibly with no clauses) that is still in the source.
        let written: HashSet<&str> =
            applied.iter().filter(|a| !a.held_back).map(|a| a.record.name.as_str()).collect();
        let tried: HashSet<&str> = applied.iter().map(|a| a.record.name.as_str()).collect();
        let ready: Vec<&Record> = run
            .records
            .iter()
            .filter(|r| r.status == "inferred")
            .filter(|r| !tried.contains(r.name.as_str()) && !not_written.contains_key(&r.name))
            .filter(|r| {
                r.callees
                    .iter()
                    .all(|c| c.has_requires || c.has_ensures || written.contains(c.name.as_str()))
            })
            .collect();
        if ready.is_empty() {
            break run;
        }

        rounds += 1;
        let mut old_contents: HashMap<PathBuf, String> = HashMap::new();
        for record in ready.iter() {
            if let Some(file) = &record.file {
                let file = PathBuf::from(file);
                if !old_contents.contains_key(&file) {
                    old_contents.insert(file.clone(), read(&file)?);
                }
            }
        }
        let keys = apply(&ready)?;
        let mut names = Vec::new();
        for (record, key) in ready.iter().zip(keys) {
            match key {
                Ok(key) => {
                    names.push(record.name.clone());
                    applied.push(Applied {
                        record: (*record).clone(),
                        round: rounds,
                        key,
                        check: None,
                        errors: Vec::new(),
                        held_back: false,
                    });
                }
                Err(message) => {
                    not_written.insert(record.name.clone(), message);
                }
            }
        }
        last_round = Some((old_contents, names));
    };

    // Write back the specifications that were held out of the source. Their functions are
    // unspecified in the final run, which gives their current positions.
    let held_back: Vec<Record> = applied
        .iter()
        .filter(|a| a.held_back)
        .filter_map(|a| {
            let current = final_run.records.iter().find(|r| r.name == a.record.name)?;
            Some(Record { file: current.file.clone(), line: current.line, ..a.record.clone() })
        })
        .collect();
    apply(&held_back.iter().collect::<Vec<_>>())?;

    let written: HashSet<&str> =
        applied.iter().filter(|a| !a.held_back).map(|a| a.record.name.as_str()).collect();
    let mut functions: Vec<FunctionReport> = Vec::new();
    for record in final_run.records.iter() {
        let mut report = FunctionReport {
            name: record.name.clone(),
            file: record.file.clone(),
            status: Status::AlreadySpecified,
            round: None,
            requires: Vec::new(),
            ensures: Vec::new(),
            returns: None,
            check: None,
            errors: Vec::new(),
            reason: None,
            blocked_on: Vec::new(),
        };
        if let Some(a) = applied.iter().find(|a| a.record.name == record.name) {
            report.status = Status::Applied;
            report.round = Some(a.round);
            report.requires = a.record.requires.clone();
            report.ensures = a.record.ensures.clone();
            report.returns = a.record.returns.clone();
            report.check = a.check.clone();
            report.errors = a.errors.clone();
        } else if let Some(message) = not_written.get(&record.name) {
            report.status = Status::Unsupported;
            report.reason = Some(message.clone());
        } else if record.status == "unsupported" {
            report.status = Status::Unsupported;
            report.reason = record.reason.clone();
        } else if record.status == "inferred" {
            report.status = Status::Blocked;
            report.blocked_on = record
                .callees
                .iter()
                .filter(|c| !(c.has_requires || c.has_ensures || written.contains(c.name.as_str())))
                .map(|c| c.name.clone())
                .collect();
        }
        functions.push(report);
    }
    Ok(Report { rounds, functions })
}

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
use source_edit::{Clauses, FnLoc, Helper, StructLoc};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use verus::{HelperRecord, Record, VerusError, VerusRun};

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
    /// For a method of a trait implementation: the spec function that `requires` was written
    /// as the body of.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub requires_fn: Option<String>,
    /// For a method of a trait implementation that got no specification: the spec function
    /// that was written as `false`, because the method's precondition is not known.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unknown_requires_fn: Option<String>,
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

/// Identifies a function across runs of Verus. The name that Verus reports does not: two
/// implementations of a trait for a type of another crate have the same one, and the number
/// in the name of an `impl` block changes when the tool adds blocks before it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Id {
    /// The file, the function's own name, and which function of that name in the file it is.
    Source(PathBuf, String, usize),
    /// The reported name, for a function that is not found in its file.
    Name(String),
}

/// Find the function of each of `records` in its file.
fn locate_all(records: &[Record]) -> Result<Vec<Id>, String> {
    let mut functions: HashMap<PathBuf, Vec<FnLoc>> = HashMap::new();
    let mut located = Vec::new();
    for record in records {
        let loc = match &record.file {
            Some(file) => {
                let file = PathBuf::from(file);
                if !functions.contains_key(&file) {
                    functions.insert(file.clone(), source_edit::functions(&read(&file)?)?);
                }
                locate(record, &functions[&file]).map(|loc| (file, loc))
            }
            None => None,
        };
        located.push(match loc {
            Some((file, loc)) => Id::Source(file, loc.ident, loc.ordinal),
            None => Id::Name(record.name.clone()),
        });
    }
    Ok(located)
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

impl Applied {
    fn id(&self) -> Id {
        Id::Source(self.key.0.clone(), self.key.1.clone(), self.key.2)
    }
}

fn clauses(record: &Record) -> Clauses {
    Clauses {
        requires: record.requires.clone(),
        ensures: record.ensures.clone(),
        returns: record.returns.clone(),
        ret_name: record.ret_name.clone(),
        requires_in_fn: record.trait_requires_fn.is_some(),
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

/// The struct that `helper` belongs to, among those of its file.
fn locate_struct<'a>(helper: &HelperRecord, structs: &'a [StructLoc]) -> Option<&'a StructLoc> {
    let ident = helper.typ.rsplit("::").next()?;
    let named: Vec<&StructLoc> = structs.iter().filter(|s| s.ident == ident).collect();
    let line = helper.type_line.map(|l| l as usize);
    named
        .iter()
        .find(|s| line.is_some_and(|line| s.first_line <= line && line <= s.last_line))
        .or(if named.len() == 1 { named.first() } else { None })
        .copied()
}

/// Write the specifications of `records` into their files, and the spec functions they call
/// into the files of the structs those belong to. Returns each record's function key, or an
/// error message for a function that could not be written.
fn apply(records: &[&Record]) -> Result<Vec<Result<(PathBuf, String, usize), String>>, String> {
    let mut failed: Vec<Option<String>> = vec![None; records.len()];
    let mut texts: HashMap<PathBuf, String> = HashMap::new();
    let mut load = |file: &PathBuf| -> Result<(), String> {
        if !texts.contains_key(file) {
            texts.insert(file.clone(), read(file)?);
        }
        Ok(())
    };
    for (i, record) in records.iter().enumerate() {
        match &record.file {
            Some(file) => load(&PathBuf::from(file))?,
            None => failed[i] = Some("the function's source file is unknown".to_string()),
        }
        for helper in record.helpers.iter() {
            match &helper.type_file {
                Some(file) => load(&PathBuf::from(file))?,
                None => failed[i] = Some(format!("the source file of {} is unknown", helper.typ)),
            }
        }
    }

    // The spec functions to add, by file and struct.
    let mut insertions: HashMap<PathBuf, Vec<(usize, String)>> = HashMap::new();
    let mut files: Vec<&PathBuf> = texts.keys().collect();
    files.sort();
    for file in files.iter() {
        let text = &texts[*file];
        let structs = source_edit::structs(text)?;
        // per struct (by its first line): the helpers, and the records that need them
        let mut wanted: HashMap<usize, (Vec<Helper>, Vec<usize>)> = HashMap::new();
        for (i, record) in records.iter().enumerate() {
            for helper in record.helpers.iter() {
                if helper.type_file.as_ref().map(PathBuf::from).as_ref() != Some(*file) {
                    continue;
                }
                match locate_struct(helper, &structs) {
                    Some(loc) => {
                        let entry = wanted.entry(loc.first_line).or_default();
                        entry.0.push(Helper {
                            variant: helper.variant.clone(),
                            field: helper.field.clone(),
                            reference: helper.reference.as_deref().map(|r| r == "final"),
                            open: helper.open.clone(),
                            name: helper.name.clone(),
                        });
                        entry.1.push(i);
                    }
                    None => {
                        failed[i] = Some(format!(
                            "could not find the struct {} in its source file",
                            helper.typ
                        ))
                    }
                }
            }
        }
        for loc in structs.iter() {
            let Some((helpers, users)) = wanted.get(&loc.first_line) else {
                continue;
            };
            match source_edit::helpers_insertion(text, loc, helpers) {
                Ok(Some(insertion)) => {
                    insertions.entry((*file).clone()).or_default().push(insertion)
                }
                Ok(None) => {}
                Err(message) => {
                    for i in users {
                        failed[*i] = Some(message.clone());
                    }
                }
            }
        }
    }

    let mut results: Vec<Result<(PathBuf, String, usize), String>> = Vec::new();
    let mut edits: HashMap<PathBuf, Vec<(FnLoc, Clauses)>> = HashMap::new();
    for (i, record) in records.iter().enumerate() {
        if let Some(message) = &failed[i] {
            results.push(Err(message.clone()));
            continue;
        }
        let file = PathBuf::from(record.file.as_ref().expect("checked above"));
        let functions = source_edit::functions(&texts[&file])?;
        match locate(record, &functions) {
            Some(loc) if record.requires_fn.is_some() && !loc.has_requires_fn() => results
                .push(Err("could not write the precondition of the trait method implementation"
                    .to_string())),
            Some(loc) => {
                results.push(Ok((file.clone(), loc.ident.clone(), loc.ordinal)));
                edits.entry(file).or_default().push((loc, clauses(record)));
            }
            None => results.push(Err("could not find the function in its source file".to_string())),
        }
    }
    for file in files {
        let no_edits = Vec::new();
        let no_insertions = Vec::new();
        let new_text = source_edit::insert_clauses_and_text(
            &texts[file],
            edits.get(file).unwrap_or(&no_edits),
            insertions.get(file).unwrap_or(&no_insertions),
        );
        if new_text != texts[file] {
            write(file, &new_text)?;
        }
    }
    Ok(results)
}

/// Say `false` in the spec function that gives the precondition of each of `records`, which
/// are methods of trait implementations (see `source_edit::unknown_requires`). Returns
/// those it is said for, and the earlier contents of the files that changed.
fn write_unknown_requires(
    records: &[&Record],
) -> Result<(HashSet<Id>, HashMap<PathBuf, String>), String> {
    let mut by_file: HashMap<PathBuf, Vec<&Record>> = HashMap::new();
    for record in records {
        if let Some(file) = &record.file {
            by_file.entry(PathBuf::from(file)).or_default().push(record);
        }
    }
    let mut ids: HashSet<Id> = HashSet::new();
    let mut old_contents: HashMap<PathBuf, String> = HashMap::new();
    for (file, records) in by_file {
        let text = read(&file)?;
        let functions = source_edit::functions(&text)?;
        let mut methods: Vec<FnLoc> = Vec::new();
        for record in records {
            if let Some(loc) = locate(record, &functions).filter(|loc| loc.has_requires_fn()) {
                ids.insert(Id::Source(file.clone(), loc.ident.clone(), loc.ordinal));
                methods.push(loc);
            }
        }
        let new_text = source_edit::unknown_requires(&text, &methods);
        if new_text != text {
            write(&file, &new_text)?;
            old_contents.insert(file, text);
        }
    }
    Ok((ids, old_contents))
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
    let mut not_written: HashMap<Id, String> = HashMap::new();
    let mut rounds = 0;
    // What the last round wrote, for undoing part of it: the files' earlier contents and the
    // functions written.
    let mut last_round: Option<(HashMap<PathBuf, String>, Vec<Id>)> = None;

    // Before anything is inferred, each method of the crate's traits gets a precondition that
    // each implementation states (see `source_edit::add_trait_requires`). The files' earlier
    // contents are kept until Verus has accepted the change.
    let mut traits_done = false;
    let mut before_traits: Option<HashMap<PathBuf, String>> = None;

    let mut final_run = loop {
        let run = verus::run_verus(&config.verus, &config.file, &config.verus_args)?;
        if !traits_done {
            traits_done = true;
            let mut files: Vec<PathBuf> =
                run.records.iter().filter_map(|r| r.file.as_ref().map(PathBuf::from)).collect();
            files.push(config.file.clone());
            files.sort();
            files.dedup();
            let mut old_contents: HashMap<PathBuf, String> = HashMap::new();
            for file in files {
                let text = read(&file)?;
                let new_text = source_edit::add_trait_requires(&text)?;
                if new_text != text {
                    write(&file, &new_text)?;
                    old_contents.insert(file, text);
                }
            }
            if !old_contents.is_empty() {
                before_traits = Some(old_contents);
                continue;
            }
        }
        if let Some(old_contents) = before_traits.take() {
            if !run.completed {
                for (file, text) in old_contents.iter() {
                    write(file, text)?;
                }
                continue;
            }
        }
        let pending: Vec<usize> =
            (0..applied.len()).filter(|i| applied[*i].check.is_none()).collect();
        let pending_keys: Vec<_> = pending.iter().map(|i| applied[*i].key.clone()).collect();
        let mut errors = errors_by_function(&run, &pending_keys)?;

        if !run.completed {
            // Verus stopped before verifying. Take the specifications it objects to back
            // out of the source and try again; they are written back at the end.
            let Some((old_contents, written)) = &last_round else {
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
                .filter(|a| written.contains(&a.id()) && !a.held_back)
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
        // wrote one (possibly with no clauses) that is still in the source. Of several
        // functions with the callee's name, each must have one.
        let located = locate_all(&run.records)?;
        let written: HashSet<Id> =
            applied.iter().filter(|a| !a.held_back).map(|a| a.id()).collect();
        let tried: HashSet<Id> = applied.iter().map(|a| a.id()).collect();
        let mut named: HashMap<&str, Vec<&Id>> = HashMap::new();
        for (record, id) in run.records.iter().zip(located.iter()) {
            named.entry(record.name.as_str()).or_default().push(id);
        }
        let is_written = |name: &str| {
            named.get(name).is_some_and(|ids| ids.iter().all(|id| written.contains(*id)))
        };
        let ready: Vec<(&Record, &Id)> = run
            .records
            .iter()
            .zip(located.iter())
            .filter(|(r, id)| {
                r.status == "inferred"
                    && !tried.contains(*id)
                    && !not_written.contains_key(*id)
                    && r.callees
                        .iter()
                        .all(|c| c.has_requires || c.has_ensures || is_written(&c.name))
            })
            .collect();
        if ready.is_empty() {
            break run;
        }
        // Verus reports modules in no fixed order; the edits are made in source order.
        let mut ready = ready;
        ready.sort_by_key(|(r, _)| (r.file.clone(), r.line, r.name.clone()));
        let (ready, ids): (Vec<&Record>, Vec<&Id>) = ready.into_iter().unzip();

        rounds += 1;
        let mut old_contents: HashMap<PathBuf, String> = HashMap::new();
        for record in ready.iter() {
            let helper_files = record.helpers.iter().filter_map(|h| h.type_file.as_ref());
            for file in record.file.iter().chain(helper_files) {
                let file = PathBuf::from(file);
                if !old_contents.contains_key(&file) {
                    old_contents.insert(file.clone(), read(&file)?);
                }
            }
        }
        let keys = apply(&ready)?;
        let mut written = Vec::new();
        for ((record, id), key) in ready.iter().zip(ids).zip(keys) {
            match key {
                Ok(key) => {
                    written.push(id.clone());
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
                    not_written.insert(id.clone(), message);
                }
            }
        }
        last_round = Some((old_contents, written));
    };

    // A method of a trait implementation that got no specification has a precondition that
    // is not known. Its spec function for it says `false`, where the trait's says `true`.
    let mut located = locate_all(&final_run.records)?;
    let tried: HashSet<Id> = applied.iter().map(|a| a.id()).collect();
    let unknown: Vec<&Record> = final_run
        .records
        .iter()
        .zip(located.iter())
        .filter(|(r, _)| r.trait_requires_fn.is_some() && r.status != "skipped")
        .filter(|(_, id)| !tried.contains(*id))
        .map(|(r, _)| r)
        .collect();
    let (unknown_requires, old_contents) = write_unknown_requires(&unknown)?;
    if !old_contents.is_empty() {
        let run = verus::run_verus(&config.verus, &config.file, &config.verus_args)?;
        if run.completed {
            // A function that was verified can call such a method.
            let verified: Vec<usize> = (0..applied.len())
                .filter(|i| applied[*i].check == Some(Check::Verified) && !applied[*i].held_back)
                .collect();
            let keys: Vec<_> = verified.iter().map(|i| applied[*i].key.clone()).collect();
            let mut errors = errors_by_function(&run, &keys)?;
            for i in verified {
                if let Some(messages) = errors.remove(&applied[i].key) {
                    applied[i].check = Some(Check::Failed);
                    applied[i].errors = messages;
                }
            }
            final_run = run;
            located = locate_all(&final_run.records)?;
        } else {
            for (file, text) in old_contents.iter() {
                write(file, text)?;
            }
        }
    }
    let unknown_requires = |record: &Record, id: &Id| {
        record.trait_requires_fn.clone().filter(|_| unknown_requires.contains(id))
    };

    // Write back the specifications that were held out of the source. Their functions are
    // unspecified in the final run, which gives their current positions.
    let held_back: Vec<Record> = applied
        .iter()
        .filter(|a| a.held_back)
        .filter_map(|a| {
            let current = located.iter().position(|id| *id == a.id())?;
            let current = &final_run.records[current];
            Some(Record { file: current.file.clone(), line: current.line, ..a.record.clone() })
        })
        .collect();
    apply(&held_back.iter().collect::<Vec<_>>())?;

    let written: HashSet<Id> = applied.iter().filter(|a| !a.held_back).map(|a| a.id()).collect();
    let mut named: HashMap<&str, Vec<&Id>> = HashMap::new();
    for (record, id) in final_run.records.iter().zip(located.iter()) {
        named.entry(record.name.as_str()).or_default().push(id);
    }
    let is_written =
        |name: &str| named.get(name).is_some_and(|ids| ids.iter().all(|id| written.contains(*id)));
    let mut functions: Vec<FunctionReport> = Vec::new();
    for (record, id) in final_run.records.iter().zip(located.iter()) {
        let mut report = FunctionReport {
            name: record.name.clone(),
            file: record.file.clone(),
            status: Status::AlreadySpecified,
            round: None,
            requires: Vec::new(),
            requires_fn: None,
            unknown_requires_fn: None,
            ensures: Vec::new(),
            returns: None,
            check: None,
            errors: Vec::new(),
            reason: None,
            blocked_on: Vec::new(),
        };
        if let Some(a) = applied.iter().find(|a| a.id() == *id) {
            report.status = Status::Applied;
            report.round = Some(a.round);
            report.requires = a.record.requires.clone();
            report.requires_fn = a.record.requires_fn.clone();
            report.ensures = a.record.ensures.clone();
            report.returns = a.record.returns.clone();
            report.check = a.check.clone();
            report.errors = a.errors.clone();
        } else if let Some(message) = not_written.get(id) {
            report.status = Status::Unsupported;
            report.reason = Some(message.clone());
            report.unknown_requires_fn = unknown_requires(record, id);
        } else if record.status == "unsupported" {
            report.status = Status::Unsupported;
            report.reason = record.reason.clone();
            report.unknown_requires_fn = unknown_requires(record, id);
        } else if record.status == "inferred" {
            report.status = Status::Blocked;
            report.unknown_requires_fn = unknown_requires(record, id);
            report.blocked_on = record
                .callees
                .iter()
                .filter(|c| !(c.has_requires || c.has_ensures || is_written(&c.name)))
                .map(|c| c.name.clone())
                .collect();
        }
        functions.push(report);
    }
    Ok(Report { rounds, functions })
}

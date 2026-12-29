//! What Verus knows about every function of the crate that it verifies and of the crates that
//! this crate imports, kept in a table keyed by the function's VIR path.
//!
//! The VIR that a crate exports has only the functions that other crates can name (a private
//! function is dropped) and has no bodies for most of them. A check on the code of a function
//! that is not in the importing crate (rustc's mono item collector lists the instances of
//! imported generic functions) needs the facts of every function, private ones too, and also of
//! the crates that the imported crates imported: a third crate that imports only the middle
//! library still runs code of the bottom library. The table is therefore computed from the full
//! VIR of the crate and exported with it, together with the tables of the crates it imported,
//! except for the facts of vstd, which a crate that imports vstd reads from vstd's own export
//! (8,000 entries, over 1 MB) and a crate that does not import it has as unknown.
//!
//! Every entry also says which checks ran on its crate when that crate was built (`ChecksRun`):
//! a function of a crate built with `--no-lifetime`, `--no-check-drops`, `--no-verify` (or a
//! part of the crate only) `--no-erasure-check`, `--no-trait-conflicts` or `--ignore-unexpected-smt` has not passed that check, and a check on an
//! importing crate must treat it as unchecked. A closure or coroutine has the facts of its
//! enclosing function except for `no_unwind` and `atomic` (`FunFacts::of_closure`). `no_unwind
//! when e` is exported without its condition: treat it as may unwind unless it can be evaluated.
//!
//! `--no-cheating` is not recorded: it only adds checks (it rejects trusted code), so a crate
//! built without it has not passed fewer checks than the facts claim; the facts say what was
//! verified, and trusted code shows as `external_body` or `assume_specification`.
//!
//! The export is written only by a run that succeeds (a run that fails removes the file it
//! wrote), so the facts describe a build that passed the checks that ran.
//!
//! Two things a check must assume. The list of instances that a downstream crate gets for an
//! imported crate depends on how that crate was built: after a code-generating build the
//! non-generic functions of the imported crate are not instances (it has the code), after an
//! rmeta-only build they are, so a check must treat the list as the generic instances at least.
//! And when two builds of one crate are imported (for example `a` directly and through `b`),
//! `add_imported` keeps the facts of the first one it sees: a check must not assume that
//! they come from any particular build, only from one of them, so the checks that ran may differ
//! from the other build's.
//!
//! A function that the table has no entry for is unknown to Verus (a std function, a
//! `#[verifier::external]` function, a function of a crate that Verus did not build). A check
//! must assume the worst for it: not verified, may unwind, not atomic, may open invariants.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use vir::ast::{ExprX, FunctionKind, Krate, Mode, Path, UnwindSpec};

/// The version of the exported table; a crate exported with another version is rejected
pub(crate) const FUN_FACTS_VERSION: u32 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum NoUnwindFact {
    /// the function may unwind
    MayUnwind,
    /// `no_unwind`
    NoUnwind,
    /// `no_unwind when e`
    NoUnwindWhen,
}

/// Which checks ran on the crate that a function belongs to, when that crate was built
/// (`--export` writes the facts of the crate as they are then). A function of a crate where a
/// check did not run has not passed that check, whatever else its facts say: an importing crate
/// must not rely on it (the lifetime checks: `Class::NoLifetimeChecks` in `reach.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct ChecksRun {
    /// the lifetime checks (`--no-lifetime` skips them)
    pub(crate) lifetime: bool,
    /// the check of implicit drops (`--no-check-drops` and `--no-lifetime` skip it)
    pub(crate) drops: bool,
    /// the verification of function bodies (`--no-verify` skips it, and so do the options that
    /// select a part of the crate: `--verify-function`, `--verify-module`, `--verify-only-module`,
    /// `--verify-root`)
    pub(crate) verify: bool,
    /// the check that erasing the ghost code leaves a program that Rust accepts
    /// (`--no-erasure-check` skips it)
    pub(crate) erasure: bool,
    /// the check for conflicting trait implementations (`--no-trait-conflicts` skips it)
    pub(crate) trait_conflicts: bool,
    /// verification treats an unexpected answer of the SMT solver as an error
    /// (`--ignore-unexpected-smt` accepts it)
    pub(crate) smt_answers: bool,
}

impl ChecksRun {
    pub(crate) fn of_args(args: &crate::config::ArgsX) -> ChecksRun {
        ChecksRun {
            lifetime: !args.no_lifetime,
            drops: args.check_drops && !args.no_lifetime,
            verify: !args.no_verify
                && args.verify_function.is_none()
                && args.verify_module.is_empty()
                && args.verify_only_module.is_empty()
                && !args.verify_root,
            erasure: !args.no_erasure_check,
            trait_conflicts: !args.no_trait_conflicts,
            smt_answers: !args.ignore_unexpected_smt,
        }
    }

    /// The checks that did not run, by name
    pub(crate) fn skipped(&self) -> Vec<&'static str> {
        let mut v = vec![];
        if !self.lifetime {
            v.push("lifetime");
        }
        if !self.drops {
            v.push("drops");
        }
        if !self.verify {
            v.push("verify");
        }
        if !self.erasure {
            v.push("erasure");
        }
        if !self.trait_conflicts {
            v.push("trait-conflicts");
        }
        if !self.smt_answers {
            v.push("smt-answers");
        }
        v
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct FunFacts {
    /// the checks that ran on the function's crate
    pub(crate) checks: ChecksRun,
    /// an executable function (spec and proof functions do not run)
    pub(crate) exec: bool,
    pub(crate) external_body: bool,
    /// the function is the subject of an `assume_specification` (or `external_fn_specification`)
    pub(crate) assume_specification: bool,
    /// the VIR has a body (before the export drops it)
    pub(crate) has_body: bool,
    pub(crate) no_unwind: NoUnwindFact,
    pub(crate) atomic: bool,
    /// the body has an invariant block (`open_atomic_invariant!` or `open_local_invariant!`)
    pub(crate) has_invariant_block: bool,
    /// for a method of a trait impl, the trait method that it implements
    pub(crate) trait_method: Option<Path>,
    /// The check of the body against rust-lang/rust#84366 could not examine all of it (a coercion
    /// to a `dyn` type whose impl it did not find; see `rustc_implied_bounds`), so the function
    /// counts as one whose body Verus does not check. Known only after the lifetime checks
    /// (`FunFactsTable::mark_incomplete`).
    pub(crate) incomplete_check: bool,
}

impl FunFacts {
    /// The facts as one line of `--log mono-items`
    pub(crate) fn describe(&self) -> String {
        let mut v: Vec<String> = vec![];
        v.push(if self.exec { "exec" } else { "ghost" }.to_string());
        if self.verified_exec() {
            v.push("verified".to_string());
        }
        if self.external_body {
            v.push("external_body".to_string());
        }
        if self.assume_specification {
            v.push("assume_specification".to_string());
        }
        match self.no_unwind {
            NoUnwindFact::MayUnwind => {}
            NoUnwindFact::NoUnwind => v.push("no_unwind".to_string()),
            NoUnwindFact::NoUnwindWhen => v.push("no_unwind_when".to_string()),
        }
        if self.atomic {
            v.push("atomic".to_string());
        }
        if self.has_invariant_block {
            v.push("invariant_block".to_string());
        }
        if let Some(m) = &self.trait_method {
            v.push(format!("implements={}", vir::ast_util::path_as_friendly_rust_name(m)));
        }
        if self.incomplete_check {
            v.push("incomplete_check".to_string());
        }
        let skipped = self.checks.skipped();
        if !skipped.is_empty() {
            v.push(format!("unchecked={}", skipped.join(",")));
        }
        format!("[{}]", v.join(" "))
    }

    /// The facts of a closure or coroutine (an `async` block) inside this function. Verus verifies
    /// its body as part of the enclosing function, so `exec`, `has_body` and the others that
    /// describe the body carry over (`has_invariant_block` covers the closure's body too: it can
    /// only say too much). `no_unwind` and `atomic` are about the function's own contract: Verus
    /// does not check a closure's body against them (`mk() no_unwind` can return a closure that
    /// panics) and has no such contract for a closure, so a closure may unwind and is not
    /// atomic. A closure implements no trait method of its own.
    pub(crate) fn of_closure(&self) -> FunFacts {
        FunFacts {
            no_unwind: NoUnwindFact::MayUnwind,
            atomic: false,
            trait_method: None,
            ..self.clone()
        }
    }

    /// An executable function whose body Verus verifies
    pub(crate) fn verified_exec(&self) -> bool {
        self.exec && self.has_body && !self.external_body && !self.assume_specification
    }
}

/// The table: function path to facts
#[derive(Clone, Debug, Default)]
pub(crate) struct FunFactsTable {
    funs: HashMap<Path, FunFacts>,
}

/// A table as it is exported (the function order is fixed, so the same crate exports the same
/// bytes)
#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct ExportedFunFacts {
    version: u32,
    funs: Vec<(Path, FunFacts)>,
}

fn has_invariant_block(f: &vir::ast::Function) -> bool {
    let Some(body) = f.x.body.as_ref() else { return false };
    vir::ast_visitor::expr_visitor_check(body, &mut |_, e| {
        if matches!(&e.x, ExprX::OpenInvariant(..)) { Err(()) } else { Ok(()) }
    })
    .is_err()
}

impl FunFactsTable {
    /// The facts of a function, or `None` if it is unknown (see the module comment)
    pub(crate) fn get(&self, path: &Path) -> Option<&FunFacts> {
        self.funs.get(path)
    }

    pub(crate) fn len(&self) -> usize {
        self.funs.len()
    }

    /// The facts of the functions of `krate` (the full VIR of the crate, before the export prunes
    /// it)
    pub(crate) fn of_krate(krate: &Krate, checks: ChecksRun) -> FunFactsTable {
        let mut funs = HashMap::new();
        for f in krate.functions.iter() {
            let trait_method = match &f.x.kind {
                FunctionKind::TraitMethodImpl { method, .. }
                | FunctionKind::ForeignTraitMethodImpl { method, .. } => Some(method.path.clone()),
                _ => None,
            };
            let facts = FunFacts {
                checks,
                exec: f.x.mode == Mode::Exec,
                external_body: f.x.attrs.is_external_body,
                assume_specification: f.x.proxy.is_some(),
                has_body: f.x.body.is_some(),
                no_unwind: match &f.x.unwind_spec {
                    Some(UnwindSpec::NoUnwind) => NoUnwindFact::NoUnwind,
                    Some(UnwindSpec::NoUnwindWhen(_)) => NoUnwindFact::NoUnwindWhen,
                    Some(UnwindSpec::MayUnwind) | None => NoUnwindFact::MayUnwind,
                },
                atomic: f.x.attrs.atomic,
                has_invariant_block: has_invariant_block(f),
                trait_method,
                incomplete_check: false,
            };
            funs.insert(f.x.name.path.clone(), facts);
        }
        FunFactsTable { funs }
    }

    /// Adds the facts of an imported crate (its own and those of the crates that it imported).
    /// A path that is already in the table keeps its facts: every crate exports the facts of
    /// its own functions, so a path comes from one source unless a library was built twice.
    pub(crate) fn add_imported(&mut self, imported: &ExportedFunFacts) {
        for (path, facts) in imported.funs.iter() {
            self.funs.entry(path.clone()).or_insert_with(|| facts.clone());
        }
    }

    /// Records that the check against rust-lang/rust#84366 was incomplete for the functions at
    /// `paths` (a path that has no facts is ignored)
    pub(crate) fn mark_incomplete(&mut self, paths: &std::collections::HashSet<Path>) {
        for p in paths {
            if let Some(f) = self.funs.get_mut(p) {
                f.incomplete_check = true;
            }
        }
    }

    /// A method of a trait impl has the `no_unwind` and `atomic` of the trait method (Verus
    /// accepts neither on the impl method: it can only inherit them). Takes them into the
    /// method's facts, if the trait method's facts are in the table; if they are not, the impl
    /// method keeps the weakest facts (may unwind, not atomic).
    pub(crate) fn inherit_from_trait_methods(&mut self) {
        let inherited: Vec<(Path, NoUnwindFact, bool)> = self
            .funs
            .iter()
            .filter_map(|(p, f)| {
                let t = self.funs.get(f.trait_method.as_ref()?)?;
                Some((p.clone(), t.no_unwind, t.atomic))
            })
            .collect();
        for (p, no_unwind, atomic) in inherited {
            let f = self.funs.get_mut(&p).expect("path from the table");
            if f.no_unwind == NoUnwindFact::MayUnwind {
                f.no_unwind = no_unwind;
            }
            f.atomic |= atomic;
        }
    }

    /// The table as it is exported; the facts of vstd are left out unless `include_vstd`
    /// (the crate being exported is vstd)
    pub(crate) fn to_exported(&self, include_vstd: bool) -> ExportedFunFacts {
        let mut funs: Vec<(Path, FunFacts)> = self
            .funs
            .iter()
            .filter(|(p, _)| include_vstd || p.krate != vir::ast::CrateId::Vstd)
            .map(|(p, f)| (p.clone(), f.clone()))
            .collect();
        funs.sort_by_cached_key(|(p, _)| format!("{p:?}"));
        ExportedFunFacts { version: FUN_FACTS_VERSION, funs }
    }
}

impl ExportedFunFacts {
    pub(crate) fn version(&self) -> u32 {
        self.version
    }
}

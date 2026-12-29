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
//! For the drop check (`mir_drops`) the table also has the source spans of each function's
//! invariant blocks (the compiled MIR that an importing crate reads has no markers for them) and
//! the `Drop` impls of the crate that Verus does not know.
//! The drop check of the crate adds what it found about calls through `dyn` values
//! (`DynFacts`) to the export after it has run. A crate built with `--no-check-drops` and
//! exported runs the check as well and adds its findings instead (`RecordedFinding`): they are not
//! errors there, a crate that imports it and runs the drop check reports them, and a crate built
//! with `--no-check-drops` that exports passes them on.
//!
//! A function that the table has no entry for is unknown to Verus (a std function, a
//! `#[verifier::external]` function, a function of a crate that Verus did not build). A check
//! must assume the worst for it: not verified, may unwind, not atomic, may open invariants.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use vir::ast::{ExprX, FunctionKind, Krate, Mode, Path, UnwindSpec};

/// The version of the exported table; a crate exported with another version is rejected
pub(crate) const FUN_FACTS_VERSION: u32 = 7;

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
/// must treat it as unchecked.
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

/// The body of an invariant block in the source: the file, and the byte range in it (the start
/// of the file is 0)
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct InvariantBlock {
    pub(crate) file: String,
    pub(crate) lo: u32,
    pub(crate) hi: u32,
    /// `open_atomic_invariant!`
    pub(crate) atomic: bool,
}

/// A vtable method of a crate that, if code of another crate that relies on no unwinding calls it
/// through a `dyn` value, breaks what Verus assumes. Recorded for the instances of trait methods
/// that the crate lists, keyed by the trait method.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct VtableProblem {
    pub(crate) trait_method: Path,
    /// the instance of the impl method, as text
    pub(crate) instance: String,
    /// what is wrong with it
    pub(crate) problem: String,
    /// the problem is one only where atomicity is relied on (a `Drop` impl that runs)
    pub(crate) atomic_only: bool,
}

/// A problem that the drop check (on the instances, and of the bodies) of a crate found in its
/// own code when the crate was built with `--no-check-drops` and exported: the build accepts it, and a crate that imports this one and
/// runs the drop check reports it
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct RecordedFinding {
    /// the crate that found it
    pub(crate) krate: String,
    /// the function with the problem: an instance (the check on the instances), or the verified
    /// function whose body has it (the check of the bodies)
    pub(crate) function: String,
    /// where Verus relies on no unwinding or on atomicity in it (for example "an invariant block")
    pub(crate) context: String,
    /// what is wrong
    pub(crate) reason: String,
    /// the source location, as text
    pub(crate) location: String,
}

/// What the drop check of a crate says about calls through `dyn` values across crates
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct DynFacts {
    /// the check ran on this crate and on every crate that it imported, so the two lists below
    /// are complete. If not, a call through a `dyn` value where Verus relies on no unwinding
    /// cannot be accepted: a vtable of the crate where the check did not run is unknown.
    pub(crate) complete: bool,
    /// trait methods whose vtables in this crate (or in a crate that it imported) are not known
    /// although the check ran: the check could not read a constant that may hold a `dyn` value of
    /// the trait (or code that lies behind its limit, which counts for every trait method and
    /// makes `complete` false). A call of such a method through a `dyn` value where Verus relies
    /// on no unwinding cannot be accepted, as where `complete` is false.
    pub(crate) unknown: Vec<Path>,
    pub(crate) problems: Vec<VtableProblem>,
    /// trait methods that the crate calls through a `dyn` value where Verus relies on no
    /// unwinding (second: in an atomic context): a crate that makes a vtable with such a method
    /// must check the impl method
    pub(crate) relied: Vec<(Path, bool)>,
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
    /// the source spans of the bodies of the invariant blocks, to find which terminators of the
    /// function's compiled MIR are inside a block (the compiled code has no markers). `None` if
    /// a span could not be recorded: the whole body then counts as inside a block.
    pub(crate) invariant_blocks: Option<Vec<InvariantBlock>>,
    /// for a method of a trait impl, the trait method that it implements
    pub(crate) trait_method: Option<Path>,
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
            if self.invariant_blocks.is_none() {
                v.push("invariant_block_spans_unknown".to_string());
            }
        }
        if let Some(m) = &self.trait_method {
            v.push(format!("implements={}", vir::ast_util::path_as_friendly_rust_name(m)));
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
    /// the facts of the imported crates about calls through `dyn` values
    dyn_facts: DynFacts,
    /// the `Drop::drop` methods of impls that Verus does not know (not verified, and with no
    /// specification), in the imported crates that Verus built: these impls may unwind
    unverified_drops: HashSet<Path>,
    /// the problems that the imported crates recorded (see `RecordedFinding`)
    recorded: Vec<RecordedFinding>,
}

/// A table as it is exported (the function order is fixed, so the same crate exports the same
/// bytes)
#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct ExportedFunFacts {
    version: u32,
    funs: Vec<(Path, FunFacts)>,
    pub(crate) dyn_facts: DynFacts,
    unverified_drops: Vec<Path>,
    pub(crate) recorded: Vec<RecordedFinding>,
}

/// The invariant blocks of a function: whether there are any, and their spans (`None` if one of
/// them has no span that can be recorded)
fn invariant_blocks(
    f: &vir::ast::Function,
    block_span: &dyn Fn(&vir::messages::Span) -> Option<(String, u32, u32)>,
) -> (bool, Option<Vec<InvariantBlock>>) {
    let Some(body) = f.x.body.as_ref() else { return (false, Some(vec![])) };
    let mut blocks = Some(vec![]);
    let mut any = false;
    let _ = vir::ast_visitor::expr_visitor_check::<(), _>(body, &mut |_, e| {
        if let ExprX::OpenInvariant(_, _, _, b, atomicity) = &e.x {
            any = true;
            match (block_span(&b.span), blocks.as_mut()) {
                (Some((file, lo, hi)), Some(v)) => v.push(InvariantBlock {
                    file,
                    lo,
                    hi,
                    atomic: matches!(atomicity, vir::ast::InvAtomicity::Atomic),
                }),
                _ => blocks = None,
            }
        }
        Ok(())
    });
    (any, blocks)
}

impl FunFactsTable {
    /// The facts of a function, or `None` if it is unknown (see the module comment)
    pub(crate) fn get(&self, path: &Path) -> Option<&FunFacts> {
        self.funs.get(path)
    }

    /// Records the `Drop::drop` methods of this crate's impls that Verus does not know
    pub(crate) fn add_unverified_drops(&mut self, drops: Vec<Path>) {
        self.unverified_drops.extend(drops);
    }

    /// Whether `drop` is the `Drop::drop` of an impl that a crate built by Verus has and that
    /// Verus does not know (not verified, and with no specification)
    pub(crate) fn is_unverified_drop(&self, drop: &Path) -> bool {
        self.unverified_drops.contains(drop)
    }

    /// What the imported crates say about calls through `dyn` values (the drop check of this
    /// crate has not run yet: it is not complete)
    pub(crate) fn dyn_facts(&self) -> &DynFacts {
        &self.dyn_facts
    }

    /// The problems that the imported crates (and the crates that they imported) recorded
    pub(crate) fn recorded(&self) -> &[RecordedFinding] {
        &self.recorded
    }

    pub(crate) fn len(&self) -> usize {
        self.funs.len()
    }

    /// The facts of the functions of `krate` (the full VIR of the crate, before the export prunes
    /// it)
    pub(crate) fn of_krate(
        krate: &Krate,
        checks: ChecksRun,
        block_span: &dyn Fn(&vir::messages::Span) -> Option<(String, u32, u32)>,
    ) -> FunFactsTable {
        let mut funs = HashMap::new();
        for f in krate.functions.iter() {
            let (has_invariant_block, invariant_blocks) = invariant_blocks(f, block_span);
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
                has_invariant_block,
                invariant_blocks,
                trait_method,
            };
            funs.insert(f.x.name.path.clone(), facts);
        }
        FunFactsTable {
            funs,
            dyn_facts: DynFacts { complete: true, ..Default::default() },
            unverified_drops: HashSet::new(),
            recorded: vec![],
        }
    }

    /// Adds the facts of an imported crate (its own and those of the crates that it imported).
    /// A path that is already in the table keeps its facts: every crate exports the facts of
    /// its own functions, so a path comes from one source unless a library was built twice.
    pub(crate) fn add_imported(&mut self, imported: &ExportedFunFacts) {
        for (path, facts) in imported.funs.iter() {
            self.funs.entry(path.clone()).or_insert_with(|| facts.clone());
        }
        self.unverified_drops.extend(imported.unverified_drops.iter().cloned());
        for r in imported.recorded.iter() {
            if !self.recorded.contains(r) {
                self.recorded.push(r.clone());
            }
        }
        let d = &imported.dyn_facts;
        self.dyn_facts.complete &= d.complete;
        for u in d.unknown.iter() {
            if !self.dyn_facts.unknown.contains(u) {
                self.dyn_facts.unknown.push(u.clone());
            }
        }
        for p in d.problems.iter() {
            if !self.dyn_facts.problems.contains(p) {
                self.dyn_facts.problems.push(p.clone());
            }
        }
        for r in d.relied.iter() {
            if !self.dyn_facts.relied.contains(r) {
                self.dyn_facts.relied.push(r.clone());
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
        // (the drop check of this crate adds to the dyn facts when it has run, see
        // `import_export::add_dyn_facts`; until then the export says that they are incomplete.
        // They are passed on whole, also those about vstd's traits: another crate may have made
        // the vtable)
        let mut dyn_facts = self.dyn_facts.clone();
        dyn_facts.complete = false;
        let mut funs: Vec<(Path, FunFacts)> = self
            .funs
            .iter()
            .filter(|(p, _)| include_vstd || p.krate != vir::ast::CrateId::Vstd)
            .map(|(p, f)| (p.clone(), f.clone()))
            .collect();
        funs.sort_by_cached_key(|(p, _)| format!("{p:?}"));
        let mut unverified_drops: Vec<Path> = self
            .unverified_drops
            .iter()
            .filter(|p| include_vstd || p.krate != vir::ast::CrateId::Vstd)
            .cloned()
            .collect();
        unverified_drops.sort_by_cached_key(|p| format!("{p:?}"));
        ExportedFunFacts {
            version: FUN_FACTS_VERSION,
            funs,
            dyn_facts,
            unverified_drops,
            recorded: self.recorded.clone(),
        }
    }
}

impl ExportedFunFacts {
    pub(crate) fn version(&self) -> u32 {
        self.version
    }
}

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Tests of the plumbing for checks on monomorphized instances (`--log mono-items`): the list of
// instances, the facts about their functions, the availability of their MIR. No check uses it.

/// Builds the crates in order, each importing the crates named in its dependency list (all
/// earlier ones if `None`), and returns the `--log mono-items` file of the last crate. The
/// earlier crates are compiled and exported. `externs` are libraries that Verus does not import,
/// for the last crate.
fn mono_items_log(
    name: &str,
    crates: Vec<(&str, Option<Vec<&str>>, String)>,
    options: &[&str],
    externs: Vec<(String, std::path::PathBuf)>,
) -> String {
    let dir = tempfile::TempDir::new().expect("temporary directory");
    let log_dir = dir.path().join("log");
    let log_dir_option = format!("--log-dir={}", log_dir.display());
    let n = crates.len();
    let mut built: Vec<(String, std::path::PathBuf, std::path::PathBuf)> = vec![];
    for (i, (crate_name, deps, code)) in crates.into_iter().enumerate() {
        let is_last = i + 1 == n;
        let entry = dir.path().join(format!("{crate_name}.rs"));
        std::fs::write(&entry, format!("{}{}\n{}", FEATURE_PRELUDE, USE_PRELUDE, code))
            .expect("write the crate");
        let crate_name_option = format!("--crate-name={crate_name}");
        // (an option written `@crate:option` applies to that crate only)
        let mut crate_options: Vec<&str> = options
            .iter()
            .filter_map(|o| match o.strip_prefix('@').and_then(|r| r.split_once(':')) {
                Some((only, opt)) => (only == crate_name).then_some(opt),
                None => Some(*o),
            })
            .collect();
        crate_options.push(&crate_name_option);
        if is_last {
            crate_options.push("--log-mono-items");
            crate_options.push(&log_dir_option);
        }
        let export = (!is_last).then(|| {
            (
                dir.path().join(format!("lib{crate_name}.rlib")),
                dir.path().join(format!("{crate_name}.vir")),
            )
        });
        let deps = match &deps {
            None => built.clone(),
            Some(names) => {
                built.iter().filter(|(d, _, _)| names.contains(&d.as_str())).cloned().collect()
            }
        };
        let crate_args = CrateArgs {
            deps,
            export: export.clone(),
            externs: if is_last { externs.clone() } else { vec![] },
        };
        let run =
            run_verus_with_crate_args(&crate_options, dir.path(), &entry, true, false, &crate_args);
        assert!(
            run.status.success(),
            "{}: crate {} failed:\n{}",
            name,
            crate_name,
            String::from_utf8_lossy(&run.stderr)
        );
        if let Some((rlib, vir)) = export {
            built.push((crate_name.to_string(), rlib, vir));
        }
    }
    std::fs::read_to_string(log_dir.join("crate.mono_items")).expect("the mono items log")
}

/// The block of the log that belongs to `instance` (from its `instance` line to the next one)
fn block<'a>(log: &'a str, instance: &str) -> &'a str {
    let head = format!("instance {}\n", instance);
    let start = log.find(&head).unwrap_or_else(|| panic!("no instance {} in:\n{}", instance, log));
    let rest = &log[start + 1..];
    let end = rest.find("\ninstance ").map(|e| e + 1).unwrap_or(rest.len());
    &log[start..start + 1 + end]
}

fn assert_has(log: &str, instance: &str, wanted: &[&str]) {
    let b = block(log, instance);
    for w in wanted {
        assert!(b.contains(w), "instance {} lacks `{}`:\n{}\nin the log:\n{}", instance, w, b, log);
    }
}

fn assert_no_instance(log: &str, instance: &str) {
    assert!(
        !log.contains(&format!("instance {}\n", instance)),
        "unexpected {} in:\n{}",
        instance,
        log
    );
}

#[test]
fn one_crate() {
    let log = mono_items_log(
        "one_crate",
        vec![(
            "lone",
            None,
            verus_code! {
                use vstd::prelude::*;
                pub fn id<T>(x: T) -> T { x }
                pub fn test() {
                    let a = id(3u8);
                    let b = id(true);
                }
            },
        )],
        &[],
        vec![],
    );
    assert_has(
        &log,
        "id::<u8>",
        &["from: collector", "facts: lone::id [exec verified]", "mir: available", "used by: test"],
    );
    assert_has(&log, "id::<bool>", &["facts: lone::id [exec verified]", "used by: test"]);
    assert_has(&log, "test", &["facts: lone::test [exec verified]"]);
    assert_no_instance(&log, "id::<char>");
}

#[test]
fn facts_of_a_function() {
    let log = mono_items_log(
        "facts_of_a_function",
        vec![(
            "facts",
            None,
            verus_code! {
                use vstd::prelude::*;
                use vstd::invariant::*;

                pub trait Tr { fn f(&self); }
                impl Tr for u8 { fn f(&self) {} }
                pub fn call<T: Tr>(x: &T) { x.f() }

                #[verifier::external_body]
                pub fn opaque<T>(x: T) {}

                #[verifier::atomic]
                #[verifier::external_body]
                pub fn atomic_op<T>(x: T)
                    opens_invariants none
                    no_unwind
                {
                }

                pub fn quiet<T>(x: T)
                    no_unwind
                {
                }

                pub struct P;
                impl InvariantPredicate<(), u8> for P {
                    closed spec fn inv(k: (), v: u8) -> bool { true }
                }

                pub fn with_block<A, B: InvariantPredicate<A, u8>>(
                    i: Tracked<AtomicInvariant<A, u8, B>>,
                ) {
                    open_atomic_invariant!(i.borrow() => inner => {
                        atomic_op(1u8);
                    });
                }

                pub fn test(i: Tracked<AtomicInvariant<(), u8, P>>) {
                    call(&3u8);
                    opaque(1u8);
                    quiet(1u8);
                    with_block(i);
                }
            },
        )],
        &[],
        vec![],
    );
    assert_has(&log, "opaque::<u8>", &["[exec external_body]"]);
    assert_has(&log, "atomic_op::<u8>", &["external_body no_unwind atomic]"]);
    assert_has(&log, "quiet::<u8>", &["[exec verified no_unwind]"]);
    assert_has(&log, "with_block::<(), P>", &["[exec verified invariant_block]"]);
    // a method of a trait impl records the trait method that it implements
    assert!(log.contains("implements=facts::Tr::f"), "no trait method in:\n{log}");
}

#[test]
fn callee_after_a_mutable_borrow_is_listed_when_optimizing() {
    // The verification pass initializes the ghost shadow of `s` with a call of
    // `erased_ghost_value`, whose body is `unimplemented!()`; with MIR inlining the code after it
    // would be unreachable and the callees after it would be missing from the list. Every
    // optimization level must list them.
    for level in ["-Copt-level=0", "-Copt-level=2", "-Copt-level=3"] {
        let log = mono_items_log(
            "callee_after_a_mutable_borrow_is_listed_when_optimizing",
            vec![(
                "mutb",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    #[inline(never)]
                    fn callee() {}
                    struct S { v: u8 }
                    impl S {
                        #[inline(never)]
                        fn new() -> S { S { v: 0 } }
                        #[inline(never)]
                        fn bump(&mut self) ensures final(self).v == 1 { self.v = 1; }
                        fn get(&self) -> (r: u8) ensures r == self.v { self.v }
                    }
                    pub fn run() {
                        let mut s = S::new();
                        s.bump();
                        let r = s.get();
                        assert(r == 1);
                        callee();
                    }
                },
            )],
            &[level],
            vec![],
        );
        for f in ["run", "S::new", "S::bump", "S::get", "callee"] {
            assert_has(&log, f, &["facts: mutb::"]);
        }
        assert!(log.contains("incomplete: no"), "{level}:\n{log}");
    }
}

#[test]
fn closure_has_no_unwind_contract_of_its_function() {
    // `mk` is `no_unwind` and returns a closure that panics: Verus does not check the closure's
    // body against `mk`'s contract, so the closure instance must not get `no_unwind`
    let log = mono_items_log(
        "closure_has_no_unwind_contract_of_its_function",
        vec![(
            "clo",
            None,
            verus_code! {
                use vstd::prelude::*;
                #[verifier::external_body]
                fn may_panic() { panic!() }
                fn mk() -> (r: impl Fn()) no_unwind { || may_panic() }
                #[verifier::external_body]
                fn run<F: Fn()>(f: F) { f() }
                pub fn test() { run(mk()); }
            },
        )],
        &[],
        vec![],
    );
    assert_has(&log, "mk", &["facts: clo::mk [exec verified no_unwind]"]);
    let b = block(&log, "mk::{closure#0}");
    assert!(b.contains("facts: clo::mk [exec verified] (closure)"), "{b}");
    assert!(!b.contains("no_unwind"), "{b}");
}

#[test]
fn external_function_with_a_spec_clause_that_moves() {
    // Verus's MIR of an external function has its spec clause: `x` is moved twice. The program
    // that is compiled has no clause, so the collector must not borrow check it. `ext` is
    // reached through `caller` (an exported external function), `ext_pub` is a root of the library
    let log = mono_items_log(
        "external_function_with_a_spec_clause_that_moves",
        vec![(
            "movex",
            None,
            verus_code! {
                use vstd::prelude::*;
                pub struct X { u: u64 }
                pub uninterp spec fn foo(x: X) -> bool;
                pub uninterp spec fn bar(x: X) -> bool;
                fn exec_foo(x: X) {}
                #[verifier::external]
                fn ext(x: X)
                    requires foo(x) && bar(x),
                {
                    exec_foo(x);
                }
                #[verifier::external]
                pub fn ext_pub(x: X)
                    requires foo(x) && bar(x),
                {
                    exec_foo(x);
                }
                #[verifier::external]
                pub fn caller() {
                    ext(X { u: 0 });
                }
            },
        )],
        &[],
        vec![],
    );
    assert_has(&log, "ext", &["facts: movex::ext unknown"]);
    assert_has(&log, "ext_pub", &["facts: movex::ext_pub unknown"]);
    assert_has(&log, "exec_foo", &["facts: movex::exec_foo [exec verified]"]);
}

#[test]
fn facts_say_which_checks_ran_on_the_crate() {
    // a library built without a check is imported as it was exported: its functions are listed
    // as unchecked, those of a library that was fully checked are not
    let lib = || {
        verus_code! {
            use vstd::prelude::*;
            pub fn id<T>(x: T) -> T { x }
        }
    };
    let log = mono_items_log(
        "facts_say_which_checks_ran_on_the_crate",
        vec![
            ("nolifetime", Some(vec![]), lib()),
            ("nodrops", Some(vec![]), lib()),
            ("checked", Some(vec![]), lib()),
            ("notc", Some(vec![]), lib()),
            ("smt", Some(vec![]), lib()),
            (
                "user",
                Some(vec!["nolifetime", "nodrops", "checked", "notc", "smt"]),
                verus_code! {
                    use vstd::prelude::*;
                    pub fn test() {
                        let x = nolifetime::id(1u8);
                        let y = nodrops::id(1u8);
                        let z = checked::id(1u8);
                        let u = notc::id(1u8);
                        let v = smt::id(1u8);
                    }
                },
            ),
        ],
        &[
            "@nolifetime:--no-lifetime",
            "@nodrops:--no-check-drops",
            "@notc:--no-trait-conflicts",
            "@smt:-V ignore-unexpected-smt",
        ],
        vec![],
    );
    assert_has(&log, "nolifetime::id::<u8>", &["[exec verified unchecked=lifetime,drops]"]);
    assert_has(&log, "nodrops::id::<u8>", &["[exec verified unchecked=drops]"]);
    assert_has(&log, "checked::id::<u8>", &["[exec verified]"]);
    assert_has(&log, "notc::id::<u8>", &["[exec verified unchecked=trait-conflicts]"]);
    assert_has(&log, "smt::id::<u8>", &["[exec verified unchecked=smt-answers]"]);
    assert_has(&log, "test", &["[exec verified]"]);
}

#[test]
fn failed_build_leaves_no_export() {
    // the export says the crate was verified: a build that fails verification must not leave one
    let dir = tempfile::TempDir::new().expect("temporary directory");
    let entry = dir.path().join("bad.rs");
    let code = verus_code! {
        use vstd::prelude::*;
        pub fn bad() ensures false { }
    };
    std::fs::write(&entry, format!("{}{}\n{}", FEATURE_PRELUDE, USE_PRELUDE, code))
        .expect("write the crate");
    let rlib = dir.path().join("libbad.rlib");
    let vir = dir.path().join("bad.vir");
    let crate_args = CrateArgs { deps: vec![], export: Some((rlib, vir.clone())), externs: vec![] };
    let run = run_verus_with_crate_args(
        &["--crate-name=bad"],
        dir.path(),
        &entry,
        true,
        false,
        &crate_args,
    );
    assert!(!run.status.success());
    assert!(!vir.exists(), "the failed build left {}", vir.display());
}

#[test]
fn callee_inlined_in_a_dependency_is_listed() {
    // At `-Copt-level=3` the dependency's optimized MIR (which the user crate reads) has `helper`
    // inlined into `generic`; `helper` is not a collector item, and is listed from the
    // `inlined` scope of `generic`'s MIR
    let log = mono_items_log(
        "callee_inlined_in_a_dependency_is_listed",
        vec![
            (
                "inl",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    #[inline(always)]
                    pub fn helper<T: Copy>(x: T) -> T { x }
                    pub fn generic<T: Copy>(x: T) -> T { helper(x) }
                },
            ),
            (
                "inluser",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    pub fn test() {
                        let a = inl::generic(3u8);
                    }
                },
            ),
        ],
        &["-Copt-level=3"],
        vec![],
    );
    assert_has(&log, "inl::generic::<u8>", &["from: collector", "used by: test"]);
    assert_has(
        &log,
        "inl::helper::<u8>",
        &[
            "from: inlined",
            "facts: inl::helper [exec verified]",
            "used by: inl::generic::<u8> (inlined call)",
        ],
    );
}

#[test]
fn instance_that_an_upstream_crate_exports_is_listed() {
    // rustc shares generic instances between crates at `-Copt-level=0` and `1`: `shared::g::<u8>`
    // is exported by `shared` (its `uses` instantiates it), and the collector of a user crate
    // would not list it. The verification pass does not share them.
    let log = mono_items_log(
        "instance_that_an_upstream_crate_exports_is_listed",
        vec![
            (
                "shared",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    pub fn g<T: Copy>(x: T) -> T { x }
                    pub fn uses() -> u8 { g(1u8) }
                },
            ),
            (
                "sharer",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    pub fn test() {
                        let a = shared::g(3u8);
                    }
                },
            ),
        ],
        &["-Copt-level=0"],
        vec![],
    );
    assert_has(&log, "shared::g::<u8>", &["facts: shared::g [exec verified]", "used by: test"]);
}

#[test]
fn impl_method_inherits_no_unwind_from_the_trait_method() {
    let log = mono_items_log(
        "impl_method_inherits_no_unwind_from_the_trait_method",
        vec![(
            "inh",
            None,
            verus_code! {
                use vstd::prelude::*;
                pub trait Tr {
                    fn quiet(&self) no_unwind;
                    fn loud(&self);
                }
                pub struct A;
                impl Tr for A {
                    fn quiet(&self) {}
                    fn loud(&self) {}
                }
                pub fn test() {
                    let a = A;
                    a.quiet();
                    a.loud();
                }
            },
        )],
        &[],
        vec![],
    );
    assert_has(&log, "<A as Tr>::quiet", &["verified no_unwind implements="]);
    let loud = block(&log, "<A as Tr>::loud");
    assert!(!loud.contains("no_unwind") && !loud.contains("atomic"), "{loud}");
}

#[test]
fn imported_generic_function() {
    let log = mono_items_log(
        "imported_generic_function",
        vec![
            (
                "a",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    pub fn generic<T: Copy>(x: T) -> T { helper(x) }
                    fn helper<T: Copy>(x: T) -> T { x }
                },
            ),
            (
                "b",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    pub fn test() {
                        let x = a::generic(3u8);
                    }
                },
            ),
        ],
        &[],
        vec![],
    );
    assert_has(
        &log,
        "a::generic::<u8>",
        &["facts: a::generic [exec verified]", "mir: available", "used by: test"],
    );
    // a private function of the imported crate: the export of the VIR drops it, its facts stay
    assert_has(
        &log,
        "a::helper::<u8>",
        &["facts: a::helper [exec verified]", "mir: available", "used by: a::generic::<u8>"],
    );
}

#[test]
fn only_the_middle_crate_is_imported() {
    let log = mono_items_log(
        "only_the_middle_crate_is_imported",
        vec![
            (
                "bottom",
                None,
                verus_code! {
                    use vstd::prelude::*;
                    pub fn deepest<T: Copy>(x: T) -> T
                        no_unwind
                    {
                        x
                    }
                    fn hidden<T: Copy>(x: T) -> T
                        no_unwind
                    {
                        x
                    }
                    pub fn deep<T: Copy>(x: T) -> T
                        no_unwind
                    {
                        hidden(deepest(x))
                    }
                },
            ),
            (
                "middle",
                Some(vec!["bottom"]),
                verus_code! {
                    use vstd::prelude::*;
                    pub fn mid<T: Copy>(x: T) -> T {
                        bottom::deep(x)
                    }
                },
            ),
            (
                "top",
                Some(vec!["middle"]),
                verus_code! {
                    use vstd::prelude::*;
                    pub fn test() {
                        let x = middle::mid(3u8);
                    }
                },
            ),
        ],
        &[],
        vec![],
    );
    assert_has(&log, "middle::mid::<u8>", &["facts: middle::mid [exec verified]"]);
    // the top crate did not import the bottom crate, and still has its facts, private ones too
    assert_has(
        &log,
        "bottom::deep::<u8>",
        &["facts: bottom::deep [exec verified no_unwind]", "mir: available"],
    );
    assert_has(
        &log,
        "bottom::deepest::<u8>",
        &["facts: bottom::deepest [exec verified no_unwind]"],
    );
    assert_has(&log, "bottom::hidden::<u8>", &["facts: bottom::hidden [exec verified no_unwind]"]);
}

/// A library that Verus does not import, built as `cargo check` builds it (metadata only), with
/// or without the MIR of its generic functions
fn build_plain_library(dir: &std::path::Path, with_mir: bool) -> std::path::PathBuf {
    let src = dir.join("dep.rs");
    std::fs::write(&src, "pub fn gen<T: Clone>(x: &T) -> T { x.clone() }\n").unwrap();
    let out = dir.join("libdep.rmeta");
    let mut cmd = std::process::Command::new(std::env::var("RUSTC").unwrap_or("rustc".into()));
    cmd.args(["--crate-type=lib", "--crate-name=dep", "--edition=2021", "--emit=metadata", "-o"])
        .arg(&out)
        .arg(&src);
    if with_mir {
        cmd.arg("-Zalways-encode-mir").env("RUSTC_BOOTSTRAP", "1");
    }
    let run = cmd.output().expect("run rustc");
    assert!(run.status.success(), "rustc failed:\n{}", String::from_utf8_lossy(&run.stderr));
    out
}

fn external_dependency_log(name: &str, with_mir: bool) -> String {
    let dir = tempfile::TempDir::new().expect("temporary directory");
    let lib = build_plain_library(dir.path(), with_mir);
    mono_items_log(
        name,
        vec![(
            "user",
            None,
            verus_code! {
                use vstd::prelude::*;
                #[verifier::external]
                pub fn test() {
                    let x = dep::gen(&3u8);
                }
            },
        )],
        &[],
        vec![("dep".to_string(), lib)],
    )
}

#[test]
fn dependency_without_mir_is_reported_missing() {
    // as built by `cargo check`: no MIR for the generic function; the collector goes on, and the
    // instance says that its MIR is missing
    let log = external_dependency_log("dependency_without_mir_is_reported_missing", false);
    assert_has(&log, "dep::gen::<u8>", &["mir: missing", "used by: test"]);
    // what the function itself runs is not in the list, so the list says that it is incomplete
    assert!(log.contains("incomplete: yes"), "{log}");
    assert!(log.contains("because the MIR of dep::gen::<u8> is missing"), "{log}");
    assert_no_instance(&log, "std::clone::impls::<impl std::clone::Clone for u8>::clone");
}

#[test]
fn dependency_with_mir_is_followed() {
    let log = external_dependency_log("dependency_with_mir_is_followed", true);
    assert_has(&log, "dep::gen::<u8>", &["mir: available", "used by: test"]);
    assert!(log.contains("incomplete: no"), "{log}");
    // the instance that the generic function itself runs
    assert_has(
        &log,
        "std::clone::impls::<impl std::clone::Clone for u8>::clone",
        &["used by: dep::gen::<u8>"],
    );
}

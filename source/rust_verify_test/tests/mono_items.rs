#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Tests of the list of the function instances that the crate runs (`--log mono-items`). No check
// uses it.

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
        &["from: collector", "mir: available", "used by: test"],
    );
    assert_has(&log, "id::<bool>", &["used by: test"]);
    assert_has(&log, "test", &["from: collector"]);
    assert_no_instance(&log, "id::<char>");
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
            assert_has(&log, f, &["from: collector"]);
        }
        assert!(log.contains("incomplete: no"), "{level}:\n{log}");
    }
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
    assert_has(&log, "ext", &["mir: available", "used by: caller"]);
    assert_has(&log, "ext_pub", &["mir: available"]);
    assert_has(&log, "exec_foo", &["used by: ext"]);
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
    assert_has(&log, "shared::g::<u8>", &["used by: test"]);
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
        &["mir: available", "used by: test"],
    );
    // a private function of the imported crate
    assert_has(
        &log,
        "a::helper::<u8>",
        &["mir: available", "used by: a::generic::<u8>"],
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
    assert_has(&log, "middle::mid::<u8>", &["mir: available"]);
    // the top crate did not import the bottom crate, and still lists its instances, private ones too
    assert_has(&log, "bottom::deep::<u8>", &["mir: available"]);
    assert_has(&log, "bottom::deepest::<u8>", &["mir: available"]);
    assert_has(&log, "bottom::hidden::<u8>", &["mir: available"]);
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

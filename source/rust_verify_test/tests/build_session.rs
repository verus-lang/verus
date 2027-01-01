#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// The denied lint reports the comparisons in exec code, once in the `proof_with!` pair, and none
// in the spec function or the ghost `let`
test_verify_one_file_with_options! {
    #[test] denied_lint_on_exec_code_and_not_on_ghost_code ["no-auto-import-verus_builtin"] => code! {
        #![deny(unused_comparisons)]
        use vstd::prelude::*;

        macro_rules! at_least_zero {
            ($x:expr) => { $x >= 0u8 };
        }

        verus! {
            spec fn spec_at_least_zero(x: u8) -> bool { at_least_zero!(x) }

            fn test(x: u8) -> (r: bool)
                ensures r == spec_at_least_zero(x),
            {
                let ghost g: bool = at_least_zero!(x);
                at_least_zero!(x)
            }
        }

        #[verus_spec(r => with Ghost(g): Ghost<u8> ensures r == enabled)]
        fn keep(enabled: bool) -> bool { enabled }

        #[verus_spec]
        fn check(x: u8) -> bool {
            proof_with! { Ghost(0u8) }
            keep(at_least_zero!(x))
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 2, "{:#?}", err.errors);
        assert!(err.errors.iter().all(|e| e.message.contains("comparison is useless")), "{:#?}", err.errors);
    }
}

// Lint attributes in ghost code and on ghost functions have no effect in the compiled program
test_verify_one_file! {
    #[test] lint_attributes_on_ghost_code code! {
        use vstd::prelude::*;

        macro_rules! at_least_zero {
            ($x:expr) => { $x >= 0u8 };
        }

        verus! {
            fn f(x: u8) {
                proof {
                    #[deny(non_snake_case)]
                    let ghost BadName = x;
                    #[deny(non_snake_case)]
                    let OtherName = x;
                    assert(BadName == OtherName);
                }
                #[expect(unused_variables)]
                let ghost z = x;
            }

            #[forbid(unused_comparisons, non_snake_case)]
            pub open spec fn BadSpec(x: u8) -> bool { at_least_zero!(x) }

            proof fn p(#[deny(unused_variables)] x: u8) {}
        }
    } => Ok(())
}

// The items that the macros generate for specifications and `broadcast use` have names that are not
// snake case, and no documentation
test_verify_one_file_with_options! {
    #[test] crate_level_lints_on_generated_items ["no-auto-import-verus_builtin"] => code! {
        #![deny(non_snake_case)]
        use vstd::prelude::*;
        verus! {
            trait T {
                fn e(&self) -> (r: u8) ensures r == 0;
            }

            broadcast use vstd::group_vstd_default;

            /// A module
            #[deny(missing_docs)]
            pub mod documented {
                /// A function
                #[verifier::external]
                pub fn f() {}

                pub assume_specification[ f ]();
            }
        }
    } => Ok(())
}

// Ghost variables trigger no denied lint
test_verify_one_file_with_options! {
    #[test] ghost_variables_trigger_no_denied_lint ["--compile"] => code! {
        use vstd::prelude::*;

        #[verus_spec(with Ghost(g): Ghost<u8> -> out: Ghost<u8> ensures out@ == g)]
        fn tick() {
            proof_with! { |= Ghost(g) }
            ()
        }

        #[deny(unused_variables)]
        #[verus_spec]
        fn step() {
            proof_with! { Ghost(0u8) => Ghost(evidence) }
            let () = tick();
            proof! { assert(evidence == 0u8); }
        }

        verus! {
            #[deny(unused_variables)]
            fn f(x: u8) -> (r: u8)
                ensures r == x,
            {
                let ghost g = x;
                proof { assert(g == x); }
                x
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] macro_warning_reported_once verus_code! {
        use vstd::prelude::*;
        #[is_variant]
        pub enum E { A, B }
    } => Ok(err) => {
        let deprecations = err.warnings.iter().filter(|w| w.message.contains("`#[is_variant]` is deprecated")).count();
        assert_eq!(deprecations, 1, "{:?}", err.warnings);
    }
}

const KEEP_GHOST_BODY: &str = code_str! {
    use vstd::prelude::*;

    verus! {
        #[cfg(verus_keep_ghost_body)]
        fn value() -> (r: u64)
            ensures r == 1,
        {
            1
        }

        #[cfg(not(verus_keep_ghost_body))]
        fn value() -> u64 {
            2
        }
    }

    #[verus_verify]
    pub struct S {
        pub u: u32,
        #[cfg(verus_keep_ghost_body)]
        pub g: Ghost<u8>,
    }

    #[verus_spec(r => ensures r.g@ == 7, r.u == u)]
    pub fn make(u: u32) -> S {
        proof_with!{ g: Ghost(7u8) }
        S { u }
    }

    fn main() {
        println!("{} {}", value(), make(3).u);
    }
};

#[test]
fn keep_ghost_body_selects_the_same_code_in_both_sessions() {
    assert_eq!(verify_compile_and_run(KEEP_GHOST_BODY, &[]), "1 3\n");
}

const CONSTS_OF_A_CONST_FN: &str = code_str! {
    const fn f() -> u64 {
        BODY
    }

    const C1: u64 = f();
    const C2: u64 = f();

    #[verifier::external]
    fn main() {
        println!("{} {}", C1, C2);
    }
};

#[test]
fn incremental_build_after_the_body_of_a_const_fn_changes() {
    let tempdir = tempfile::TempDir::new().expect("temp dir");
    let dir = tempdir.path();
    let entry_file = dir.join("test.rs");
    let incremental = dir.join("incremental");
    let incremental_arg = format!("incremental={}", incremental.display());
    for value in ["3", "4"] {
        let code = CONSTS_OF_A_CONST_FN.replace("BODY", value);
        std::fs::write(&entry_file, format!("{}\n{}\n{}\n", FEATURE_PRELUDE, USE_PRELUDE, code))
            .expect("write test.rs");
        let args = ["--compile", entry_file.to_str().unwrap(), "-C", &incremental_arg];
        let output = run_verus_raw(&args, dir);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let exe_name = if cfg!(target_os = "windows") { "test.exe" } else { "test" };
        assert_eq!(run_compiled_binary(dir, exe_name), format!("{value} {value}\n"));
    }
}

// Under `--test` the proof function is verified, and the harness runs only the ordinary test
const TEST_PROOF_FUNCTIONS: &str = code_str! {
    use vstd::prelude::*;

    verus! {
        #[test]
        proof fn check_arithmetic() {
            assert(2 + 2 == 4);
        }
    }

    #[test]
    fn runtime_smoke() {}
};

#[test]
fn test_proof_functions_are_verified_and_not_harness_tests() {
    let tempdir = tempfile::TempDir::new().expect("temp dir");
    let dir = tempdir.path();
    let entry_file = dir.join("lib.rs");
    std::fs::write(&entry_file, TEST_PROOF_FUNCTIONS).expect("write lib.rs");
    let out = dir.join("harness");
    let args = [entry_file.to_str().unwrap(), "--test", "--compile", "-o", out.to_str().unwrap()];
    let output = run_verus_raw(&args, dir);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains("verification results:: 1 verified, 0 errors"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let printed = run_compiled_binary(dir, "harness");
    assert!(printed.contains("test runtime_smoke ... ok"), "{}", printed);
    assert!(printed.contains("test result: ok. 1 passed; 0 failed"), "{}", printed);
}

// The verify session stops after printing, and the build session prints its own output
const UNPRETTY_PROGRAM: &str = code_str! {
    use vstd::prelude::*;

    verus! {
        pub fn f(v: Vec<u64>) -> (r: usize)
            ensures r == v.len(),
        {
            let w = v;
            let c = || -> (n: usize) ensures n == w.len() { proof { let k = w.len(); } w.len() };
            c()
        }

        pub fn one() -> u64 { 1 }
    }
};

#[test]
fn unpretty_modes_that_need_analysis_print_both_sessions() {
    for mode in ["hir,typed", "thir-tree", "mir"] {
        let tempdir = tempfile::TempDir::new().expect("temp dir");
        let dir = tempdir.path();
        let entry_file = dir.join("lib.rs");
        std::fs::write(&entry_file, UNPRETTY_PROGRAM).expect("write lib.rs");
        let unpretty = format!("-Zunpretty={mode}");
        let args = [
            "--crate-type=lib",
            entry_file.to_str().unwrap(),
            "--compile",
            "--no-lifetime",
            &unpretty,
        ];
        let output = run_verus_raw(&args, dir);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{}: {}", mode, stderr);
        let prints_one = |line: &str| line.starts_with("fn one(") || line.ends_with("::one):");
        let prints = stdout.lines().filter(|line| prints_one(line)).count();
        assert_eq!(prints, 2, "{}: one print per session\n{}", mode, stdout);
    }
}

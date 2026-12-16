#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Hand-written ghost attributes and builtin calls in exec functions are errors, since the compiled
// program runs them as exec code

const HANDWRITTEN: &str =
    "ghost code written by hand in exec code, which the compiled program runs";

test_verify_one_file! {
    #[test] ghost_let verus_code! {
        fn f() {
            #[verifier::spec] let x: u64;
        }
    } => Err(err) => assert_vir_error_msg(err, HANDWRITTEN)
}

// Mode checking rejects these calls in exec code, with its own message
test_verify_one_file! {
    #[test] admit_in_exec_code verus_code! {
        use vstd::prelude::*;
        fn f() {
            admit();
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use assert or assume in exec mode")
}

test_verify_one_file! {
    #[test] contract_of_an_external_body_function verus_code! {
        #[verifier::external_body]
        fn f(b: bool) {
            requires(b);
        }
    } => Err(err) => assert_vir_error_msg(err, HANDWRITTEN)
}

const EXTRA_DEPENDENCY: &str = code_str! {
    use vstd::prelude::*;
    verus! {
        fn callee() {}

        #[verifier::external_body]
        fn unverified() {
            extra_dependency(callee);
            println!("unverified");
        }

        fn verified() {
            extra_dependency(callee);
            unverified();
        }
    }
    fn main() { verified(); }
};

#[test]
fn extra_dependency_runs() {
    assert_eq!(verify_compile_and_run(EXTRA_DEPENDENCY, &[]), "unverified\n");
}

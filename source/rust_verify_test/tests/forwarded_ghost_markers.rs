#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// `#[verus::internal(..)]` markers on code that the Verus macros did not put them on, as a macro that
// forwards them can produce. Const evaluation leaves out what a marker marks, so a marker on exec
// code is an error. A call marker counts only on calls of Verus's own functions. The tests write the
// markers by hand.

// VIR checks all of these as exec code. In `block_value`, VIR reads the first ghost-block attribute,
// `ghost_block_wrapped`. Without the errors, `block_value(3)` would be 3 in verification and 1 in
// const evaluation.
test_verify_one_file_with_options! {
    #[test] ghost_markers_on_exec_code ["--allow-hand-written-internal-attrs"] => verus_code! {
        use vstd::prelude::*;
        pub const fn block_value(y: u64) -> (r: u64) ensures r == y {
            let mut x: u64 = 1;
            #[verus::internal(ghost_block_wrapped)] #[verus::internal(proof_block)] { x = y; };
            x
        }
        // Each closure and array length has its own typeck results
        fn nested(y: u64) {
            let f = |z: u64| -> (r: u64) ensures r == z {
                #[verifier::exec] #[verus::internal(spec)] let x: u64 = z;
                z
            };
            let a: [u8; { #[verus::internal(ghost_block_wrapped)] #[verus::internal(proof_block)] {}; 1 }] = [0];
        }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "`#[verus::internal(proof_block)]` makes this block ghost code for erasure",
        "`#[verus::internal(spec)]` makes this `let` ghost code for erasure",
        "`#[verus::internal(proof_block)]` makes this block ghost code for erasure",
    ])
}

// The markers do not count on calls of a user's function, so const evaluation runs these calls.
test_verify_one_file_with_options! {
    #[test] call_markers_on_other_calls_are_evaluated ["--allow-hand-written-internal-attrs"] => verus_code! {
        use vstd::prelude::*;
        pub const fn two() -> (r: u64) ensures r == 2 { 2 }
        pub const fn value() -> (r: u64) ensures r == 4 {
            let x = #[verus::internal(header_call)] two();
            let y = #[verus::internal(ghost_call)] two();
            x + y
        }
        fn observed(a: [u8; value() as usize]) -> (r: usize) ensures r == 4 { a.len() }
    } => Ok(())
}

// `infer_mode` counts only on an uninitialized `let`, so const evaluation runs this initializer.
test_verify_one_file_with_options! {
    #[test] infer_mode_marker_on_an_initializer ["--allow-hand-written-internal-attrs"] => verus_code! {
        use vstd::prelude::*;
        #[verifier::external]
        const fn set(x: &mut u64) -> u64 { *x = 2; 0 }
        #[verifier::external_body]
        pub const fn value() -> (r: u64) ensures r == 2 {
            let mut y = 1;
            #[verus::internal(infer_mode)] let _x = set(&mut y);
            y
        }
        fn observed(a: [u8; value() as usize]) -> (r: usize) ensures r == 2 { a.len() }
    } => Ok(())
}

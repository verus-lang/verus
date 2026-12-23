#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_coercion_not_allowed_in_spec verus_code! {
        use vstd::prelude::*;

        spec fn stuff(x: Option<u64>) -> u64 {
            match x {
                Some(x) => x,
                None => {
                    arbitrary::<!>()
                }
            }
        }
    } => Err(e) => assert_vir_error_msg(e, "never-to-any coercion is not allowed in spec mode")
}

test_verify_one_file! {
    #[test] coercion_in_exec verus_code! {
        enum Option<V> {
            Some(V),
            None,
        }

        fn never_returns() -> ! {
            loop { }
        }

        fn stuff(x: Option<u64>) -> (res: u64)
            ensures x == Option::Some(res)
        {
            match x {
                Option::Some(x) => x,
                Option::None => never_returns(),
            }
        }

        fn stuff_fails(x: Option<u64>) -> (res: u64)
            ensures x == Option::Some(res)
        {
            let x = match x {
                Option::Some(x) => x,
                Option::None => never_returns(),
            }
            assert(false); // FAILS
            x
        }
    } => Err(e) => assert_fails(e, 1)
}

test_verify_one_file! {
    #[test] coercion_in_proof_mode verus_code! {
        struct X { }

        proof fn takes_x(tracked x: X) { }

        #[verifier::external_body]
        proof fn never_returns() -> (tracked t: !) {
            loop { }
        }

        #[allow(unreachable_code)]
        proof fn test() {
            takes_x(never_returns());
            assert(false);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_spec_never_caught1 verus_code! {
        spec fn make_never() -> !;
        proof fn test() {
            let x: ! = make_never();
            let y: ! = make_never();
            assert(x == y);
            let tracked z = x; // FAILS
            assert(false); // FAILS
        }
    } => Err(e) => assert_vir_error_msg(e, "never-to-any coercion is not allowed in spec mode")
}

test_verify_one_file! {
    #[test] test_spec_never_caught2 verus_code! {
        spec fn make_never() -> !;
        proof fn test() {
            let x: ! = make_never();
            let y: ! = make_never();
            let tracked t: ! = true; // FAILS
        }
    } => Err(e) => assert_rust_error_msg(e, "mismatched types")
}

test_verify_one_file! {
    #[test] test_spec_never_caught3 verus_code! {
        spec fn make_never() -> !;
        fn test_exec() -> ! {
            let ghost x = make_never();
        }
        // ghost code is type-checked after non-ghost code, so it doesn't make the body diverge
    } => Err(e) => assert_rust_error_msg(e, "mismatched types")
}

test_verify_one_file! {
    #[test] never_type_trait_impls verus_code! {
        // Since Rust 1.100, std impls that mention `!` (e.g., `impl Clone for !`) are imported
        use vstd::prelude::*;

        fn needs_clone<T: Clone>(x: Option<T>) {}

        fn test() {
            needs_clone::<!>(None);
            needs_clone::<std::convert::Infallible>(None);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] spec_never_stmt_does_not_diverge verus_code! {
        use vstd::prelude::*;

        proof fn stmt() ensures false {
            arbitrary::<!>();
        }
    } => Err(e) => assert_any_vir_error_msg(e, "never-to-any coercion is not allowed in spec mode")
}

test_verify_one_file! {
    #[test] spec_never_block_tail_does_not_diverge verus_code! {
        use vstd::prelude::*;

        proof fn test() ensures false {
            { arbitrary::<!>(); 1u64 };
        }
    } => Err(e) => assert_any_vir_error_msg(e, "never-to-any coercion is not allowed in spec mode")
}

test_verify_one_file! {
    #[test] spec_never_addr_of_does_not_diverge verus_code! {
        use vstd::prelude::*;

        proof fn test() ensures false {
            &arbitrary::<!>();
        }
    } => Err(e) => assert_any_vir_error_msg(e, "never-to-any coercion is not allowed in spec mode")
}

test_verify_one_file! {
    #[test] spec_never_deref_does_not_diverge verus_code! {
        use vstd::prelude::*;

        proof fn g<'a>() -> &'a ! { arbitrary() }

        fn test() -> (r: u64)
            ensures r == 7
        {
            proof {
                if true {
                    *g();
                }
            }
            1
        }
    } => Err(e) => assert_any_vir_error_msg(e, "never-to-any coercion is not allowed in spec mode")
}

test_verify_one_file! {
    #[test] real_never_diverges verus_code! {
        use vstd::prelude::*;

        #[verifier::external_body]
        fn exec_never() -> ! { loop { } }

        axiom fn tracked_never() -> (tracked x: !);

        uninterp spec fn q(x: int) -> bool;

        axiom fn tracked_never_requires_false() -> (tracked x: !)
            requires false;

        proof fn assert_forall_by() {
            assert forall|x: int| false implies #[trigger] q(x) by {
                tracked_never_requires_false();
            }
        }

        #[allow(unreachable_code)]
        proof fn assert_by() ensures false {
            assert(q(0)) by { tracked_never(); }
        }

        fn call_stmt() ensures false {
            exec_never();
        }

        fn call_let() ensures false {
            let _x = exec_never();
        }

        #[allow(unreachable_code)]
        fn call_in_block(b: bool) -> (r: u64) ensures r == 1 {
            if b { { exec_never(); 2u64 }; }
            1
        }

        #[allow(unreachable_code)]
        fn param(x: !) -> (r: u64) ensures r == 7 { x }

        proof fn proof_call() ensures false {
            tracked_never();
        }

        fn break_and_return(b: bool) -> (r: u64) ensures r == 1 {
            loop
                invariant_except_break true,
                decreases 0int,
            {
                if b { { return 1; }; } else { { break; }; }
            }
            1
        }
    } => Ok(())
}

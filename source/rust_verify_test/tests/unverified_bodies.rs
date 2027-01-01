#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

const CLOSURES_WITH_GHOST_VALUES: &str = code_str! {
    use vstd::prelude::*;

    verus! {
        #[verifier::external_body]
        fn make(values: Vec<u64>) -> impl Fn() -> usize {
            move || {
                let _snapshot: Ghost<usize> = Ghost(values.len());
                7
            }
        }

        #[verifier::external_body]
        fn count(values: Vec<u64>) -> usize {
            let c = move || {
                let _snapshot: Ghost<Vec<u64>> = Ghost(values);
                7
            };
            c() + values.len()
        }

        #[verifier::external_body]
        fn count_async(values: Vec<u64>) -> usize {
            let count = move || {
                let _snapshot: Ghost<usize> = Ghost({
                    let _task = async move { values.len() };
                    0
                });
                7usize
            };
            count() + values.len()
        }
    }

    fn main() {
        println!("{} {} {}", make(vec![1, 2])(), count(vec![1, 2]), count_async(vec![1, 2]));
    }
};

#[test]
fn closures_with_ghost_values_in_unverified_bodies() {
    assert_eq!(verify_compile_and_run(CLOSURES_WITH_GHOST_VALUES, &[]), "7 9 9\n");
}

// Zero is valid for the declared raw pointer and invalid for the initializer's reference type.
test_verify_one_file! {
    #[test] stub_of_spec_const_has_the_consts_type verus_code! {
        use vstd::prelude::*;

        #[verifier::external]
        pub spec const EXTERNAL_POINTER: *const u8 = &5u8;
    } => Ok(err) => {
        assert_vir_warning_msg(err, "verifier mode attribute has no effect because item is already marked external");
    }
}

// Ghost uses in an async block must leave outer variables available.
test_verify_one_file! {
    #[test] async_block_with_outer_variables_in_ghost_code verus_code! {
        use vstd::prelude::*;

        #[verifier::external_body]
        fn run(moved: Vec<u8>, used_later: Vec<u8>) {
            let unset: Vec<u8>;
            let ghost g = 1int;
            let tracked t = 5u8;
            core::mem::drop(moved);
            let task = async {
                let _g: Ghost<u8> = Ghost({ let _ = moved; let _ = unset; 0u8 });
                let _v: Ghost<Vec<u8>> = Ghost(used_later);
                let ghost h = g;
                proof { let tracked u = t; }
            };
            core::mem::drop(task);
            core::mem::drop(used_later);
        }
    } => Ok(())
}

// The `else` block is exec code, although the initializer is a proof block
test_verify_one_file! {
    #[test] closure_captures_in_else_after_a_proof_block code! {
        use vstd::prelude::*;
        #[allow(irrefutable_let_patterns)]
        fn run(values: Vec<u8>) -> usize {
            let c = move || {
                let () = (proof! { assert(true); }) else { return values.len() };
                0
            };
            c()
        }
    } => Ok(())
}

const ASYNC_CLOSURE_CONTRACT_WITH_OUTER_VARIABLE: &str = code_str! {
    use vstd::prelude::*;
    verus! {
        #[verifier::external_body]
        fn check(limit: u64) -> u64 {
            let _within = async move |x: u64| -> (ok: bool)
                requires x <= limit,
                ensures ok == (x < limit),
            { x < limit };
            limit
        }
    }
    fn main() { println!("{}", check(7)); }
};

#[test]
fn async_closure_contract_naming_outer_variable_in_unverified_body_runs() {
    assert_eq!(verify_compile_and_run(ASYNC_CLOSURE_CONTRACT_WITH_OUTER_VARIABLE, &[]), "7\n");
}

// rustc needs these bodies for the types that the callers use
const OPAQUE_TYPES_FROM_UNVERIFIED_BODIES: &str = code_str! {
    use vstd::prelude::*;

    verus! {
        fn require_send<T: Send>(value: T) {}

        #[verifier::external_body]
        fn closure_with_assert(n: u64) -> impl Fn() -> u8 {
            move || { assert(n > 0); 1u8 }
        }

        #[verifier::external_body]
        async fn future_with_assert(n: u64) -> u8 {
            let m = n;
            let block = async { assert(m > 0); 1u8 };
            block.await
        }

        // Capturing count would make this closure fail the Send bound.
        #[verifier::external_body]
        fn closure_with_ghost_variable(values: Vec<u8>, count: std::rc::Rc<u8>) -> impl Fn() -> usize {
            let ghost g = values@;
            proof { let x = g; }
            move || {
                proof { let y = g; let c = &count; }
                values.len()
            }
        }

        fn test(values: Vec<u8>, count: std::rc::Rc<u8>) {
            require_send(closure_with_assert(3));
            require_send(future_with_assert(3));
            require_send(closure_with_ghost_variable(values, count));
        }
    }

    fn main() {
        test(vec![1], std::rc::Rc::new(1));
        println!("{} {}", closure_with_assert(3)(), closure_with_ghost_variable(vec![1, 2], std::rc::Rc::new(1))());
    }
};

#[test]
fn opaque_types_from_unverified_bodies() {
    assert_eq!(verify_compile_and_run(OPAQUE_TYPES_FROM_UNVERIFIED_BODIES, &[]), "1 2\n");
}

const CLOSURE_SIZES: &str = code_str! {
    use vstd::prelude::*;

    verus! {
        #[verifier::external]
        const fn closure_size(v: u64) -> usize {
            let c = move || { proof { let k = v; } };
            core::mem::size_of_val(&c)
        }

        #[verifier::external]
        const fn async_closure_size(v: u64) -> usize {
            let c = async move || { proof { let k = v; } };
            let size = core::mem::size_of_val(&c);
            core::mem::forget(c);
            size
        }
    }

    type Closure = [u8; closure_size(3)];
    type AsyncClosure = [u8; async_closure_size(3)];

    verus! {
        fn sizes(a: Closure, b: AsyncClosure) -> (r: (usize, usize))
            ensures r == (0usize, 0usize),
        {
            (a.len(), b.len())
        }
    }

    fn main() {
        println!("{:?}", sizes([0; closure_size(3)], [0; async_closure_size(3)]));
    }
};

#[test]
fn closures_have_the_verified_size() {
    assert_eq!(verify_compile_and_run(CLOSURE_SIZES, &[]), "(0, 0)\n");
}

#[test]
fn closures_have_the_verified_size_without_lifetime_check() {
    assert_eq!(verify_compile_and_run(CLOSURE_SIZES, &["--no-lifetime"]), "(0, 0)\n");
}

// The tracked Rc lives across await in the verified future.
test_verify_one_file_with_options! {
    #[test] verified_future_with_tracked_variable_without_lifetime_check ["--no-lifetime"] => verus_code! {
        use std::rc::Rc;

        #[verifier::external_body]
        proof fn make() -> (tracked rc: Rc<u64>) { unimplemented!() }

        proof fn consume(tracked rc: Rc<u64>) {}

        async fn ready() {}

        async fn hold() {
            let tracked held = make();
            ready().await;
            proof { consume(held); }
        }

        fn require_send<T: Send>(value: T) {}

        fn test() {
            require_send(hold());
        }
    } => Err(err) => assert_any_vir_error_msg(err, "future cannot be sent between threads safely")
}

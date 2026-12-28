#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Run each test for both AtomicInvariant/open_atomic_invariant and LocalInvariant/open_local_invariant

macro_rules! test_both {
    ($name:ident $name2:ident $test:expr => $p:pat) => {
        test_verify_one_file! {
            #[test] $name $test => $p
        }

        test_verify_one_file! {
            #[test] $name2 ($test
                .replace("AtomicInvariant", "LocalInvariant")
                .replace("open_atomic_invariant", "open_local_invariant")) => $p
        }
    };
    ($name:ident $name2:ident $test:expr => $p:pat => $e:expr) => {
        test_verify_one_file! {
            #[test] $name $test => $p => $e
        }

        test_verify_one_file! {
            #[test] $name2 ($test
                .replace("AtomicInvariant", "LocalInvariant")
                .replace("open_atomic_invariant", "open_local_invariant")) => $p => $e
        }
    };
}

test_both! {
    basic_usage basic_usage_local verus_code! {
        use vstd::invariant::*;

        struct Foo { }

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.inv(0),
        {
            open_atomic_invariant!(&i => inner => {
                let tracked x = Foo { };
                let tracked x = Foo { };
                proof { inner = 0u8; }
            });
        }
    } => Ok(())
}

test_both! {
    basic_usage2 basic_usage2_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            open_atomic_invariant!(&i => inner => {
            });
        }
    } => Ok(())
}

test_both! {
    inv_fail inv_fail_local verus_code! {
        use vstd::invariant::*;
        struct Foo { }
        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            open_atomic_invariant!(&i => inner => {
                let tracked x = Foo { };
                let tracked x = Foo { };
                proof { inner = 0u8; }
            }); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot show invariant holds at end of block")
}

test_both! {
    nested_failure nested_failure_local verus_code! {
        use vstd::invariant::*;
        pub fn nested<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.inv(0),
        {
            open_atomic_invariant!(&i => inner => { // FAILS
                open_atomic_invariant!(&i => inner2 => {
                    proof { inner2 = 0u8; }
                });
                proof { inner = 0u8; }
            });
        }
    } => Err(err) => assert_one_fails(err)
}

test_both! {
    nested_good nested_good_local verus_code! {
        use vstd::invariant::*;
        pub fn nested_good<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>, Tracked(j): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.inv(0),
                j.inv(1),
                i.namespace() == 0,
                j.namespace() == 1,
        {
            open_atomic_invariant!(&i => inner => {
                proof { inner = 0u8; }
                open_atomic_invariant!(&j => inner => {
                    proof { inner = 1u8; }
                });
            });
        }
    } => Ok(())
}

test_both! {
    full_call_empty full_call_empty_local verus_code! {
        use vstd::invariant::*;
        pub proof fn callee_mask_empty()
          opens_invariants none // will not open any invariant
        {
        }
        pub fn t1<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
          open_atomic_invariant!(&i => inner => {
            proof { callee_mask_empty(); }
          });
        }
    } => Ok(())
}

test_both! {
    open_call_full open_call_full_local verus_code! {
        use vstd::invariant::*;
        pub proof fn callee_mask_full()
          opens_invariants any // can open any invariant
        {
        }
        pub fn t2<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
          open_atomic_invariant!(&i => inner => { // FAILS
            proof { callee_mask_full(); }
          });
        }
    } => Err(err) => assert_one_fails(err)
}

test_both! {
    empty_open empty_open_local verus_code! {
        use vstd::invariant::*;
        pub proof fn callee_mask_empty()
          opens_invariants none // will not open any invariant
        {
        }
        pub fn t3<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
          opens_invariants none
        {
          open_atomic_invariant!(&i => inner => { // FAILS
          });
        }
    } => Err(err) => assert_one_fails(err)
}

// mode stuff

test_both! {
    open_inv_in_spec open_inv_in_spec_local verus_code! {
        use vstd::invariant::*;

        pub closed spec fn open_inv_in_spec<A, B: InvariantPredicate<A, u8>>(credit: OpenInvariantCredit, i: AtomicInvariant<A, u8, B>) {
          open_atomic_invariant_in_proof!(credit => &i => inner => {
          });
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot open invariant in spec mode")
}

test_both! {
    inv_header_in_spec inv_header_in_spec_local verus_code! {
        use vstd::invariant::*;

        pub closed spec fn inv_header_in_spec<A, B: InvariantPredicate<A, u8>>(i: AtomicInvariant<A, u8, B>)
          opens_invariants any
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "invariants cannot be opened in spec functions")
}

test_both! {
    open_inv_in_proof open_inv_in_proof_local verus_code! {
        use vstd::invariant::*;

        pub proof fn open_inv_in_proof<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: AtomicInvariant<A, u8, B>)
          opens_invariants any
        {
          open_atomic_invariant_in_proof!(credit => &i => inner => {
          });
        }
    } => Ok(())
}

test_both! {
    inv_exec inv_exec_local verus_code! {
        use vstd::invariant::*;

        // this is no longer an error because the `&i` is processed as a 'proof block' argument
        // so the `i` is automatically upgraded to proof mode

        pub fn X<A, B: InvariantPredicate<A, u8>>(i: AtomicInvariant<A, u8, B>) {
            open_atomic_invariant!(&i => inner => {
            });
        }
    } => Ok(())
}

test_both! {
    inv_cannot_be_spec inv_cannot_be_spec_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Ghost(i): Ghost<AtomicInvariant<A, u8, B>>) {
            open_atomic_invariant!(&i => inner => {
            });
        }

    } => Err(err) => assert_vir_error_msg(err, "invariant must be proof mode")
}

test_both! {
    spend_credit_twice spend_credit_twice_local verus_code! {
        use vstd::invariant::*;

        pub proof fn spend_credit_twice<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            open_atomic_invariant_in_proof!(credit => &i => inner => {});
            open_atomic_invariant_in_proof!(credit => &i => inner => {});
        }
    } => Err(err) => assert_rust_error_msg(err, "use of moved value: `credit`")
}

test_both! {
    create_credit_in_proof create_credit_in_proof_local verus_code! {
        use vstd::invariant::*;

        pub proof fn create_credit_in_proof<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            open_atomic_invariant_in_proof!(vstd::pervasive::proof_from_false() => &i => inner => {}); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

// This test doesn't apply to LocalInvariant
test_verify_one_file! {
    #[test] exec_code_in_inv_block verus_code! {
        use vstd::invariant::*;

        pub fn exec_fn()
            opens_invariants none
        {
        }

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            open_atomic_invariant!(&i => inner => {
                exec_fn();
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "open_atomic_invariant cannot contain non-atomic operations")
}

test_both! {
    inv_lifetime inv_lifetime_local verus_code! {
        use vstd::invariant::*;

        pub fn do_nothing<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
          requires
            i.inv(0),
        {
          open_atomic_invariant!(&i => inner => {
            proof {
              i.into_inner(); // FAILS
            }
          });
        }
    } => Err(err) => assert_one_fails(err)
}

test_both! {
    return_early return_early_local verus_code! {
        use vstd::invariant::*;

        pub fn blah<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
          open_atomic_invariant!(&i => inner => {
            return;
          });
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_both! {
    return_early_nested return_early_nested_local verus_code! {
        use vstd::invariant::*;

        pub fn blah<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>, Tracked(j): Tracked<AtomicInvariant<A, u8, B>>) {
          open_atomic_invariant!(&i => inner => {
            open_atomic_invariant!(&j => inner => {
              return;
            });
          });
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_both! {
    break_early break_early_local verus_code! {
        use vstd::invariant::*;

        pub fn blah<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
          let mut idx = 0;
          while idx < 5 {
            open_atomic_invariant!(&i => inner => {
              break;
            });
          }
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_both! {
    break_block_early break_block_early_local verus_code! {
        use vstd::invariant::*;

        pub fn blah<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
          let mut idx = 0;
          'a: {
            open_atomic_invariant!(&i => inner => {
              break 'a;
            });
          }
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_both! {
    continue_early continue_early_local verus_code! {
        use vstd::invariant::*;

        pub fn blah<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
          let mut idx = 0;
          while idx < 5 {
            open_atomic_invariant!(&i => inner => {
              break;
            });
          }
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_both! {
    return_early_proof return_early_proof_local verus_code! {
        use vstd::invariant::*;

        pub proof fn blah<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: AtomicInvariant<A, u8, B>) {
          open_atomic_invariant_in_proof!(credit => &i => inner => {
            return;
          });
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_both! {
    break_early_proof break_early_proof_local verus_code! {
        use vstd::invariant::*;

        pub proof fn blah<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: AtomicInvariant<A, u8, B>) {
          let mut idx: int = 0;
          while idx < 5 {
            open_atomic_invariant_in_proof!(credit => &i => inner => {
              break;
            });
          }
        }

    } => Err(err) => assert_vir_error_msg(err, "cannot use loop in proof or spec mode")
}

test_both! {
    continue_early_proof continue_early_proof_local verus_code! {
        use vstd::invariant::*;

        pub proof fn blah<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: AtomicInvariant<A, u8, B>) {
          let mut idx: int = 0;
          while idx < 5 {
            open_atomic_invariant_in_proof!(credit => &i => inner => {
              break;
            });
          }
        }

    } => Err(err) => assert_vir_error_msg(err, "cannot use loop in proof or spec mode")
}

test_verify_one_file! {
    #[test] into_inner_atomic verus_code! {
        use vstd::invariant::*;
        pub fn do_nothing<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>, Tracked(j): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.inv(0),
        {
          open_atomic_invariant!(&i => inner => {
              proof {
                  j.into_inner(); // FAILS
              }
          });
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] into_inner_local verus_code! {
        use vstd::invariant::*;
        pub fn do_nothing<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>, Tracked(j): Tracked<LocalInvariant<A, u8, B>>)
            requires
                i.inv(0),
        {
          open_local_invariant!(&i => inner => {
              proof {
                  j.into_inner();
              }
          });
        }
    } => Ok(())
}

// Check that we can't open an AtomicInvariant with open_local_invariant and vice-versa

test_verify_one_file! {
    #[test] mixup1 verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            open_atomic_invariant!(&i => inner => {
            });
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] mixup2 verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            open_local_invariant!(&i => inner => {
            });
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file_with_options! {
    #[test] nest_local_loop_local ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>, Tracked(j): Tracked<LocalInvariant<A, u8, B>>) {
            open_local_invariant!(&i => inner => { // FAILS
                let mut idx: u64 = 0;
                while idx < 5 {
                    open_local_invariant!(&j => jnner => {
                    });
                    idx = idx + 1;
                }
            });
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] never_terminate_in_invariant ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            open_local_invariant!(&i => inner => {
                proof { inner = 7u8; }
                loop { }
            });
        }
    } => Ok(_err) => { /* allow unreachable warnings */ }
}

test_verify_one_file! {
    #[test] opens_invariants_concrete verus_code! {
        use vstd::invariant::*;

        fn stuff()
          opens_invariants [ 0int ]
        {
            stuff2(); // FAILS
        }

        fn stuff2()
          opens_invariants [ 0int, 1int ]
        {
        }

        fn stuff3()
          opens_invariants [ 0int ]
        {
        }

        fn stuff4()
          opens_invariants [ 0int, 1int ]
        {
            stuff3();
        }

        fn stuff5()
        {
            stuff3();
        }

        fn stuff6()
          opens_invariants [ 0int, 1int ]
        {
            stuff5(); // FAILS
        }

        fn symbolic(x: u8)
          opens_invariants [ x ]
        {
        }

        fn symbolic_caller(x: u8, y: u8)
          opens_invariants [ y ]
        {
          symbolic(x); // FAILS
        }

        fn symbolic2(x: u8)
          opens_invariants [ x ]
        {
        }

        fn symbolic2_caller(x: u8, y: u8)
          requires x == y,
          opens_invariants [ y ]
        {
          symbolic2(x);
        }

        fn test_inside_open()
          opens_invariants [ 1int ]
          no_unwind
        {
        }

        fn test_inside_open_caller<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>)
          requires i.namespace() == 1,
          opens_invariants [ 1int ]
        {
            open_local_invariant!(&i => inner => {
                test_inside_open(); // FAILS
            });
        }

    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file! {
    #[test] opens_invariants_wrong_type verus_code! {
        fn stuff6(x: &mut u8)
          opens_invariants [ true ]
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant mask must be type `int`")
}

test_verify_one_file! {
    #[test] opens_invariants_private_fn verus_code! {
        spec fn some_inv() -> int { 5 }

        pub fn test(x: &mut u8)
          opens_invariants [ some_inv() ]
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "in `opens_invariants` clause of public function, cannot refer to private function")
}

test_verify_one_file! {
    #[test] opens_invariants_mode verus_code! {
        fn exec_int_fn() -> int {
            loop { }
        }

        fn test()
            opens_invariants [ exec_int_fn() ]
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `test_crate::exec_int_fn` with mode exec")
}

test_verify_one_file! {
    #[test] opens_invariants_trait_method_impl verus_code! {
        trait Tr {
            fn stuff()
                opens_invariants none;
        }
        struct X {}
        impl Tr for X {
            fn stuff()
                opens_invariants any;
        }
    } => Err(err) => assert_vir_error_msg(err, "trait method implementation cannot declare an `opens_invariants` spec")
}

test_verify_one_file! {
    #[test] opens_invariants_trait_method_impl2 verus_code! {
        use vstd::invariant::*;

        struct B { }
        impl InvariantPredicate<(), u8> for B {
            open spec fn inv(k: (), v: u8) -> bool { true }
        }

        trait Tr {
            fn stuff(Tracked(i): Tracked<LocalInvariant<(), u8, B>>)
                opens_invariants none;
        }
        struct X {}
        impl Tr for X {
            fn stuff(Tracked(i): Tracked<LocalInvariant<(), u8, B>>) {
                open_local_invariant!(&i => inner => {
                });
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot show invariant namespace is in the mask given by the scope")
}

test_verify_one_file! {
    #[test] opens_invariants_trait_method_impl3 verus_code! {
        use vstd::invariant::*;

        struct B { }
        impl InvariantPredicate<(), u8> for B {
            open spec fn inv(k: (), v: u8) -> bool { true }
        }

        trait Tr {
            proof fn stuff(tracked credit: OpenInvariantCredit, tracked i: LocalInvariant<(), u8, B>);
        }
        struct X {}
        impl Tr for X {
            proof fn stuff(tracked credit: OpenInvariantCredit, tracked i: LocalInvariant<(), u8, B>) {
                open_local_invariant_in_proof!(credit => &i => inner => {
                });
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot show invariant namespace is in the mask given by the scope")
}

test_verify_one_file! {
    #[test] opens_invariants_trait_method_impl4 verus_code! {
        use vstd::invariant::*;

        struct B { }
        impl InvariantPredicate<(), u8> for B {
            open spec fn inv(k: (), v: u8) -> bool { true }
        }

        trait Tr {
            fn stuff_open_none()
                opens_invariants none;

            fn stuff_open_any()
                opens_invariants any;

            proof fn stuff_open_mid(x: int, y: int)
                opens_invariants [y];
        }

        struct X {}
        impl Tr for X {
            fn stuff_open_none() { }
            fn stuff_open_any() { }
            proof fn stuff_open_mid(j: int, r: int) { }
        }

        fn test_generic1<T: Tr>()
            opens_invariants none
        {
            T::stuff_open_none(); // ok
        }

        fn test_generic2<T: Tr>()
            opens_invariants none
        {
            T::stuff_open_any(); // FAILS
        }

        proof fn test_generic3<T: Tr>(x: int, y: int)
            opens_invariants [x]
        {
            T::stuff_open_mid(x, y); // FAILS
        }

        fn test_specific1()
            opens_invariants none
        {
            X::stuff_open_none(); // ok
        }

        fn test_specific2()
            opens_invariants none
        {
            X::stuff_open_any(); // FAILS
        }

        proof fn test_specific3(x: int, y: int)
            opens_invariants [x]
        {
            X::stuff_open_mid(x, y); // FAILS
        }

        proof fn test_specific4(x: int, y: int)
            opens_invariants [x, y]
        {
            X::stuff_open_mid(x, y); // ok
        }

        proof fn test_specific5(x: int, y: int)
            opens_invariants [y]
        {
            X::stuff_open_mid(y, x); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_file! {
    #[test] opens_invariants_trait_method_impl5 verus_code! {
        use vstd::prelude::*;

        proof fn open_me(x: int)
            opens_invariants [x]
        { }

        trait Tr {
            proof fn stuff_open_none(a: int, b: int)
                opens_invariants [a];
        }

        struct X { }

        impl Tr for X {
            proof fn stuff_open_none(b: int, a: int) {
                open_me(b);
            }
        }

        struct Y { }

        impl Tr for Y {
            proof fn stuff_open_none(b: int, a: int) {
                open_me(a); // FAILS
            }
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    #[test] local_invariant_non_termination_into_inner_issue1102 ["exec_allows_no_decreases_clause"] => verus_code!{
        use vstd::invariant::*;

        #[verifier::external_body]
        tracked struct X { }

        #[verifier::external_body]
        proof fn no_dupes(tracked x: X, tracked y: X)
            ensures false
        {
        }

        struct Pred { }
        impl InvariantPredicate<(), X> for Pred {
            open spec fn inv(k: (), v: X) -> bool { true }
        }

        #[allow(unreachable_code)]
        fn stuff(tracked inv: LocalInvariant<(), X, Pred>)
        {
            open_local_invariant!(&inv => x1 => {
                let tracked x2 = inv.into_inner(); // FAILS
                proof {
                    no_dupes(x1, x2);
                    assert(false);
                }

                loop { }
            });
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    #[test] inv_typ_invariants ["exec_allows_no_decreases_clause"] => verus_code!{
        use vstd::invariant::*;

        #[allow(unreachable_code)]
        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            open_local_invariant!(&i => inner => {
                assert(inner <= 255);
                loop {
                    assert(inner <= 255);
                }
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] switching_inv_to_a_different_const_should_still_use_original_const verus_code!{
        use vstd::invariant::*;

        struct Pred { }
        impl InvariantPredicate<u8, u8> for Pred {
            open spec fn inv(k: u8, v: u8) -> bool {
                k == v
            }
        }

        pub fn X(Tracked(i): Tracked<AtomicInvariant<u8, u8, Pred>>) {
            let tracked mut i = i;
            open_atomic_invariant!(&i => inner => {
                proof {
                    inner = 7u8;
                    i = AtomicInvariant::new(7u8, 7u8, 1337);
                    assert(i.inv(inner));
                }
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot show invariant holds at end of block")
}

test_verify_one_file! {
    #[test] traits_in_sig_issue1304 verus_code!{
        use vstd::invariant::*;

        trait T {
            spec fn namespace() -> int;
            fn f(&self) opens_invariants [ Self::namespace() ];
        }

        struct P {}
        impl InvariantPredicate<(), ()> for P {
            closed spec fn inv(k: (), v: ()) -> bool { true }
        }

        struct S {
            inv: AtomicInvariant<(), (), P>,
        }

        impl T for S {
            spec fn namespace() -> int { 5 }
            fn f(&self) {
                open_atomic_invariant!(&self.inv => inner => {});
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot show invariant namespace is in the mask given by the scope")
}

test_verify_one_file! {
    #[test] opens_invariants_set verus_code!{
        use vstd::invariant::*;
        use vstd::iset::*;

        struct P {}
        impl InvariantPredicate<(), ()> for P {
            closed spec fn inv(k: (), v: ()) -> bool { true }
        }

        proof fn a(tracked credit1: OpenInvariantCredit,
                   tracked credit2: OpenInvariantCredit,
                   tracked inv1: AtomicInvariant<(), (), P>,
                   tracked inv2: AtomicInvariant<(), (), P>,
                   s: ISet<int>)
            requires
                !s.contains(inv1.namespace()),
                !s.contains(inv2.namespace()),
                inv1.namespace() != inv2.namespace(),
            opens_invariants
                any
        {
            open_atomic_invariant_in_proof!(credit1 => &inv1 => inner => {
                b(s);
                open_atomic_invariant_in_proof!(credit2 => &inv2 => inner => {
                    b(s);
                });
            });
        }

        proof fn b(s: ISet<int>)
            opens_invariants s
        {
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] opens_invariants_set_fails verus_code!{
        use vstd::invariant::*;
        use vstd::iset::*;

        struct P {}
        impl InvariantPredicate<(), ()> for P {
            closed spec fn inv(k: (), v: ()) -> bool { true }
        }

        proof fn a(tracked credit: OpenInvariantCredit,
                   tracked inv: AtomicInvariant<(), (), P>,
                   s: ISet<int>)
            opens_invariants
                any
        {
            open_atomic_invariant_in_proof!(credit => &inv => inner => {
                b(s);
            });
        }

        proof fn b(s: ISet<int>)
            opens_invariants s
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "callee may open invariants disallowed at call-site")
}

test_verify_one_file! {
    #[test] local_inv_lifetime_checking verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            open_local_invariant!(&l => i => {
                proof { consume(l); }
            });
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `l` because it is borrowed")
}

test_verify_one_file! {
    #[test] local_inv_lifetime_checking2 verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            open_local_invariant!(&l => i => {
                proof { consume(l); }
                loop { }
            });
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `l` because it is borrowed")
}

test_verify_one_file! {
    #[test] local_inv_lifetime_checking3 verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        #[verifier::exec_allows_no_decreases_clause]
        fn consume_and_never<A>(a: A) -> ! { loop { } }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            open_local_invariant!(&l => i => {
                consume_and_never(Tracked::<LocalInvariant<(), X, P>>(l));
            });
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `l` because it is borrowed")
}

test_verify_one_file! {
    #[test] local_inv_lifetime_checking4 verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }
        fn never_return() -> ! { loop { } }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            open_local_invariant!(&l => i => {
                proof { consume(l); }
                never_return();
            });
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `l` because it is borrowed")
}

test_verify_one_file! {
    #[test] local_inv_lifetime_checking5 verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }

        #[verifier::exec_allows_no_decreases_clause]
        fn never_return() -> !
            opens_invariants none
            no_unwind
        { loop { } }

        #[allow(unreachable_code)]
        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>, tracked x1: X) {
            open_local_invariant!(&l => i => {
                never_return();
                proof { consume(x1); consume(x1); }
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] credit_ok verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;
        fn test() {
            let tracked x = create_open_invariant_credit();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] credit_bad_proof_fn verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;
        proof fn test_proof_fn() {
            let tracked x = create_open_invariant_credit();
        }
    } => Err(err) => assert_vir_error_msg(err, "creating an invariant credit in potentially-unbounded ghost code")
}

test_verify_one_file! {
    #[test] credit_bad_proof_closure verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;
        fn test_proof_closure() {
            let tracked x = proof_fn|| {
                let tracked x = create_open_invariant_credit();
            };
        }
    } => Err(err) => assert_vir_error_msg(err, "creating an invariant credit in potentially-unbounded ghost code")
}

test_verify_one_file! {
    #[test] credit_bad_proof_closure_in_proof_fn verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;
        proof fn test_proof_closure_in_proof_fn() {
            let tracked x = proof_fn|| {
                let tracked x = create_open_invariant_credit();
            };
        }
    } => Err(err) => assert_vir_error_msg(err, "creating an invariant credit in potentially-unbounded ghost code")
}

test_verify_one_file! {
    #[test] credit_bad_proof_loop verus_code!{
        use vstd::prelude::*;
        use vstd::invariant::*;
        fn test_proof_loop() {
            proof {
                let mut i: int = 0;
                while i < 10
                    decreases 10 - i,
                {
                    let tracked x = create_open_invariant_credit();
                    i = i + 1;
                }
            };
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use loop in proof or spec mode")
    //} => Err(err) => assert_vir_error_msg(err, "creating an invariant credit in potentially-unbounded ghost code")
}

test_both! {
    ghost_inv_arg_in_exec ghost_inv_arg_in_exec_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            // The invariant argument is ghost code, even in an exec-mode `open_atomic_invariant!`
            open_atomic_invariant!(if 1int + 1 == 2 { &i } else { &i } => inner => {
            });
        }
    } => Ok(())
}

// Using open_atomic_invariant_begin / open_local_invariant_begin / open_invariant_end directly

test_both! {
    prim_basic prim_basic_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.inv(0),
        {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, mut inner) = open_atomic_invariant_begin(credit, &i);
            proof { inner = 0u8; }
            proof { open_invariant_end(guard, inner); }
            let x: u8 = 5;
        }
    } => Ok(())
}

test_both! {
    prim_basic_fails prim_basic_fails_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.inv(0),
        {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof { open_invariant_end(guard, 1u8); } // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_both! {
    prim_assumes_inv prim_assumes_inv_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                forall |k: A, v: u8| B::inv(k, v) <==> v == 7,
        {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            assert(inner == 7);
            proof { open_invariant_end(guard, inner); }
            assert(false); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_both! {
    prim_in_proof_fn prim_in_proof_fn_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            requires
                i.inv(0),
            opens_invariants any
        {
            let tracked (guard, mut inner) = open_atomic_invariant_begin(credit, i);
            inner = 0u8;
            open_invariant_end(guard, inner);
        }
    } => Ok(())
}

test_both! {
    prim_in_proof_fn_fails prim_in_proof_fn_fails_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let tracked (guard, mut inner) = open_atomic_invariant_begin(credit, i);
            inner = 0u8;
            open_invariant_end(guard, inner); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot show invariant holds at end of block")
}

test_both! {
    prim_tail_proof_block prim_tail_proof_block_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof { open_invariant_end(guard, inner) }
        }
    } => Ok(())
}

test_both! {
    prim_mask prim_mask_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit1 = create_open_invariant_credit();
            let tracked credit2 = create_open_invariant_credit();
            let tracked (guard1, inner1) = open_atomic_invariant_begin(credit1, &i);
            let tracked (guard2, inner2) = open_atomic_invariant_begin(credit2, &i); // FAILS
            proof { open_invariant_end(guard2, inner2); }
            proof { open_invariant_end(guard1, inner1); }
        }
    } => Err(err) => assert_vir_error_msg(err, "possible invariant collision")
}

test_both! {
    prim_mask_restored prim_mask_restored_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit1 = create_open_invariant_credit();
            let tracked credit2 = create_open_invariant_credit();
            let tracked (guard1, inner1) = open_atomic_invariant_begin(credit1, &i);
            proof { open_invariant_end(guard1, inner1); }
            let tracked (guard2, inner2) = open_atomic_invariant_begin(credit2, &i);
            proof { open_invariant_end(guard2, inner2); }
        }
    } => Ok(())
}

test_both! {
    prim_mask_callee prim_mask_callee_local verus_code! {
        use vstd::invariant::*;

        proof fn opens_any() opens_invariants any { }

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof { opens_any(); } // FAILS
            proof { open_invariant_end(guard, inner); }
            proof { opens_any(); }
        }
    } => Err(err) => assert_vir_error_msg(err, "callee may open invariants")
}

test_both! {
    prim_nested prim_nested_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>, Tracked(j): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.namespace() != j.namespace(),
        {
            let tracked credit1 = create_open_invariant_credit();
            let tracked credit2 = create_open_invariant_credit();
            let tracked (guard1, inner1) = open_atomic_invariant_begin(credit1, &i);
            let tracked (guard2, inner2) = open_atomic_invariant_begin(credit2, &j);
            proof { open_invariant_end(guard2, inner2); }
            proof { open_invariant_end(guard1, inner1); }
        }
    } => Ok(())
}

test_both! {
    prim_nested_one_proof_block prim_nested_one_proof_block_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>, Tracked(j): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.namespace() != j.namespace(),
        {
            let tracked credit1 = create_open_invariant_credit();
            let tracked credit2 = create_open_invariant_credit();
            let tracked credit3 = create_open_invariant_credit();
            let tracked (guard1, inner1) = open_atomic_invariant_begin(credit1, &i);
            let tracked (guard2, inner2) = open_atomic_invariant_begin(credit2, &j);
            proof {
                open_invariant_end(guard2, inner2);
                // open and close another invariant inside the proof block
                let tracked (guard3, inner3) = open_atomic_invariant_begin(credit3, &j);
                open_invariant_end(guard3, inner3);
                open_invariant_end(guard1, inner1);
            }
        }
    } => Ok(())
}

test_both! {
    prim_bad_nesting prim_bad_nesting_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>, Tracked(j): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.namespace() != j.namespace(),
        {
            let tracked credit1 = create_open_invariant_credit();
            let tracked credit2 = create_open_invariant_credit();
            let tracked (guard1, inner1) = open_atomic_invariant_begin(credit1, &i);
            let tracked (guard2, inner2) = open_atomic_invariant_begin(credit2, &j);
            proof { open_invariant_end(guard1, inner1); }
            proof { open_invariant_end(guard2, inner2); }
        }
    } => Err(err) => assert_vir_error_msg(err, "`open_invariant_end` does not close the most recently opened invariant")
}

test_both! {
    prim_not_closed prim_not_closed_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant opened here is not closed in the same block")
}

test_both! {
    prim_closed_in_other_block prim_closed_in_other_block_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            if true {
                proof { open_invariant_end(guard, inner); }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`open_invariant_end` has no matching statement opening the invariant in the same block")
}

test_both! {
    prim_closed_in_nested_proof_block prim_closed_in_nested_proof_block_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof {
                if true {
                    open_invariant_end(guard, inner);
                }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`open_invariant_end` has no matching statement opening the invariant in the same block")
}

test_both! {
    prim_end_without_begin prim_end_without_begin_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, i);
            {
                open_invariant_end(guard, inner);
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`open_invariant_end` has no matching statement opening the invariant in the same block")
}

test_both! {
    prim_begin_not_let prim_begin_not_let_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let tracked pair = open_atomic_invariant_begin(credit, i);
            open_invariant_end(pair.0, pair.1);
        }
    } => Err(err) => assert_vir_error_msg(err, "the first argument to `open_invariant_end` must be a variable holding the guard")
}

test_both! {
    prim_begin_nested_expr prim_begin_nested_expr_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let tracked (guard, inner) = { open_atomic_invariant_begin(credit, i) };
            open_invariant_end(guard, inner);
        }
    } => Err(err) => assert_vir_error_msg(err, "the result of opening an invariant must be bound directly")
}

test_both! {
    prim_ghost_guard prim_ghost_guard_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let ghost (guard, inner) = open_atomic_invariant_begin(credit, i);
        }
    } => Err(err) => assert_vir_error_msg(err, "the guard and value obtained by opening an invariant must be `tracked`")
}

test_both! {
    prim_mut_guard prim_mut_guard_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let tracked (mut guard, inner) = open_atomic_invariant_begin(credit, i);
            open_invariant_end(guard, inner);
        }
    } => Ok(())
}

test_both! {
    prim_wrong_value_type prim_wrong_value_type_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, i);
            open_invariant_end(guard, 5u16);
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_both! {
    prim_spec_mode prim_spec_mode_local verus_code! {
        use vstd::invariant::*;

        pub open spec fn X<A, B: InvariantPredicate<A, u8>>(credit: OpenInvariantCredit, i: AtomicInvariant<A, u8, B>) -> bool {
            let (guard, inner) = open_atomic_invariant_begin(credit, &i);
            true
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot open invariant in spec mode")
}

test_both! {
    prim_return_early prim_return_early_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            if true {
                return;
            }
            proof { open_invariant_end(guard, inner); }
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_both! {
    prim_return_after_close prim_return_after_close_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof { open_invariant_end(guard, inner); }
            if true {
                return;
            }
        }
    } => Ok(())
}

test_both! {
    prim_guard_moved prim_guard_moved_local verus_code! {
        use vstd::invariant::*;

        proof fn consume<A>(tracked a: A) { }

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof { consume(guard); }
            proof { open_invariant_end(guard, inner); }
        }
    } => Err(err) => assert_rust_error_msg_any(err, "moved value: `guard`")
}

test_verify_one_file_with_options! {
    #[test] prim_infinite_loop_after_close ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof { open_invariant_end(guard, inner); }
            loop { }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] prim_atomic_non_atomic_op verus_code! {
        use vstd::invariant::*;

        pub fn exec_fn() opens_invariants none no_unwind { }

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            exec_fn();
            proof { open_invariant_end(guard, inner); }
        }
    } => Err(err) => assert_vir_error_msg(err, "open_atomic_invariant cannot contain non-atomic operations")
}

test_verify_one_file! {
    #[test] prim_atomic_non_atomic_op_after_close verus_code! {
        use vstd::invariant::*;

        pub fn exec_fn() opens_invariants none no_unwind { }

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            exec_fn();
            let tracked (guard, inner) = open_atomic_invariant_begin(credit, &i);
            proof { open_invariant_end(guard, inner); }
            exec_fn();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] prim_local_non_atomic_op verus_code! {
        use vstd::invariant::*;

        pub fn exec_fn() opens_invariants none no_unwind { }

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            exec_fn();
            exec_fn();
            proof { open_invariant_end(guard, inner); }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] prim_local_lifetime verus_code! {
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }

        fn exec_fn() opens_invariants none no_unwind { }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, i) = open_local_invariant_begin(credit, &l);
            exec_fn();
            proof { consume(l); }
            exec_fn();
            proof { open_invariant_end(guard, i); }
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `l` because it is borrowed")
}

test_verify_one_file_with_options! {
    #[test] prim_local_lifetime_nonterminating ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }

        fn exec_fn() opens_invariants none no_unwind { }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, i) = open_local_invariant_begin(credit, &l);
            proof { consume(l); }
            loop { exec_fn(); }
            proof { open_invariant_end(guard, i); }
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `l` because it is borrowed")
}

test_verify_one_file! {
    #[test] prim_local_lifetime_after_close verus_code! {
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }

        fn exec_fn() opens_invariants none no_unwind { }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, i) = open_local_invariant_begin(credit, &l);
            exec_fn();
            proof { open_invariant_end(guard, i); }
            exec_fn();
            proof { consume(l); }
            exec_fn();
        }
    } => Ok(())
}

test_both! {
    prim_move_pair prim_move_pair_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            requires
                i.inv(0),
            opens_invariants any
        {
            let tracked pair = open_atomic_invariant_begin(credit, i);
            let tracked pair2 = pair;
            let tracked (guard, inner) = pair2;
            let tracked guard2 = guard;
            open_invariant_end(guard2, inner);
        }
    } => Ok(())
}

test_both! {
    prim_assign_form prim_assign_form_local verus_code! {
        use vstd::invariant::*;

        pub proof fn X<A, B: InvariantPredicate<A, u8>>(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<A, u8, B>)
            opens_invariants any
        {
            let tracked pair;
            pair = open_atomic_invariant_begin(credit, i);
            let tracked guard;
            let tracked (g, inner) = pair;
            guard = g;
            open_invariant_end(guard, inner);
        }
    } => Ok(())
}

test_both! {
    prim_assign_form_fails prim_assign_form_fails_local verus_code! {
        use vstd::invariant::*;

        tracked struct X { ghost u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { v.u == 0 }
        }

        pub proof fn test(tracked credit: OpenInvariantCredit, tracked i: &AtomicInvariant<(), X, P>)
            opens_invariants any
        {
            let tracked pair;
            pair = open_atomic_invariant_begin(credit, i);
            let tracked (g, mut inner) = pair;
            inner.u = 1;
            open_invariant_end(g, inner); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_both! {
    prim_exec_begin_in_proof_block prim_exec_begin_in_proof_block_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.inv(0),
        {
            let tracked credit = create_open_invariant_credit();
            let tracked pair;
            proof { pair = open_atomic_invariant_begin(credit, &i); }
            let x: u8 = 5;
            proof {
                let tracked (guard, inner) = pair;
                open_invariant_end(guard, inner);
            }
        }
    } => Ok(())
}

test_both! {
    prim_moved_guard_wrong_order prim_moved_guard_wrong_order_local verus_code! {
        use vstd::invariant::*;

        pub fn X<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<AtomicInvariant<A, u8, B>>, Tracked(j): Tracked<AtomicInvariant<A, u8, B>>)
            requires
                i.namespace() != j.namespace(),
        {
            let tracked credit1 = create_open_invariant_credit();
            let tracked credit2 = create_open_invariant_credit();
            let tracked (guard1, inner1) = open_atomic_invariant_begin(credit1, &i);
            let tracked (guard2, inner2) = open_atomic_invariant_begin(credit2, &j);
            let tracked g = guard1;
            proof { open_invariant_end(g, inner1); }
            proof { open_invariant_end(guard2, inner2); }
        }
    } => Err(err) => assert_vir_error_msg(err, "`open_invariant_end` does not close the most recently opened invariant")
}

test_verify_one_file! {
    #[test] prim_local_lifetime_moved_guard verus_code! {
        use vstd::invariant::*;

        tracked struct X { u: u64 }

        struct P {}
        impl InvariantPredicate<(), X> for P {
            closed spec fn inv(k: (), v: X) -> bool { true }
        }

        proof fn consume<A>(tracked a: A) { }

        fn exec_fn() opens_invariants none no_unwind { }

        fn hello(Tracked(l): Tracked<LocalInvariant<(), X, P>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked pair;
            proof { pair = open_local_invariant_begin(credit, &l); }
            exec_fn();
            proof { consume(l); }
            proof {
                let tracked (guard, i) = pair;
                open_invariant_end(guard, i);
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `l` because it is borrowed")
}

test_verify_one_file! {
    #[test] prim_unwind_in_region verus_code! {
        use vstd::invariant::*;

        fn might_unwind() opens_invariants none { }

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            might_unwind(); // FAILS
            proof { open_invariant_end(guard, inner); }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] prim_unwind_in_region_msg verus_code! {
        use vstd::invariant::*;

        fn might_unwind() opens_invariants none { }

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            might_unwind();
            proof { open_invariant_end(guard, inner); }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot show this call will not unwind")
}

test_verify_one_file! {
    #[test] prim_unwind_outside_region_ok verus_code! {
        use vstd::invariant::*;

        fn might_unwind() opens_invariants none { }

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            might_unwind();
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            proof { open_invariant_end(guard, inner); }
            might_unwind();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] prim_unwind_in_closure_in_region_ok verus_code! {
        use vstd::invariant::*;

        fn might_unwind() opens_invariants none { }

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            let f = || { might_unwind(); return 5u8; };
            proof { open_invariant_end(guard, inner); }
            f();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] prim_break_out_of_region verus_code! {
        use vstd::invariant::*;

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>, b: bool) {
            loop {
                let tracked credit = create_open_invariant_credit();
                let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
                if b {
                    break;
                }
                proof { open_invariant_end(guard, inner); }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_verify_one_file! {
    #[test] prim_continue_out_of_region verus_code! {
        use vstd::invariant::*;

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>, b: bool) {
            loop {
                let tracked credit = create_open_invariant_credit();
                let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
                if b {
                    continue;
                }
                proof { open_invariant_end(guard, inner); }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_verify_one_file! {
    #[test] prim_loop_inside_region_ok verus_code! {
        use vstd::invariant::*;

        fn no_unwind_fn() opens_invariants none no_unwind { }

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>, b: bool) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            let mut j: u64 = 0;
            while j < 10
                decreases 10 - j
            {
                no_unwind_fn();
                if b {
                    break;
                }
                j = j + 1;
                if j == 5 {
                    continue;
                }
            }
            proof { open_invariant_end(guard, inner); }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] prim_return_in_region verus_code! {
        use vstd::invariant::*;

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>, b: bool) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            if b {
                return;
            }
            proof { open_invariant_end(guard, inner); }
        }
    } => Err(err) => assert_vir_error_msg(err, "invariant block might exit early")
}

test_verify_one_file! {
    #[test] prim_nonterminating_region_ok verus_code! {
        use vstd::invariant::*;

        #[verifier::exec_allows_no_decreases_clause]
        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) {
            let tracked credit = create_open_invariant_credit();
            let tracked (guard, inner) = open_local_invariant_begin(credit, &i);
            loop { }
            proof { open_invariant_end(guard, inner); }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] prim_mismatched_guard_via_move verus_code! {
        use vstd::invariant::*;

        fn test<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>, Tracked(j): Tracked<LocalInvariant<A, u8, B>>)
            requires i.namespace() != j.namespace(),
        {
            let tracked credit1 = create_open_invariant_credit();
            let tracked credit2 = create_open_invariant_credit();
            let tracked (guard1, inner1) = open_local_invariant_begin(credit1, &i);
            let tracked (guard2, inner2) = open_local_invariant_begin(credit2, &j);
            let tracked g;
            proof { g = guard1; }
            proof { open_invariant_end(g, inner2); }
            proof { open_invariant_end(guard2, inner1); }
        }
    } => Err(err) => assert_vir_error_msg(err, "`open_invariant_end` does not close the most recently opened invariant")
}

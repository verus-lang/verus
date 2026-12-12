#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] closed_view_issue1728 verus_code! {
        use vstd::prelude::*;

        mod a {
            use vstd::prelude::*;

            pub struct A;

            impl View for A {
                type V = nat;

                closed spec fn view(&self) -> Self::V { 42 }
            }
        }

        proof fn test(a1: a::A, a2: a::A) {
            assert(a1@ == a2@) by (compute);
        }
    } => Ok(err) => {
        assert_eq!(
            err.warnings.iter().filter(|w| w.message.contains("failed to simplify expression")).count(),
            1,
        );
    }
}

test_verify_one_file! {
    #[test] closed_string_view_compute_fails verus_code! {
        use vstd::prelude::*;

        proof fn test(left: &String, right: &String) {
            assert(left@ == right@) by (compute); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] closed_string_view_compute_fallback verus_code! {
        use vstd::prelude::*;

        proof fn test(left: &String, right: &String)
            requires left@ == right@,
        {
            assert(left@ == right@) by (compute);
        }
    } => Ok(err) => {
        assert_eq!(
            err.warnings.iter().filter(|w| w.message.contains("failed to simplify expression")).count(),
            1,
        );
    }
}

test_verify_one_file! {
    #[test] closed_generic_method_compute_fallback verus_code! {
        mod inner {
            use vstd::prelude::*;

            pub struct S<T> { pub value: T }

            pub trait Identity<A> {
                spec fn identity<B>(&self, b: B) -> (A, B);
            }

            impl<T> Identity<T> for S<T> {
                closed spec fn identity<U>(&self, u: U) -> (T, U) { (self.value, u) }
            }
        }

        use inner::*;

        proof fn test(s: &S<u64>, x: u32)
            requires s.identity(x) == (3u64, x),
        {
            assert(s.identity(add(x, 0)) == (3u64, x)) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] bit_vectors verus_code! {

        spec fn shifter(x: u64, amt: usize) -> u64
            decreases amt
        {
            if amt == 0 { x } else { shifter(x << 1, (amt - 1) as usize) }
        }

        const one32: u32 = 1;
        const two32: u32 = 2;
        const two_to_31: u32 = 0x8000_0000;
        const one64: u64 = 1;
        const two64: u64 = 2;
        fn test(x: u64) {
            assert(!sub(0i32,1) == 0) by (compute_only);
            assert(!sub(0i32,2) == 1) by (compute_only);
            assert(!one32 == 0xFFFF_FFFE) by (compute_only);
            assert(!two32 == 0xFFFF_FFFD) by (compute_only);
            assert(!one64 == 0xFFFF_FFFF_FFFF_FFFE) by (compute_only);
            assert(!two64 == 0xFFFF_FFFF_FFFF_FFFD) by (compute_only);
            assert(one32 ^ two32 == 3) by (compute_only);
            assert(two32 ^ one32 == 3) by (compute_only);
            assert(one32 & two32 == 0) by (compute_only);
            assert(one32 | two32 == 3) by (compute_only);
            assert(one32 << 3 == 8) by (compute_only);
            assert(two32 << 3 == 16) by (compute_only);
            assert(one32 >> 1 == 0) by (compute_only);
            assert(two32 >> 1 == 1) by (compute_only);
            assert(two32 >> 2 == 0) by (compute_only);
            assert(two_to_31 >> 1 == 0x4000_0000) by (compute_only);
            assert(two_to_31 << 1 == 0) by (compute_only);
            assert(sub(0i32,1) << 3 == -8) by (compute_only);
            assert(x ^ x == 0) by (compute_only);
            assert(x & x == x) by (compute_only);
            assert(0 & x == 0) by (compute_only);
            assert(x & 0 == 0) by (compute_only);
            assert(0 | x == x) by (compute_only);
            assert(x | 0 == x) by (compute_only);
            assert(x | x == x) by (compute_only);
            assert(shifter(1, 10) == 1024) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] arith verus_code! {
        proof fn test(x: int) {
            assert((7 + 7 * 2 > 20) && (22 - 5 <= 10 * 10)) by (compute_only);
            assert(x + 0 == x) by (compute_only);
            assert(0 + x == x) by (compute_only);
            assert(x - 0 == x) by (compute_only);
            assert(x * 1 == x) by (compute_only);
            assert(1 * x == x) by (compute_only);
            assert(x * 0 == 0) by (compute_only);
            assert(0 * x == 0) by (compute_only);
            assert(x - x == 0) by (compute_only);
            assert(x / 1 == x) by (compute_only);
            assert(x % 1 == 0) by (compute_only);

            // Make sure we've implemented Euclidean div and mod
            assert( 8int /  3 == 2) by (compute_only);
            assert( 8int / -3 == -2) by (compute_only);
            assert(-8int /  3 == -3) by (compute_only);
            assert(-8int / -3 == 3) by (compute_only);

            assert( 1int /  2 == 0) by (compute_only);
            assert( 1int / -2 == 0) by (compute_only);
            assert(-1int /  2 == -1) by (compute_only);
            assert(-1int / -2 == 1) by (compute_only);

            assert( 8int %  3 == 2) by (compute_only);
            assert( 8int % -3 == 2) by (compute_only);
            assert(-8int %  3 == 1) by (compute_only);
            assert(-8int % -3 == 1) by (compute_only);

            assert( 1int %  2 == 1) by (compute_only);
            assert( 1int % -2 == 1) by (compute_only);
            assert(-1int %  2 == 1) by (compute_only);
            assert(-1int % -2 == 1) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] if_then_else verus_code! {

        proof fn test() {
            assert(9int == if 7 > 3 { 9int } else { 5 }) by (compute_only);
            assert(if true { true } else { false }) by (compute_only);
            assert(if !true { false } else { true }) by (compute_only);
            assert(if !!true { true } else { false }) by (compute_only);
            assert(9int == if (7 + 7 * 2 > 20) { 7int + 2 } else { 22 - 5 + 10*10 }) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] if_equality_branches_agree verus_code! {
        proof fn test(c: bool) {
            assert((if c { 1int } else { 2int }) == (if c { 1int } else { 2int })) by(compute_only);
            assert((if c { 1int } else { 2int }) != (if c { 3int } else { 4int })) by(compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] if_equality_compute_only_then_matches verus_code! {
        proof fn test() ensures false {
            let c = true;
            assert((if c { 1int } else { 2int }) != (if c { 1int } else { 3int })) by(compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] quantifier_kind_inequality_compute_only verus_code! {
        spec fn p(x: int) -> bool { x > 0 }

        proof fn test() ensures false {
            let b = true;
            // Both quantifiers are true, despite their different kinds.
            assert((forall|x: int| #[trigger] p(x) || b)
                != (exists|x: int| #[trigger] p(x) || b)) by (compute_only); // FAILS
            assert(p(1));
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] quantifier_body_inequality_compute_only verus_code! {
        spec fn p(x: int) -> bool { x > 0 }

        proof fn test() ensures false {
            // The bodies differ pointwise, but both universal quantifiers are false.
            assert((forall|x: int| if #[trigger] p(x) { true } else { false })
                != (forall|x: int| if #[trigger] p(x) { false } else { true }))
                by (compute_only); // FAILS
            assert(!(if p(1) { false } else { true }));
            assert(!(if p(0) { true } else { false }));
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] quantifier_exists_body_inequality_compute_only verus_code! {
        spec fn p(x: int) -> bool { x > 0 }

        proof fn test() ensures false {
            // The bodies differ pointwise, but both existential quantifiers are true.
            assert((exists|x: int| if #[trigger] p(x) { true } else { false })
                != (exists|x: int| if #[trigger] p(x) { false } else { true }))
                by (compute_only); // FAILS
            assert(if p(1) { true } else { false });
            assert(if p(0) { false } else { true });
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] lets verus_code! {

        fn test() {
            assert({
                let x = true;
                x
            }) by (compute_only);

            assert({
                let x:int = 7;
                x > 4
            }) by (compute_only);

            assert({
                let x:int = 7;
                let y:int = 14;
                x + y > 20
            }) by (compute_only);

            assert({
                let x:int = 7;
                let y:int = x + 1;
                x + y == 15
            }) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] lets_bad verus_code! {

        spec fn f(n:nat) -> nat {
            n + 1
        }

        fn test() {
            assert({
                let x = 4;
                let r1 = f(x);
                let x = 5;
                let r2 = f(x);
                r1 == r2
            }) by (compute_only);     // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "expression simplifies to false")
}

test_verify_one_file! {
    #[test] datatype verus_code! {
        use vstd::prelude::*;

        fn test(x: u64) {
            assert(match Option::Some(true) {
                Option::Some(b) => b,
                _ => 10 > 20,
            }) by (compute_only);

            assert(match Option::Some(false) {
                Option::Some(b) => !b,
                _ => 10 > 20,
            }) by (compute_only);

            assert(match Option::<bool>::None {
                Option::Some(_) => false,
                _ => 20 > 10,
            }) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] enum_variant_checked_on_field_access verus_code! {
        enum E { A(int), B(u8) }

        proof fn in_range(x: u8) ensures x <= 255 {}

        proof fn test() ensures false {
            assert((E::A(300))->B_0 == 300) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] tuples verus_code! {
        spec fn mk_tuple() -> (u32, u32, u64, bool) {
            (42, 330, 0x1_0000_0000, false)
        }

        fn test() {
            assert(mk_tuple().0 == 42) by (compute_only);
            assert(mk_tuple().1 == 330) by (compute_only);
            assert(mk_tuple().2 - 0xFFFF_FFFF == 1) by (compute_only);
            assert(!mk_tuple().3) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] structs verus_code! {
        struct Example {
            u1: u32,
            u2: u64,
            b: bool,
        }

        fn test(e: Example) {
            assert(e.u1 == e.u1) by (compute_only);
            assert(e.u2 == e.u2) by (compute_only);
            assert(e.b == e.b) by (compute_only);

            assert({
                #[verifier::spec]
                let e1 = Example { u1: 42, u2: 0x1_0000_0000, b: false };
                e1.u1 > 5
            }) by (compute_only);
            assert({
                #[verifier::spec]
                let e1 = Example { u1: 42, u2: 0x1_0000_0000, b: false };
                e1.u2 == 0x1_0000_0000
            }) by (compute_only);
            assert({
                #[verifier::spec]
                let e1 = Example { u1: 42, u2: 0x1_0000_0000, b: false };
                !e1.b
            }) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] ctor_field_order verus_code! {
        struct S { a: int, b: int }

        proof fn bad() ensures false {
            assert(S { a: 1, b: 2 } != S { b: 2, a: 1 }) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression simplifies to false")
}

test_verify_one_file! {
    #[test] closures verus_code! {

        fn test(x: u64) {
            assert((|x:int| x + 1)(5) == 6) by (compute_only);
            let y = 5;
            // This cannot use compute_only, since it relies on
            // z3 filling in the value of y
            assert((|x:int| x + y)(5) == 10) by (compute);
            assert({
                let y:int = 10;
                (|x:int| x + y)(5) == 15
            }) by (compute_only);
            assert((|x:int,y:int| x + y)(40, 2) == 42) by (compute_only);
        }

        spec fn call_it(f: spec_fn(int) -> int, arg: int) -> int {
            let y: int = 100;
            f(arg)
        }

        proof fn scoping_test() {
            assert({
                let y: int = 10;
                call_it(|x: int| x + y, 3) == 13
            }) by (compute_only);
        }

    } => Ok(())
}

test_verify_one_file! {
    #[test] closures_fail verus_code! {

        #[verifier(external_body)]
        spec fn call_it(f: spec_fn(int) -> int, arg: int) -> bool
        {
            true
        }

        fn test(x: u64) {
            assert({
                let f = |x:int| x + 7;
                call_it(f, 2)
            }) by (compute);   // FAILS
        }

    } => Err(err) => assert_vir_error_msg(err, "proof by computation that includes a closure literal that isn't applied")
}

test_verify_one_file! {
    #[test] choose_spec_function_arguments verus_code! {
        spec fn g(x: int) -> int { x }
        spec fn c(a: int) -> int { choose|x: int| #[trigger] g(x) == a }

        proof fn test() ensures false {
            assert(c(5) == c(6)) by (compute_only);
            assert(g(5) == 5);
            assert(g(6) == 6);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] residual_call_lambda_spec_function_arguments verus_code! {
        spec fn h(f: spec_fn(int) -> int, a: int) -> int { f(a) }

        proof fn lemma(f: spec_fn(int) -> int) ensures h(f, 5) == h(f, 6) {
            assert(h(f, 5) == h(f, 6)) by (compute_only);
        }

        proof fn test() ensures false {
            lemma(|x: int| x);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] choose_const_generic_spec_function_arguments verus_code! {
        spec fn g(x: int) -> int { x }
        spec fn c<const N: u64, const M: u64>(a: int) -> int {
            choose|x: int| #[trigger] g(x) == a + M as int
        }

        proof fn test<const N: u64>(a: int) {
            assert(c::<5, N>(a) == c::<N, N>(a)) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] residual_call_lambda_argument_inequality verus_code! {
        proof fn test(f: spec_fn(int) -> int)
            requires f(5) == f(6),
            ensures false,
        {
            assert(f(5) != f(6)) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] symbolic_spec_function_arguments verus_code! {
        spec fn g(x: int) -> int { x }
        spec fn c(a: int) -> int { choose|x: int| #[trigger] g(x) == a }
        spec fn h(f: spec_fn(int) -> int, a: int) -> int { f(a) }
        spec fn forward(a: int, x: int) -> int { a }

        proof fn test(x: int, f: spec_fn(int) -> int)
            requires f(5) == 9,
        {
            assert(g(5) == 5);
            assert(g(x) == x);
            assert(c(5) == 5) by (compute);
            assert(c(x) == x) by (compute);
            assert(c(5) == c(5)) by (compute_only);
            assert(forward(c(x), 6) == c(x)) by (compute_only);
            assert(h(f, 5) == 9) by (compute);
            assert(h(f, 1int + 4) == f(5)) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] choose_different_predicates_compute_only verus_code! {
        struct U;

        uninterp spec fn p(x: U) -> bool;

        proof fn test() ensures false {
            // Different predicates can choose the same value; U has only one value.
            assert((choose|x: U| #![trigger p(x)] true) != (choose|x: U| #![trigger p(x)] false))
                by(compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] fn_calls_good verus_code! {
        spec fn f(x: int, y: int) -> bool { x == y }

        spec fn g(x: int) -> bool { f(3int, x) }

        spec fn sum(x: nat) -> nat
            decreases(x)
        {
            if x == 0 { 0 } else { 1 + sum((x - 1) as nat) }
        }

        uninterp spec fn f_no_body(x: nat) -> nat;

        uninterp spec fn g_no_body(x: nat) -> nat;

        fn test() {
            assert(sum(20) == 20) by (compute_only);
            assert(sum(10) == 10) by (compute_only);
            assert(sum(0) == 0) by (compute_only);
            assert({
                let x = 22;
                let z = g(x);
                !!!z    // Exercise an unusual recursive case inside the interpreter
            }) by (compute_only);
            assert(f_no_body(5) == f_no_body(5)) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] fn_calls_bad1 verus_code! {
        uninterp spec fn f_no_body(x: nat) -> nat;

        uninterp spec fn g_no_body(x: nat) -> nat;

        fn test() {
            assert(f_no_body(5) != f_no_body(6)) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] fn_calls_bad2 verus_code! {
        uninterp spec fn f_no_body(x: nat) -> nat;

        uninterp spec fn g_no_body(x: nat) -> nat;

        fn test() {
            assert(f_no_body(5) == g_no_body(5)) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] fn_calls_bad3 verus_code! {
        mod privacy_invasion {
            #[allow(unused_imports)]
            use verus_builtin::assert_by_compute_only;

            mod mostly_private {
                pub closed spec fn f() -> u32 { 1 }
            }

            fn test() {
                assert(mostly_private::f() == 1) by (compute_only); // FAILS
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

// https://github.com/verus-lang/verus/issues/944
// An opaque, un-revealed spec fn's body must be usable by the interpreter
// regardless of which module (pub-)defines it, not just the module being verified.
test_verify_one_file! {
    #[test] fn_calls_cross_module_opaque verus_code! {
        mod definitions {
            use vstd::prelude::*;

            #[verifier::opaque]
            pub open spec fn u64_leading_zeros(i: u64) -> int
                decreases i
            {
                if i == 0 { 64 } else { u64_leading_zeros(i / 2) - 1 }
            }
        }

        mod caller {
            use vstd::prelude::*;
            use crate::definitions::u64_leading_zeros;

            proof fn test() {
                assert(u64_leading_zeros(0) == 64) by (compute_only);
                assert(u64_leading_zeros(1) == 63) by (compute_only);
            }
        }
    } => Ok(())
}

// Opaque fns called through a spec const
test_verify_one_file! {
    #[test] fn_calls_cross_module_opaque_through_const verus_code! {
        mod definitions {
            use vstd::prelude::*;

            #[verifier::opaque]
            pub open spec fn double(i: int) -> int {
                2 * i
            }

            pub spec const SIX: int = double(3);
        }

        mod caller {
            use vstd::prelude::*;
            use crate::definitions::SIX;

            proof fn test() {
                assert(SIX == 6) by (compute_only);
            }
        }
    } => Ok(())
}

// A `by (compute_only)` assertion should only force-reveal the functions it actually
// calls, not every spec fn in the module - an unrelated opaque fn stays opaque.
test_verify_one_file! {
    #[test] fn_calls_cross_module_opaque_does_not_reveal_unrelated_fn verus_code! {
        mod definitions {
            use vstd::prelude::*;

            #[verifier::opaque]
            pub open spec fn u64_leading_zeros(i: u64) -> int
                decreases i
            {
                if i == 0 { 64 } else { u64_leading_zeros(i / 2) - 1 }
            }

            #[verifier::opaque]
            pub open spec fn unrelated(i: u64) -> int {
                i as int + 1
            }
        }

        mod caller {
            use vstd::prelude::*;
            use crate::definitions::{u64_leading_zeros, unrelated};

            proof fn test_compute() {
                assert(u64_leading_zeros(0) == 64) by (compute_only);
            }

            proof fn test_unrelated_still_opaque(i: u64) {
                assert(unrelated(i) == i as int + 1); // FAILS: still opaque
            }
        }
    } => Err(err) => assert_one_fails(err)
}

// Reachability must follow multi-hop transitive calls, not just the directly named fn.
test_verify_one_file! {
    #[test] fn_calls_cross_module_opaque_transitive_chain verus_code! {
        mod definitions {
            use vstd::prelude::*;

            #[verifier::opaque]
            pub open spec fn d(i: u64) -> int { i as int }

            #[verifier::opaque]
            pub open spec fn c(i: u64) -> int { d(i) + 1 }

            #[verifier::opaque]
            pub open spec fn b(i: u64) -> int { c(i) + 1 }

            #[verifier::opaque]
            pub open spec fn a(i: u64) -> int { b(i) + 1 }
        }

        mod caller {
            use vstd::prelude::*;
            use crate::definitions::a;

            proof fn test() {
                assert(a(0) == 3) by (compute_only);
            }
        }
    } => Ok(())
}

// Reachability must resolve calls made through dynamic trait dispatch.
test_verify_one_file! {
    #[test] fn_calls_cross_module_opaque_trait_dispatch verus_code! {
        mod definitions {
            use vstd::prelude::*;

            pub trait Doubler {
                spec fn double(&self, i: u64) -> int;
            }

            pub struct Impl {}

            #[verifier::opaque]
            pub open spec fn opaque_double(i: u64) -> int { 2 * i as int }

            impl Doubler for Impl {
                open spec fn double(&self, i: u64) -> int {
                    opaque_double(i)
                }
            }
        }

        mod caller {
            use vstd::prelude::*;
            use crate::definitions::{Doubler, Impl};

            proof fn test() {
                let x = Impl {};
                assert(x.double(3) == 6) by (compute_only);
            }
        }
    } => Ok(())
}

// Reachability must handle real mutual recursion (an SCC, not just a linear chain)
// among compute-only functions, and neither of them - nor an unrelated opaque fn in
// the same module - should be revealed for any other, unrelated proof (the forced
// reveal is confined to this one function's own bucket).
test_verify_one_file! {
    #[test] fn_calls_cross_module_opaque_mutual_recursion verus_code! {
        mod definitions {
            use vstd::prelude::*;

            #[verifier::opaque]
            pub open spec fn is_even(n: nat) -> bool
                decreases n
            {
                if n == 0 { true } else { is_odd((n - 1) as nat) }
            }

            #[verifier::opaque]
            pub open spec fn is_odd(n: nat) -> bool
                decreases n
            {
                if n == 0 { false } else { is_even((n - 1) as nat) }
            }

            #[verifier::opaque]
            pub open spec fn unrelated(i: u64) -> int { i as int + 1000 }
        }

        mod caller {
            use vstd::prelude::*;
            use crate::definitions::{is_even, is_odd, unrelated};

            proof fn test_mutual_recursion_compute() {
                assert(is_even(4)) by (compute_only);
                assert(is_odd(7)) by (compute_only);
                assert(!is_even(7)) by (compute_only);
            }

            proof fn unrelated_still_opaque(i: u64) {
                assert(unrelated(i) == i as int + 1000); // FAILS: still opaque
            }

            proof fn is_even_still_opaque() {
                assert(is_even(0)); // FAILS: still opaque, even though true
            }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] sequences verus_code! {
        #[allow(unused_imports)]
        use vstd::seq::*;

        proof fn test() {
            assert(Seq::<u32>::empty().len() == 0) by (compute_only);
            assert(Seq::<u32>::empty().push(4).len() == 1) by (compute_only);
            assert(Seq::<u32>::empty().push(4).last() == 4) by (compute_only);
            assert(Seq::<u32>::empty().push(1).push(2).index(1) == 2) by (compute_only);
            assert(seq![1int, 2, 3].len() == 3) by (compute_only);
            assert(seq![1int, 2, 3].index(0) == 1) by (compute_only);
            assert(seq![1int, 2, 3].index(1) == 2) by (compute_only);
            assert(seq![1int, 2, 3].index(2) == 3) by (compute_only);
            assert(seq![1int, 2, 3].last() == 3) by (compute_only);
            assert(seq![1int, 2, 3].update(1, 5).index(0) == 1) by (compute_only);
            assert(seq![1int, 2, 3].update(1, 5).index(1) == 5) by (compute_only);
            assert(seq![1int, 2, 3].update(1, 5).index(2) == 3) by (compute_only);
            assert(seq![1int, 2, 3].add(seq![4, 5]).len() == 5) by (compute_only);
            assert(seq![1int, 2, 3] =~= seq![1].add(seq![2, 3])) by (compute_only);
            assert(seq![1int, 2][1..2] =~= seq![2]) by (compute_only);
            assert(seq![1int, 2, 3, 4, 5][2..4] =~= seq![3, 4]) by (compute_only);
            assert(Seq::new(5, |x: int| x).index(3) == 3) by (compute_only);
            assert(Seq::new(5, |x: int| x + x).index(3) == 6) by (compute_only);
            assert(Seq::new(5, |x: int| x + x).last() == 8) by (compute_only);
            assert(Seq::new(5, |x: int| x + x)[1..4] =~= seq![2, 4, 6]) by (compute_only);
        }

        spec fn use_seq(s: &Seq<u32>) -> (u32, u32) {
            let s_new = s.update(1, 42);
            let s_add = s.push(13).add(seq![14, 15, 16]);
            (s_new.index(1), s_add.index(4))
        }

        fn test_seq_modification() {
            assert({
                let v = seq![0, 1, 2];
                use_seq(&v).0 == 42 && use_seq(&v).1 == 14 && v.index(1) == 1
            }) by (compute_only);
        }

        // GitHub issue 294: Make sure we don't let local variable names
        // leak out, even when a sequence function can't concretely evaluate
        spec fn f(s: &Seq<int>, idx: int) -> int {
            s.index(idx)
        }

        spec fn g(a: &Seq<int>, b: Seq<int>) -> Seq<int> {
            a.add(b)
        }

        // Try various combinations of simplified sequence
        // literal and symbolic values
        proof fn test_github_issue_294() {
            let x = seq![1, 2, 3];
            assert(f(&x, 0) == 1) by (compute);
            let y = seq![4, 5, 6];
            assert(g(&x, y).len() == 6) by (compute);
            assert({
                let z = seq![7, 8, 9];
                g(&x, z).len() == 6 &&
                g(&z, x).len() == 6
            }) by (compute);
            assert({
                let z: Seq<int> = seq![4, 5, 6];
                y == z &&
                z == y
            }) by (compute);
            assert({
                let z = seq![4int, 5int, 6int];
                y == z &&
                z == y
            }) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] sequence_add_operand_order verus_code! {
        use vstd::seq::*;

        proof fn test() {
            let s = seq![5int];
            assert((s + seq![1int])[0] == 5) by (compute);
            assert((s + seq![1int])[1] == 1) by (compute);
        }
    } => Ok(err) => {
        assert_eq!(
            err.warnings.iter().filter(|w| w.message.contains("failed to simplify expression")).count(),
            2,
        );
    }
}

test_verify_one_file! {
    #[test] sequence_add_operand_order_false verus_code! {
        use vstd::seq::*;

        proof fn test() {
            let s = seq![5int];
            assert((s + seq![1int])[0] == 1) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] mut_ref_and_ghost verus_code! {
        #[allow(unused_imports)]
        use vstd::seq::*;

        fn test(a: &mut u64)
            requires *old(a) < 1000,
            ensures *final(a) == *old(a) + 30,
        {
            let ghost old_a = *a;
            *a = *a + 5 * 6;
            assert(*a == old_a + 5 * 6) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] arch_specific_handling_1_test_regression_380 verus_code! {
        // GitHub issue 380: we should make sure not to make incorrect assumptions on size of
        // usize/isize when `size_of usize` is not set.
        fn test() {
            assert((1usize << 40usize) == 0usize) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] arch_specific_handling_2_test_regression_380 verus_code! {
        // GitHub issue 380: we should make sure not to make incorrect assumptions on size of
        // usize/isize when `size_of usize` is not set.
        //
        // Note that we should not be able to deduce `!= 0` here either.
        fn test() {
            assert((1usize << 40usize) != 0usize) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] arch_specific_handling_3_test_regression_380 verus_code! {
        // GitHub issue 380: we should make sure not to make incorrect assumptions on size of
        // usize/isize when `size_of usize` is not set.
        //
        // Note that we still do know that it is either 32-bit or 64-bit, so we should still be able
        // to deduce things about values that remain consistent amongst the two.
        fn test() {
            assert((1usize << 20usize) != 0usize) by (compute_only);
            assert((1usize << 100usize) == 0usize) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] partially_simplified_boxed_sequence_699 verus_code! {
        #[allow(unused_imports)]
        use vstd::seq::*;

        // GitHub issue 699: When converting partially simplified
        // sequences to SST, handle boxed sequence types as well
        proof fn test() {
            let s: Seq<int> = seq![1, 2, 3, 4, 5];
            let even: Seq<int> = s.filter(|x: int| x % 2 == 0);
            assert(even =~= seq![2, 4]) by (compute);   // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] quantifier_trigger_uses_param_regression_1277 verus_code! {
        #[allow(unused_imports)]
        use vstd::seq::*;

        uninterp spec fn h(i: int) -> bool;
        uninterp spec fn g(n: int, i: int, j: int) -> int;

        // GitHub issue 1277: triggers that mention a parameter must be
        // evaluated in the same environment as the quantifier body
        spec fn comm(n: int) -> bool {
            forall|i: int| #[trigger] (n + i) == i + n
        }

        spec fn nested(n: int) -> bool {
            forall|i: int| #[trigger] h(i) ==> forall|j: int| #[trigger] g(n, i, j) == g(n, i, j)
        }

        spec fn all_nonneg(s: Seq<int>) -> bool {
            forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] >= 0
        }

        spec fn wrong(n: int) -> bool {
            forall|i: int| #[trigger] (n + i) == i + n + 1
        }

        proof fn test() {
            assert(comm(3)) by (compute);
            assert(nested(3)) by (compute);
            assert(all_nonneg(seq![1, 2, 3])) by (compute);
            assert(wrong(3)) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] shift_regression_928_1 ["vstd"] => verus_code! {
        pub spec fn id(x:int) -> int;

        pub proof fn bar() {
            assert(
                { (10 as u64 >> (id(5) as u64)) as int }
                == 0) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] shift_regression_928_2 ["vstd"] => verus_code! {
        spec fn foo(size: int) -> int {
            let bits = usize::BITS as int;
            if bits == 1 {
                0
            } else {
                bits
            }
        }

        proof fn bar() {
            assert(foo(0) == 0) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] char_casting verus_code! {
        proof fn assert_compute_test_int_to_char(c: char) {
            assert(0int as char == 0) by(compute_only);
            assert(0xD7FFint as char == 0xD7FF) by(compute_only);
            assert(0xE000int as char == 0xE000) by(compute_only);
            assert(0x10FFFFint as char == 0x10FFFF) by(compute_only);
        }
        proof fn assert_compute_test_int_to_char_fail1(c: char) {
            assert((-1int) as char == -1) by(compute); // FAILS
        }
        proof fn assert_compute_test_int_to_char_fail2(c: char) {
            assert((0xD800int) as char == 0xD800) by(compute); // FAILS
        }
        proof fn assert_compute_test_int_to_char_fail3(c: char) {
            assert((0xDFFFint) as char == 0xDFFF) by(compute); // FAILS
        }
        proof fn assert_compute_test_int_to_char_fail4(c: char) {
            assert((0x110000int) as char == 0x110000) by(compute); // FAILS
        }
        proof fn assert_compute_test_char_to_u8(c: char) {
            assert(('\u{3b1}' as u8) == '\u{3b1}') by(compute); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_file! {
    #[test] const_generics verus_code! {
        spec fn f<const N: usize>() -> int {
            N as int
        }

        spec fn g<const N: usize>() -> int {
            (N as int) * 2
        }

        spec fn times_two_plus_one<const N: usize>() -> int {
            g::<N>() + 1
        }

        spec fn len_of<const N: usize>(a: [u8; N]) -> int {
            N as int
        }

        spec fn signed<const N: i32>() -> int {
            N as int
        }

        spec fn flag<const B: bool>() -> bool {
            B
        }

        proof fn test(x: [u8; 4]) {
            assert(f::<3>() == 3) by (compute_only);
            assert(f::<3>() + f::<4>() == 7) by (compute_only);
            assert(times_two_plus_one::<3>() == 7) by (compute_only);
            assert(len_of(x) == 4) by (compute_only);
            assert(signed::<3>() == 3) by (compute_only);
            assert(flag::<true>()) by (compute_only);
            assert(!flag::<false>()) by (compute_only);
        }

        proof fn symbolic<const N: usize>() {
            assert(f::<N>() == N as int) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] array_literals verus_code! {
        use vstd::prelude::*;

        const MyArray: [u32; 3] = [31, 32, 33];

        proof fn mytest() {
            assert([41u32, 42][1] == 42) by (compute_only);
            assert(MyArray[1] == 32) by (compute_only);
            let x = 0;
            assert(MyArray[x] == 31) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] array_closure_elements_github3072 verus_code! {
        spec fn mk1() -> [spec_fn(int) -> int; 1] {
            [|x: int| x + 1]
        }

        spec fn mk2() -> [spec_fn(int) -> int; 1] {
            [|x: int| x + 2]
        }

        proof fn test() {
            assert(mk1() == mk2()) by (compute);
        }
    } => Err(err) => assert_vir_error_msg(err, "proof by computation that includes a closure literal that isn't applied")
}

test_verify_one_file! {
    #[test] array_incompletely_resolved verus_code! {
        use vstd::prelude::*;

        const MyArray: [u32; 3] = [1, 2, 3];

        proof fn test() {
            let x:int = 0;
            assert(MyArray[x] == 2) by (compute_only);     // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] array_view_symbolic_github3076 verus_code! {
        use vstd::prelude::*;

        proof fn test(a: [int; 3]) {
            assert(a@.len() == 3) by (compute);
            assert(a@[1] == a[1]) by (compute);
        }

        proof fn test_fail(a: [int; 3]) {
            assert(a@.len() == 4) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] range_all_simple verus_code! {
        use vstd::prelude::*;
        use core::ops::Range;
        use vstd::compute::*;

        proof fn test() {
            assert({
                let r = 2..4int;
                let prop = |v: int| (v as u64) & 0xf000 == 0;
                r.all_spec(prop)
            }) by (compute_only);
            let r = 2..4int;
            let prop = |v: int| (v as u64) & 0xf000 == 0;
            assert(prop(3));
            assert(3u64 & 0xf000 == 0);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] range_all_complex verus_code! {
        use vstd::prelude::*;
        use core::ops::Range;
        use vstd::compute::*;
        use vstd::std_specs::bits::u64_leading_zeros;
        global size_of usize == 8;

        pub const BIN_HUGE: u64 = 73;

        pub open spec fn valid_bin_idx(bin_idx: int) -> bool {
            1 <= bin_idx <= BIN_HUGE
        }

        pub open spec fn pow2(i: int) -> nat
            decreases i
        {
            if i <= 0 {
                1
            } else {
                pow2(i - 1) * 2
            }
        }

        pub open spec fn smallest_bin_fitting_size(size: int) -> int {
            let bytes_per_word = (usize::BITS / 8) as int;
            let wsize = (size + bytes_per_word - 1) / bytes_per_word;
            if wsize <= 1 {
                1
            } else if wsize <= 8 {
                wsize
            } else if wsize > 524288 {
                BIN_HUGE as int
            } else {
                let w = (wsize - 1) as u64;
                //let lz = w.leading_zeros();
                let lz = u64_leading_zeros(w);
                let b = (usize::BITS - 1 - lz) as u8;
                let shifted = (w >> (b - 2) as u64) as u8;
                let bin_idx = ((b * 4) + (shifted & 0x03)) - 3;
                bin_idx
            }
        }

        spec fn property_bounds_for_smallest_bitting_size(size:int) -> bool
        {
            valid_bin_idx(smallest_bin_fitting_size(size))
        }

        pub proof fn bounds_for_smallest_bin_fitting_size_alt(size: int)
            requires 0 <= size <= 10,
            ensures
                valid_bin_idx(smallest_bin_fitting_size(size)),
        {
            assert({let r = 0..11int;
                    r.all_spec(|v| property_bounds_for_smallest_bitting_size(v))
                    }) by (compute);
            let prop = |v| property_bounds_for_smallest_bitting_size(v);
            assert(prop(size));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] default_impl_1_issue1406 verus_code! {
        trait Tr {
            spec fn foo(&self) -> bool { true }
        }

        struct X { }

        impl Tr for X {
            spec fn foo(&self) -> bool { false }
        }

        spec fn foo_wrapper<T: Tr>(t: &T) -> bool {
            t.foo()
        }

        proof fn test2() {
            let x = X { };
            assert(foo_wrapper(&x)) by(compute); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] default_impl_2_issue1406 verus_code! {
        trait Tr {
            spec fn foo(&self) -> bool { true }
        }

        spec fn foo_wrapper<T: Tr>(t: &T) -> bool {
            t.foo()
        }

        proof fn test3<T: Tr>(t: &T) {
            assert(foo_wrapper(t)) by(compute); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] default_impl_compute_only_1_issue1406 verus_code! {
        trait Tr {
            spec fn foo(&self) -> bool { true }
        }

        struct X { }

        impl Tr for X {
            spec fn foo(&self) -> bool { false }
        }

        spec fn foo_wrapper<T: Tr>(t: &T) -> bool {
            t.foo()
        }

        proof fn test2() {
            let x = X { };
            assert(foo_wrapper(&x)) by(compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] default_impl_compute_only_2_issue1406 verus_code! {
        trait Tr {
            spec fn foo(&self) -> bool { true }
        }

        spec fn foo_wrapper<T: Tr>(t: &T) -> bool {
            t.foo()
        }

        proof fn test3<T: Tr>(t: &T) {
            assert(foo_wrapper(t)) by(compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] type_args_issue1446 verus_code! {
        trait Tr {
            spec fn foo() -> bool;
        }

        spec fn hello<A: Tr, B: Tr>() -> bool {
            A::foo()
        }

        proof fn test<A: Tr, B: Tr>()
            requires A::foo(),
        {
            assert(hello::<B, A>()) by(compute); // FAILS
            assert(B::foo());
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] const_in_another_module verus_code! {
        mod m {
            use vstd::prelude::*;
            pub const BIN_HUGE: u64 = 12;
        }

        mod x {
            use vstd::prelude::*;
            use crate::m::*;
            proof fn test() {
                assert(BIN_HUGE == 12) by(compute_only);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] depth_tracking_infinite_recursion verus_code! {
        use vstd::prelude::*;

        spec fn infinite_recursion(n: int) -> nat
            decreases n,
        {
            infinite_recursion(1)  // Infinite recursion - should trigger depth limit
        }

        proof fn test_depth_limit() {
            assert(infinite_recursion(42) >= 0) by(compute);
        }
    } => Err(err) => {
        // test_depth_limit has its own bucket, so infinite_recursion's termination is still checked
        assert_eq!(err.errors.len(), 2);
        assert!(err.errors.iter().any(|e| e.rendered.contains("`assert_by_compute` exceeded maximum recursion depth")));
        assert!(err.errors.iter().any(|e| e.rendered.contains("could not prove termination")));
    }
}

test_verify_one_file! {
    #[test] depth_tracking_deep_but_finite verus_code! {
        use vstd::prelude::*;

        spec fn count_down(n: nat) -> nat
            decreases n,
        {
            if n == 0 {
                0
            } else {
                count_down((n - 1) as nat)
            }
        }

        proof fn test_deep_recursion() {
            // This should succeed - finite recursion within reasonable depth
            assert(count_down(50) == 0) by(compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_implies verus_code! {
        fn test_implies (u : i8) {
            assert(u < 100 ==> true) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_distinguishes_old_compute verus_code! {
        fn test(a: &mut u64) {
            *a = 5;
            assert(*old(a) == *a) by(compute);
        }
    } => Err(err) => assert_vir_error_msg(err, "assertion failed")
}

test_verify_one_file! {
    #[test] test_distinguishes_old_compute_only verus_code! {
        fn test(a: &mut u64) {
            *a = 5;
            assert(*old(a) == *a) by(compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "`assert_by_compute_only` failed to simplify down to true")
}

test_verify_one_file! {
    #[test] has_resolved_compute_only_github3164 verus_code! {
        fn test() {
            let x = false;
            assert(has_resolved(x));
            assert(has_resolved(x) == x) by (compute_only);
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "`assert_by_compute_only` failed to simplify down to true")
}

test_verify_one_file! {
    #[test] seq_new_len_overflow_issue2177 verus_code! {
        use vstd::prelude::*;
        proof fn test() {
            assert(Seq::<int>::new(18446744073709551616nat, |i: int| 0int).len() == 0) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "proof by computation that includes a closure literal that isn't applied")
}

test_verify_one_file! {
    #[test] uninterp_fn_type_args_differ_github2766 verus_code! {
        use vstd::layout::size_of;
        proof fn test() {
            broadcast use vstd::layout::layout_of_primitives;
            assert(size_of::<u8>() == size_of::<u64>()) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] uninterp_fn_type_args_differ_by_decoration verus_code! {
        use vstd::layout::size_of;
        proof fn test() {
            assert(size_of::<&u8>() == size_of::<u8>()) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] uninterp_type_args_match verus_code! {
        uninterp spec fn f<A, B>(x: nat) -> nat;
        proof fn test_function(n: nat) {
            assert(f::<u8, bool>(n) == f::<u8, bool>(n)) by (compute_only);
            assert(f::<&u8, bool>(n) == f::<&u8, bool>(n)) by (compute_only);
        }

        struct S<A> { a: A, b: nat }

        proof fn test_ctro(x: S<u8>) {
            assert(S { a: 1u8, b: 2 } == S { a: 1u8, b: 2 }) by (compute_only);
            assert(S { a: 1u8, b: 2 } == &S { a: 1u8, b: 2 }) by (compute_only);
            assert(S { a: x.a, b: 2 } == S { a: x.a, b: 2 }) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] memoized_fn_type_args_differ verus_code! {
        uninterp spec fn g<A>() -> nat;

        // The interpreter caches the results of memoized calls, so the cache's key
        // must account for the type arguments, not just the value arguments
        #[verifier::memoize]
        spec fn h<A>(x: nat) -> nat { g::<A>() + x }

        proof fn test() {
            assert(h::<u8>(1) == h::<u64>(1)) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] float_cast_target_types_differ_github3136 verus_code! {
        proof fn test(f: f32) {
            assert((f as u8) as i32 == (f as i8) as i32) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] float_cast_target_types_match verus_code! {
        proof fn test(f: f32, x: i32) {
            assert((f as u8) as i32 == (f as u8) as i32) by (compute_only);
            assert((x as f32) as i64 == (x as f32) as i64) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] scope_quantifier_equality_after_unfold verus_code! {
        uninterp spec fn p(x: int) -> bool;
        spec fn id(x: int) -> int { x }

        proof fn test() {
            assert((forall|x: int| #[trigger] p(id(x)))
                == (forall|x: int| #[trigger] p(x))) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] scope_nested_quantifier_equality_after_unfold verus_code! {
        uninterp spec fn p(x: int, y: int) -> bool;
        spec fn id(x: int) -> int { x }

        proof fn test() {
            assert((forall|x: int| #[trigger] p(id(x), id(x))
                    && (exists|x: int| #[trigger] p(id(x), id(x))))
                == (forall|y: int| #[trigger] p(y, y)
                    && (exists|z: int| #[trigger] p(z, z)))) by (compute_only);
            assert((forall|x: int| #[trigger] p(x, x)
                    && (exists|y: int| #[trigger] p(x, y)))
                == (forall|y: int| #[trigger] p(y, y)
                    && (exists|x: int| #[trigger] p(y, x)))) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] scope_quantifier_equality_free_capture verus_code! {
        uninterp spec fn p(x: int, y: int) -> bool;
        spec fn id(x: int) -> int { x }

        proof fn test(x: int) {
            assert((forall|y: int| #[trigger] p(id(y), x))
                == (forall|x: int| #[trigger] p(x, x))) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] scope_quantifier_equality_memoized_free_vars verus_code! {
        uninterp spec fn p(x: int, y: int) -> bool;

        #[verifier::memoize]
        spec fn cached(b: bool) -> bool { b }

        proof fn test(y: int, z: int) {
            assert(cached(forall|x: int| #[trigger] p(x, y))
                == cached(forall|x: int| #[trigger] p(x, z))) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] scope_quantifier_capture verus_code! {
        spec fn g(x: int) -> int { x }
        spec fn f(y: int) -> bool { exists|x: int| #[trigger] g(x) == x && x != y }

        proof fn test() {
            assert(forall|x: int| !#[trigger] f(x)) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] scope_closure_capture verus_code! {
        spec fn apply(f: spec_fn(int) -> int, y: int) -> int { f(0) }

        proof fn test(y: int) {
            assert(apply(|z: int| y, 5) == 5) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] const_generic_signed_boundaries verus_code! {
        spec fn h<const N: i8>() -> i8 { N }
        spec fn wide<const N: i128>() -> i128 { N }
        spec fn pointer_sized<const N: isize>() -> isize { N }

        proof fn test() {
            assert(h::<{-1}>() == -1) by (compute_only);
            assert(h::<{i8::MIN}>() == -128) by (compute_only);
            assert(wide::<{i128::MIN}>() == i128::MIN) by (compute_only);
            assert(wide::<{i128::MAX}>() == i128::MAX) by (compute_only);
            assert(pointer_sized::<{-1}>() == -1) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[cfg(target_pointer_width = "64")] #[test] const_generic_recursive_arch_range verus_code! {
        spec fn h<const N: isize>(n: nat) -> isize
            decreases n,
        {
            if n == 0 { N } else { h::<N>((n - 1) as nat) }
        }

        proof fn test() requires arch_word_bits() == 32 ensures false {
            let x = h::<{ isize::MIN }>(0);
            assert(x >= -2147483648);
            assert(h::<{ isize::MIN }>(0) == -9223372036854775808int) by (compute_only);
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] scope_const_generic_capture verus_code! {
        spec fn h<const N: u64, const M: u64>() -> int { M as int }

        proof fn test<const N: u64>() {
            assert(h::<5, N>() == 5) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] scope_const_generic_fallback verus_code! {
        spec fn h<const N: u64, const M: u64>() -> int { M as int }

        proof fn test<const N: u64>() {
            assert(h::<5, N>() <= N as int + 1) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] scope_closure_lexical_capture verus_code! {
        spec fn apply(f: spec_fn(int) -> int, y: int) -> int { f(0) }

        proof fn test(y: int) {
            assert(apply(|z: int| y, 5) == y) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] scope_const_generic_forwarding verus_code! {
        spec fn h<const N: u64, const M: u64>() -> int { M as int }
        spec fn forward<const N: u64, const M: u64>() -> int { h::<N, M>() }

        proof fn test<const N: u64>() {
            assert(forward::<5, N>() == N as int) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] scope_const_generic_closure_capture verus_code! {
        spec fn call<const N: u64>(f: spec_fn() -> int) -> int { f() }

        proof fn test<const N: u64>() {
            assert(call::<5>(|| N as int) == N as int) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] scope_quantifier_lexical_capture verus_code! {
        spec fn g(x: int) -> int { x }
        spec fn f(y: int) -> bool { exists|x: int| #[trigger] g(x) == x && x != y }

        proof fn test(x: int) {
            assert(g(x + 1) == x + 1);
            assert(f(x)) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] when_not_unfolded_regression_3135 verus_code! {
        spec fn id(v: int) -> int {
            v
        }

        spec fn f(x: int) -> int
            decreases x,
            when false
        {
            choose|v: int| #[trigger] id(v) == f(0) + 1
        }

        spec fn g(x: int, b: bool) -> int
            decreases x,
            when b && !b
        {
            choose|v: int| #[trigger] id(v) == g(0, b) + 1
        }

        proof fn bad_f()
            ensures
                false,
        {
            assert(f(0) == (choose|v: int| #[trigger] id(v) == f(0) + 1)) by (compute); // FAILS
            assert(id(f(0) + 1) == f(0) + 1);
        }

        proof fn bad_g(b: bool)
            ensures
                false,
        {
            assert(g(0, b) == (choose|v: int| #[trigger] id(v) == g(0, b) + 1)) by (compute); // FAILS
            assert(id(g(0, b) + 1) == g(0, b) + 1);
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] when_unsatisfied_compute_only_regression_3135 verus_code! {
        spec fn t(x: int) -> int
            decreases x,
            when x >= 0
        {
            if x <= 0 { 7 } else { t(x - 1) }
        }

        // The caller's parameter `x` must not be used to check t's `when` condition
        spec fn h(x: int) -> int {
            t(x - 10)
        }

        proof fn bad() {
            assert(h(5) == 7) by (compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    #[test] when_unsatisfied_bit_vector_regression_3135 verus_code! {
        spec fn t(x: int) -> u8
            decreases x,
            when x >= 0
        {
            if x <= 0 { 7 } else { t(x - 1) }
        }

        proof fn bad() {
            assert(t(-1) == 7) by (bit_vector);
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support this expression in `bit_vector` proofs")
}

test_verify_one_file! {
    #[test] when_satisfied_unfolded verus_code! {
        spec fn t(x: int) -> int
            decreases x,
            when x >= 0
        {
            if x <= 0 { 7 } else { t(x - 1) }
        }

        proof fn good() {
            assert(t(5) == 7) by (compute_only);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] quantifier_binders_share_name_regression_3200 verus_code! {
        // Macro hygiene allows two binders named `x`
        macro_rules! swap {
            ($v:ident) => {
                ::verus_builtin::forall(|$v: int, x: int| ::verus_builtin::imply(p($v, x), p(x, $v))) // FAILS
            };
        }

        macro_rules! diff {
            ($v:ident) => {
                ::verus_builtin::forall(|$v: int, x: int| ::verus_builtin::equal(d($v, x), $v - x))
            };
        }

        uninterp spec fn p(a: int, b: int) -> bool;

        spec fn d(a: int, b: int) -> int {
            a - b
        }

        proof fn good() {
            assert(diff!(x)) by (compute);
        }

        proof fn bad() {
            assert(swap!(x)) by (compute);
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] quantifier_with_triggers_uses_param_regression_1277 verus_code! {
        use vstd::prelude::*;

        uninterp spec fn f(a: int, b: int) -> bool;

        spec fn all_f(n: int) -> bool {
            forall|i: int| ::verus_builtin::with_triggers(((f(n, i),),), (f(n, i) || i == 0 || i == 1 || i == 2))
        }

        proof fn bad() {
            assert(all_f(7)) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] seq_new_index_type_regression_3075 verus_code! {
        use vstd::seq::*;

        uninterp spec fn p(s: Seq<int>) -> bool;

        // Keeps `array_view` from being pruned (#3074)
        spec fn keep_array_view_reachable() -> Seq<int> {
            seq![1int, 2int, 3int]
        }

        proof fn test()
            requires
                p(seq![0int, 1, 2]),
        {
            assert(p(Seq::new(3, |i: int| i))) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] seq_of_arrays_type_regression_3075 verus_code! {
        use vstd::seq::*;

        uninterp spec fn r(b: [u8; 2]) -> bool;

        proof fn test(i: int)
            requires
                0 <= i < 3,
                forall|a: [u8; 2]| r(a),
        {
            assert(r(Seq::empty().push([1u8, 2]).push([3u8, 4]).push([5u8, 6])[i])) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    // #3089: the arguments of a call whose body does not simplify are kept
    #[test] compute_choose_keeps_arguments verus_code! {
        spec fn g(x: int) -> int { x }
        spec fn c(a: int) -> int { choose|x: int| #[trigger] g(x) == a }
        proof fn bad_choose() {
            assert(c(5) == c(6)) by(compute_only);
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    // #3072: an array of closures is not cleaned up to `[]`
    #[test] compute_array_of_closures verus_code! {
        spec fn mk1() -> [spec_fn(int) -> int; 1] { [|x: int| x + 1] }
        spec fn mk2() -> [spec_fn(int) -> int; 1] { [|x: int| x + 2] }
        proof fn unsound() {
            assert(mk1() == mk2()) by (compute);
        }
    } => Err(err) => assert_vir_error_msg(err, "closure literal that isn't applied")
}

test_verify_one_file! {
    // #3198: a shift the interpreter cannot finish left the callee's parameters in the result
    #[test] shift_fallback_does_not_capture_issue3198 verus_code! {
        spec fn r(x: i8, n: i8) -> i8 { x >> n }
        proof fn leak(x: i8, n: i8) {
            assert(r(4i8, -1i8) == (x >> n)) by (compute_only); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "failed to simplify down to true")
}

test_verify_one_file! {
    // #3182: an unfinished sequence operation let the callee bind a caller variable
    #[test] seq_residual_does_not_capture_issue3182 verus_code! {
        use vstd::prelude::*;
        spec fn g(x: int, b: bool) -> bool { b ==> false }
        proof fn lemma(x: int, j: int) {
            assert(g(7, seq![x, 1int][j] == 0) == !(seq![7int, 1int][j] == 0)) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // `old(x)` is never looked up in the interpreter's environment, so it may be passed to a
    // spec function (even one whose parameter is also named `x`) or captured by a closure
    #[test] old_passed_to_spec_fn verus_code! {
        spec fn g(x: u8) -> int { x + 1 }
        spec fn apply(f: spec_fn(int) -> int, v: int) -> int { f(v) }
        fn f(x: &mut u8)
            requires *old(x) < 10,
        {
            *x = 3;
            assert(g(*old(x)) == *old(x) + 1) by (compute);
            assert(apply(|v: int| v + *old(x), 1) == 1 + *old(x)) by (compute);
            assert(g(*x) == 4) by (compute);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] seq_to_sst_array_view_not_pruned_regression_3074 verus_code! {
        use vstd::prelude::*;

        uninterp spec fn p(s: Seq<int>) -> bool;

        spec fn mk(n: nat) -> Seq<int>
            decreases n,
        {
            if n == 0 { Seq::empty() } else { mk((n - 1) as nat).push(n as int) }
        }

        proof fn test() {
            assert(p(mk(4))) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] inline_quant_shadows_outer_quant_var verus_code! {
        spec fn f(x: int) -> int { x }

        #[verifier::inline]
        spec fn inl(b: int) -> bool { forall|x: int| #[trigger] f(x) == f(b) }

        proof fn test() {
            assert(forall|x: int| { let y = x; inl(y) }) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] trait_impl_on_seq_not_builtin_seq_fn verus_code! {
        use vstd::prelude::*;
        pub trait MyLen {
            spec fn len(self) -> nat;
        }
        impl<A> MyLen for Seq<A> {
            open spec fn len(self) -> nat { 0 }
        }
        proof fn test() {
            assert(<Seq<u8> as MyLen>::len(Seq::<u8>::empty().push(1u8)) == 1) by (compute); // FAILS
        }
    } => Err(err) => assert_vir_error_msg(err, "which evaluates to false")
}

test_verify_one_file! {
    #[test] str_literal_view_regression_3078 verus_code! {
        use vstd::prelude::*;

        // GitHub issue 3078: string literals used to stay symbolic, so `str::len`'s
        // recursive spec over the literal's view unfolded forever
        proof fn test() {
            assert("abc".len() == 3) by (compute);
            assert("héllo".len() == 6) by (compute);
            assert("abc"@ =~= seq!['a', 'b', 'c']) by (compute_only);
            assert("héllo"@[1] == 'é') by (compute_only);
            assert(""@.len() == 0) by (compute_only);
        }

        proof fn bad() {
            assert("abc".len() == 4) by (compute); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // https://github.com/verus-lang/verus/issues/3078
    #[test] depth_limit_on_symbolic_recursion verus_code! {
        use vstd::prelude::*;

        spec fn count(s: Seq<int>) -> int
            decreases s.len(),
        {
            if s.len() == 0 { 0 } else { count(s.drop_first()) + 1 }
        }

        uninterp spec fn p(x: int) -> bool;

        proof fn test(s: Seq<int>) {
            // `s` is symbolic, so `count` unfolds until the interpreter's limit
            assert(p(count(s))) by (compute);
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 1);
        assert!(err.errors[0].rendered.contains("`assert_by_compute` exceeded maximum recursion depth"));
    }
}

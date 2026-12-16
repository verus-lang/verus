#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_integer_using_trait_add verus_code! {
        use vstd::prelude::*;
        use core::ops::Add;

        fn generic_add<T: Add<Output = T>>(a: T, b: T) -> (ret: T)
            requires
                call_requires(<T as Add>::add, (a, b))
            ensures
                call_ensures(<T as Add>::add, (a, b), ret)
        {
            a + b
        }

        fn test(a: usize, b: usize)
            requires
                a + b < 10,
        {
            let c1 = a + b;
            let c2 = generic_add(a, b);
            let c3 = a.add(b);
            assert(c1 == c2);
            assert(c1 == c3);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_integer_trait_op_call_when_no_vstd verus_code! {
        use core::ops::Add;

        #[verifier::external_trait_specification]
        pub trait ExAddBasic<Rhs> {
            type ExternalTraitSpecificationFor: core::ops::Add<Rhs>;
            type Output;

            // No precondition (for test only).
            fn add(self, rhs: Rhs) -> (ret: Self::Output) where Self: Sized;
        }

        pub assume_specification[ <usize as core::ops::Add>::add ](a: usize, b: usize) -> (ret: usize);

        fn generic_add<T: core::ops::Add<Output = T>>(a: T, b: T) -> (ret: T)
            ensures
                call_ensures(<T as  core::ops::Add>::add, (a, b), ret),
        {
            a + b
        }

        fn test_trait_add_no_precondition(a: usize, b: usize)
        {
            let c2 = generic_add(a, b);
            let c3 = a.add(b);
            assert(call_ensures(usize::add, (a, b), c2));
            assert(call_ensures(usize::add, (a, b), c3));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_integer_op_different_from_generic_op_when_no_vstd_fails verus_code! {
        use core::ops::Add;

        #[verifier::external_trait_specification]
        pub trait ExAddBasic<Rhs> {
            type ExternalTraitSpecificationFor: core::ops::Add<Rhs>;
            type Output;
            // No precondition (for test only).
            fn add(self, rhs: Rhs) -> (ret: Self::Output) where Self: Sized;
        }

        pub assume_specification[ <usize as core::ops::Add>::add ](a: usize, b: usize) -> (ret: usize);

        fn generic_add<T: core::ops::Add<Output = T>>(a: T, b: T) -> (ret: T)
            ensures
                call_ensures(<T as  core::ops::Add>::add, (a, b), ret),
        {
            a + b
        }

        fn test_integer_add_diff_trait_add_operation1(a: usize, b: usize)
            requires
                a + b < 10,
        {
            let c1 = a + b;
            assert(call_ensures(usize::add, (a, b), c1)); // FAILS
        }

        fn test_integer_add_diff_trait_add_operation2(a: usize, b: usize)
            requires
                a + b < 10,
        {
            let c1 = a + b;
            let c2 = generic_add(a, b);
            let c3 = a.add(b);
            assert(c1 == c2 || c1 == c3); // FAILS
        }
    } => Err(e) => assert_fails(e, 2)
}

test_verify_one_file! {
    #[test] test_partial_eq_overload verus_code! {
        use core::cmp::PartialEq;

        pub struct S(pub usize);

        #[verifier::external_trait_specification]
        pub trait ExPartialEqBasic<Rhs: ?Sized> {
            type ExternalTraitSpecificationFor: PartialEq<Rhs>;
            fn eq(&self, rhs: &Rhs) -> (ret: bool);
        }

        impl PartialEq<S> for S {
            fn eq(&self, rhs: &S) -> (ret: bool)
                ensures
                    ret <==> (self.0 != rhs.0)
            {
                self.0 != rhs.0
            }
        }

        fn test_usize_cmp(a: S, b: S) {
            let c2 = (a == b);
            assert(c1 == (a@ != b@)); //FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file! {
    #[test] test_cmp_usize_diff verus_code! {
        use core::cmp::PartialEq;

        #[verifier::external_trait_specification]
        pub trait ExPartialEqBasic<Rhs: core::marker::PointeeSized>: core::marker::PointeeSized {
            type ExternalTraitSpecificationFor: PartialEq<Rhs>;
            fn eq(&self, rhs: &Rhs) -> (ret: bool);
        }

        pub assume_specification[ <usize as PartialEq>::eq ](a: &usize, b: &usize) -> (ret: bool);

        fn test_usize_cmp(a: usize, b: usize) {
            let c1 = (a == b);
            let c2 = a.eq(&b);
            assert(c1 == c2); //FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file! {
    #[test] test_trait_add verus_code! {
        #[verifier::external_trait_specification]
        pub trait ExAddMethod<Rhs> {
            type ExternalTraitSpecificationFor: core::ops::Add<Rhs>;
            type Output;

            // Required method does not have Sized but we added it here to pass lifetime checker
            fn add(self, rhs: Rhs) -> (ret: Self::Output) where Self: Sized;
        }

        // lifetime should not add ?Sized for the imported add function.
        fn test_add<T: core::ops::Add<Output = T>> (lhs: T, rhs: T) -> T {
            lhs.add(rhs)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_operator_overload verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::ops::*;

        pub struct S(pub usize);

        impl core::ops::Sub<S> for S {
            type Output = usize;
            fn sub(self, rhs: S) -> (ret: usize)
                ensures
                    ret == self.0 - rhs.0 - 10
            {
                assert(self.0 >= 20 && rhs.0 <= 10);
                self.0 - rhs.0 - 10
            }
        }

        impl vstd::std_specs::ops::SubSpecImpl<S> for S {
            open spec fn obeys_sub_spec() -> bool {
                true
            }
            open spec fn sub_spec(self, rhs: S) -> usize {
                (self.0 - rhs.0 - 10) as usize
            }
            open spec fn sub_req(self, rhs: S) -> bool {
                self.0 >= 20 && rhs.0 < 10
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_call_operator_trait_method verus_code! {
        use core::ops::Sub;
        use vstd::prelude::*;
        use vstd::std_specs::ops::*;
        struct S;

        impl Sub for S {
            type Output = S;
            fn sub(self, other: S) -> (ret: S) {
                self
            }
        }

        impl vstd::std_specs::ops::SubSpecImpl<S> for S {
            open spec fn obeys_sub_spec() -> bool {
                true
            }
            open spec fn sub_spec(self, rhs: S) -> S {
                self
            }
            open spec fn sub_req(self, rhs: S) -> bool {
                true
            }
        }

        // If it is a non-primitive type, it would work.
        fn test(x1: S, x2: S) {
            let ord2 = x1.sub(x2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_operator_not_implemented verus_code! {
        struct S;
        fn test()
        {
            let s1 = S;
            if s1 == s1 {}
        }
    } => Err(e) => assert_rust_error_msg(e, "binary operation `==` cannot be applied to type `S`")
}

test_verify_one_file! {
    #[test] test_eq_overload verus_code! {
        use vstd::prelude::*;
        use core::cmp::PartialEq;

        pub struct S {
            a: u8,
            b: usize,
            c: bool,
        }

        impl PartialEq for S {
            fn eq(&self, other: &S) -> (ret: bool)
                ensures
                    !ret
            {
                false
            }
        }

        impl vstd::std_specs::cmp::PartialEqSpecImpl for S {
            closed spec fn obeys_eq_spec() -> bool {
                false
            }

            closed spec fn eq_spec(&self, s: &S) -> bool {
                false
            }
        }

        fn test(s1: S, s2: S)
        {
            let c1 = (s1 == s2);
            assert(!c1);
            let c2 = (s1.eq(&s2));
            assert(!c2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_structural_eq verus_code! {
        use vstd::prelude::*;

        #[verifier::external_derive(PartialEq)]
        #[derive(PartialEq, Structural)]
        pub struct S {
            a: u8,
            b: usize,
            c: bool,
        }

        // This does not take effect since structural equality has higher priority than the trait spec.
        pub assume_specification[ S::eq ](lhs: &S, rhs: &S) -> (ret: bool)
            ensures
                ret == false,
        ;

        fn test(s1: S, s2: S)
            requires s1 == s2
        {
            let c = (s1 == s2);
            assert(c);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_arith verus_code! {
        use vstd::prelude::*;

        fn test_shl(u: u16) {
            use core::ops::Shl;
            let _ = u.shl(15u16);
            let _ = u.shl(16u16); // FAILS
        }

        fn test_shl_negative(u: i16) {
            use core::ops::Shl;
            let _ = u.shl(-1i16); // FAILS
        }

        fn test_shr(u: i16) {
            use core::ops::Shr;
            let _ = u.shr(15i16);
            let _ = u.shr(16i16); // FAILS
        }

        fn test_shr_negative(u: i16) {
            use core::ops::Shr;
            let _ = u.shr(-1i16); // FAILS
        }

        fn test_signed_div() {
            let x = 53i8 / 10i8;
            assert(x == 5);
            let x = (-53i8) / 10i8;
            assert(x == -5);
            let x = 53i8 / (-10i8);
            assert(x == -5);
            let x = (-53i8) / (-10i8);
            assert(x == 5);
            let x = (-128i8) / (-1i8); // FAILS
        }

        #[verifier::spinoff_prover]
        fn test_signed_mod() {
            let x = 53i8 % 10i8;
            assert(x == 3);
            let x = (-53i8) % 10i8;
            assert(x == -3);
            let x = 53i8 % (-10i8);
            assert(x == 3);
            let x = (-53i8) % (-10i8);
            assert(x == -3);
            let x = (-128i8) % (-1i8); // FAILS
        }
    } => Err(e) => assert_fails(e, 6)
}

test_verify_one_file! {
    #[test] test_arith_assign verus_code! {
        use std::ops::DivAssign;
        use std::ops::RemAssign;
        use vstd::std_specs::ops::AddAssignSpec;

        fn test_generic<T: std::ops::AddAssign<T>>(x: T, y: T) -> (r: T)
            requires
                T::obeys_add_assign_spec(),
                x.add_assign_req(y),
            ensures
                r == x.add_assign_spec(y),
        {
            let mut x = x;
            x += y;
            x
        }

        fn test1() {
            use std::ops::AddAssign;
            let mut x: u8 = 3;
            x.add_assign(4);
            assert(x == 7);
            assert(false); // FAILS
        }

        fn test2() {
            let mut x: u8 = 3;
            let r = test_generic(x, 4);
            assert(r == 7);
            assert(false); // FAILS
        }

        fn test_shl(u: u16) {
            use core::ops::Shl;
            let mut u1 = u;
            let mut u1 = u;
            u1 <<= 15i16;
            let mut u2 = u;
            u2 <<= 16i16; // FAILS
        }

        fn test_shl_negative() {
            use core::ops::ShlAssign;
            let mut u1 = 1i16;
            u1.shl_assign(-1i16); // FAILS
        }

        fn test_shr(u: i16) {
            use core::ops::Shr;
            let mut u1 = u;
            u1 >>= 15i16;
            let mut u2 = u;
            u2 >>= 16i16; // FAILS
        }

        fn test_shr_negative() {
            use core::ops::ShrAssign;
            let mut u1 = 1i16;
            u1.shr_assign(-1i16); // FAILS
        }

        #[verifier::spinoff_prover]
        fn test_signed_div() {
            let mut x = 53i8;
            x.div_assign(10i8);
            assert(x == 5);
            let mut x = (-53i8);
            x.div_assign(10i8);
            assert(x == -5);
            let mut x = 53i8;
            x.div_assign((-10i8));
            assert(x == -5);
            let mut x = (-53i8);
            x.div_assign((-10i8));
            assert(x == 5);
            let mut x = (-128i8);
            x.div_assign((-1i8)); // FAILS
        }

        #[verifier::spinoff_prover]
        fn test_signed_mod() {
            let mut x = 53i8;
            x.rem_assign(10i8);
            assert(x == 3);
            let mut x = (-53i8);
            x.rem_assign(10i8);
            assert(x == -3);
            let mut x = 53i8;
            x.rem_assign((-10i8));
            assert(x == 3);
            let mut x = (-53i8);
            x.rem_assign((-10i8));
            assert(x == -3);
            let mut x = (-128i8);
            x.rem_assign((-1i8)); // FAILS
        }
    } => Err(e) => assert_fails(e, 8)
}

test_verify_one_file! {
    #[test] test_arith_assign_signed verus_code! {
        use vstd::prelude::*;
        fn test_signed_div() {
            let mut x = 53i8;
            x /= 10i8;
            assert(x == 5);
            let mut x = (-53i8);
            x /= 10i8;
            assert(x == -5);
            let mut x = 53i8;
            x /= (-10i8);
            assert(x == -5);
            let mut x = (-53i8);
            x /= (-10i8);
            assert(x == 5);
            let mut x = (-128i8);
            x /= (-1i8); // FAILS
        }

        fn test_signed_mod() {
            let mut x = 53i8;
            x %= 10i8;
            assert(x == 3);
            let mut x = (-53i8);
            x %= 10i8;
            assert(x == -3);
            let mut x = 53i8;
            x %= (-10i8);
            assert(x == 3);
            let mut x = (-53i8);
            x %= (-10i8);
            assert(x == -3);
            let mut x = (-128i8);
            x %= (-1i8); // FAILS
        }

        fn test_signed_div0() {
            let mut x = 1i8;
            x /= 0; // FAILS
        }

        fn test_signed_mod0() {
            let mut x = 1i8;
            x %= 0; // FAILS
        }

        fn test_eval_ordering_div() {
            let mut a = false;
            let mut b = false;
            let mut c = false;

            let mut x = -20;

            // rhs first
            *({ a = true; &mut x }) /= { b = a; c = true; -1 };

            assert(x == 20);
            assert(a == true);
            assert(b == false);
            assert(c == true);
        }

        fn test_eval_ordering_mod() {
            let mut a = false;
            let mut b = false;
            let mut c = false;

            let mut x = -20;

            // rhs first
            *({ a = true; &mut x }) %= { b = a; c = true; -1 };

            assert(x == 0);
            assert(a == true);
            assert(b == false);
            assert(c == true);
        }

        fn test_eval_ordering_div_fails() {
            let mut a = false;
            let mut b = false;
            let mut c = false;

            let mut x = -20;

            // rhs first
            *({ a = true; &mut x }) /= { b = a; c = true; -1 };

            assert(x == 20);
            assert(a == true);
            assert(b == false);
            assert(c == true);
            assert(false); // FAILS
        }

        fn test_eval_ordering_mod_fails() {
            let mut a = false;
            let mut b = false;
            let mut c = false;

            let mut x = -20;

            // rhs first
            *({ a = true; &mut x }) %= { b = a; c = true; -1 };

            assert(x == 0);
            assert(a == true);
            assert(b == false);
            assert(c == true);
            assert(false); // FAILS
        }
    } => Err(e) => assert_fails(e, 6)
}

test_verify_one_file! {
    #[test] test_add_overloaded_with_shared_refs_issue3061 verus_code! {
        use vstd::prelude::*;

        pub struct F { pub x: u8 }

        impl vstd::std_specs::ops::AddSpecImpl<F> for F {
            open spec fn obeys_add_spec() -> bool { true }
            open spec fn add_req(self, rhs: F) -> bool { true }
            open spec fn add_spec(self, rhs: F) -> F { F { x: 1 } }
        }

        impl std::ops::Add<F> for F {
            type Output = F;
            fn add(self, rhs: F) -> F { F { x: 1 } }
        }

        impl vstd::std_specs::ops::AddSpecImpl<&F> for &F {
            open spec fn obeys_add_spec() -> bool { true }
            open spec fn add_req(self, rhs: &F) -> bool { true }
            open spec fn add_spec(self, rhs: &F) -> F { F { x: 2 } }
        }

        impl<'a> std::ops::Add<&'a F> for &F {
            type Output = F;
            fn add(self, rhs: &'a F) -> F { F { x: 2 } }
        }

        fn test(a: F, b: F) {
            let c = &a + &b;   // Rust calls <&F as Add<&F>>::add, so c.x == 2
            assert(c.x == 2);
        }

        fn test_fails(a: F, b: F) {
            let c = &a + &b;
            assert(c.x == 1); // FAILS
        }
    } => Err(e) => assert_fails(e, 1)
}

test_verify_one_file! {
    #[test] type_invariant_preserved_for_div_mod verus_code! {
        use vstd::prelude::*;

        fn test_u_div(a: u64, b: u64)
            requires b != 0
        {
            let x = a / b;
            assert(0 <= x <= u64::MAX);
        }

        fn test_i_div(a: i64, b: i64)
            requires
                b != 0,
                a != i64::MIN || b != -1,
        {
            let x = a / b;
            assert(i64::MIN <= x <= i64::MAX);
        }

        fn test_u_mod(a: u64, b: u64)
            requires b != 0
        {
            let x = a % b;
            assert(0 <= x <= u64::MAX);
        }

        fn test_i_mod(a: i64, b: i64)
            requires
                b != 0,
                a != i64::MIN || b != -1,
        {
            let x = a % b;
            assert(i64::MIN <= x <= i64::MAX);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] default_ne verus_code! {
        use vstd::prelude::*;

        pub struct Foo;

        impl PartialEq for Foo {
            fn eq(&self, other: &Self) -> (b: bool)
                ensures b == false
            {
                assume(false);
                false
            }
        }

        fn test(paddr: Foo) {
            let b = paddr != paddr;
            assert(b == true);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] default_ne_with_spec_impl verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialEqSpecImpl;

        pub struct Foo;

        impl PartialEq for Foo {
            fn eq(&self, other: &Self) -> (b: bool) {
                false
            }
        }

        impl PartialEqSpecImpl for Foo {
            open spec fn obeys_eq_spec() -> bool {
                true
            }

            open spec fn eq_spec(&self, other: &Foo) -> bool {
                false
            }
        }

        fn test(paddr: Foo) {
            let b = paddr != paddr;
            assert(b == true);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] default_ne_with_spec_impl2 verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialEqSpecImpl;

        pub struct Foo;

        impl PartialEq for Foo {
            fn eq(&self, other: &Self) -> (b: bool) {
                false
            }
        }

        impl PartialEqSpecImpl for Foo {
            open spec fn obeys_eq_spec() -> bool {
                false
            }

            open spec fn eq_spec(&self, other: &Foo) -> bool {
                false
            }
        }

        fn test(paddr: Foo) {
            let b = paddr != paddr;
            assert(b == true); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    #[test] bare_ops_disallowed ["--allow-hand-written-internal-attrs"] => verus_code! {
        #[verus::internal(verus_macro)]
        #[verus::internal(spec)]
        fn op_minus(x: i8) -> i8 { -x }

        #[verus::internal(verus_macro)]
        #[verus::internal(spec)]
        fn op_div_signed(x: i8, y: i8) -> i8 { x / y }

        #[verus::internal(verus_macro)]
        #[verus::internal(spec)]
        fn op_mod_signed(x: i8, y: i8) -> i8 { x % y }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "bare unary negation (-) in ghost code; it is expected that (-) is translated by the verus macro",
        "bare division operator (/) in ghost code; it is expected that (/) is translated by the verus macro",
        "bare modulo operator (%) in ghost code; it is expected that (%) is translated by the verus macro",
    ])
}

test_verify_one_file! {
    #[test] bool_ineqs verus_code! {
        fn test_lt() {
            let x = (true < true); assert(x == false);
            let x = (false < true); assert(x == true);
            let x = (true < false); assert(x == false);
            let x = (false < false); assert(x == false);
        }

        fn test_le() {
            let x = (true <= true); assert(x == true);
            let x = (false <= true); assert(x == true);
            let x = (true <= false); assert(x == false);
            let x = (false <= false); assert(x == true);
        }

        fn test_gt() {
            let x = (true > true); assert(x == false);
            let x = (false > true); assert(x == false);
            let x = (true > false); assert(x == true);
            let x = (false > false); assert(x == false);
        }

        fn test_ge() {
            let x = (true >= true); assert(x == true);
            let x = (false >= true); assert(x == false);
            let x = (true >= false); assert(x == true);
            let x = (false >= false); assert(x == true);
        }

        fn test_ge_ref() {
            let x = (&true >= &true); assert(x == true);
        }

    } => Ok(())
}

test_verify_one_file! {
    // the result of `/=` and `%=` is in the type's range, as for `/` and `%` (#3069)
    #[test] assign_div_rem_in_range verus_code! {
        use vstd::prelude::*;
        fn div_i64(a: i64, b: i64)
            requires b != 0 && b != -1,
        {
            let mut x = a;
            x /= b;
            assert(i64::MIN <= x <= i64::MAX);
        }
        fn rem_i64(a: i64, b: i64)
            requires b != 0 && b != -1,
        {
            let mut x = a;
            x %= b;
            assert(i64::MIN <= x <= i64::MAX);
        }
        fn div_isize(a: isize, b: isize)
            requires b != 0 && b != -1,
        {
            let mut x = a;
            x /= b;
            assert(isize::MIN <= x <= isize::MAX);
        }
    } => Ok(())
}

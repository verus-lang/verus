#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_const_eval1 verus_code!{
        #[repr(u8)]
        enum TestConst {
            Zero = 0,
            One = 1,
        }
    }  => Ok(())
}

test_verify_one_file! {
    #[test] test_generic_const_eval2 verus_code!{
        const S: usize = 10;
        struct TestConst {
            a: [u8; S],
        }
    }  => Ok(())
}

test_verify_one_file! {
    #[test] test1 verus_code! {
        spec fn f() -> int { 1 }
        const C: u64 = 3 + 5;
        spec const S: int = C as int + f();
        const fn e() -> (u: u64) ensures u == 1 { 1 }
        exec const E: u64 ensures E == 2 { 1 + e() }

        fn test1() {
            let x = C;
            assert(x == 8);
            assert(S == 9);
            let y = E;
            assert(y == 2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test1_fails1 verus_code! {
        spec fn f() -> int { 1 }
        const C: u64 = 3 + 5;
        spec const S: int = C + f();

        fn test1() {
            let x = C;
            assert(x == 8);
            assert(S == 10); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test1_fails2 verus_code! {
        const C: u64 = S;
        const S: u64 = C;
    } => Err(err) => assert_rust_error_msg(err, "cycle detected when simplifying constant for the type system `C`")
}

test_verify_one_file! {
    #[test] test1_fails_const_fn verus_code! {
        fn x() {
        }
        const fn y() {
            x()
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot call non-const function `x` in constant functions")
}

test_verify_one_file! {
    #[test] test1_fails3 verus_code! {
        spec const C: u64 = S;
        spec const S: u64 = C;
    } => Err(err) => assert_vir_error_msg(err, "recursive function must have a `decreases` clause")
}

test_verify_one_file! {
    #[test] test1_fails4 verus_code! {
        spec const C: u64 = add(3, 5);
        const S: int = C + 1;
    } => Err(err) => assert_rust_error_msg_all(err, "mismatched types")
}

test_verify_one_file! {
    #[test] test1_fails5 verus_code! {
        const fn f() -> u64 { 1 }
        const S: u64 = 1 + f();
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `test_crate::f` with mode exec")
}

test_verify_one_file! {
    #[test] test1_fails6 verus_code! {
        const fn e() -> (u: u64) ensures u >= 1 { 1 }
        exec const E: u64 = 1 + e(); // FAILS
    } => Err(e) => assert_vir_error_msg(e, "possible arithmetic underflow/overflow")
}

test_verify_one_file! {
    #[test] test1_fails7 verus_code! {
        exec const E: u64 ensures true { 1 }
        fn test1() {
            proof { let x = E; }
        }
    } => Err(e) => assert_vir_error_msg(e, "cannot read const with mode exec")
}

test_verify_one_file! {
    #[test] test1_fails8 verus_code! {
        exec const E: u64 ensures true { 1 }
        proof fn test1() {
            let x = E;
        }
    } => Err(e) => assert_vir_error_msg(e, "cannot read const with mode exec")
}

test_verify_one_file! {
    #[test] test1_fails9 verus_code! {
        spec const S: u64 = 1;
        fn test1() {
            let x = S;
        }
    } => Err(e) => assert_vir_error_msg(e, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] dual_mode_const_branch_on_spec_const_issue3211 verus_code! {
        pub spec const S: bool = true;
        const C: u8 = if S { 1 } else { 2 };
    } => Err(e) => assert_vir_error_msg(e, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] exec_static_branch_on_spec_const_issue3211 verus_code! {
        pub spec const S: bool = true;
        exec static X: u8 = if S { 1 } else { 2 };
    } => Err(e) => assert_vir_error_msg(e, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] test_used_as_spec verus_code! {
        spec const SPEC_E: u64 = 7;
        #[verifier::when_used_as_spec(SPEC_E)]
        exec const E: u64 ensures E == SPEC_E { 7 }

        fn test1() {
            let y = E;
            assert(y == E);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_use_const_twice verus_code! {
        // This behavior is important if X represents a Cell, for example

        #[verifier::external_body]
        struct X { }

        #[verifier::external_body]
        const fn x() -> X { X{} }

        exec const E: X = x();

        fn test1() {
            // think of 'E' as equivalent to 'x()'. Different calls might
            // return different values. (At least if x contains ghost content)
            let a = E;
            let b = E;
            assert(a == b); // FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file! {
    #[test] static_mut_unsupported verus_code! {
        static mut x: u64 = 0;
    } => Err(e) => assert_vir_error_msg(e, "Verus does not currently support static mut")
}

test_verify_one_file! {
    #[test] test_use_static_twice verus_code! {
        #[verifier::external_body]
        struct X { }

        #[verifier::external_body]
        const fn x() -> X { X{} }

        exec static E: X = x();

        fn test1() {
            // These are 'the same' E
            let a = &E;
            let b = &E;
            assert(a == b);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] spec_dual_mode_unsupported verus_code! {
        static E: u64 = 0;
    } => Err(e) => assert_vir_error_msg(e, "explicitly mark the `static` item as `exec`")
}

test_verify_one_file! {
    #[test] reference_static_from_proof_unsupported verus_code! {
        exec static E: u64 = 0;

        proof fn stuff() {
            let x = E;
        }
    } => Err(e) => assert_vir_error_msg(e, "cannot read static with mode exec")
}

test_verify_one_file! {
    #[test] reference_static_from_spec_unsupported verus_code! {
        exec static E: u64 = 0;

        // It might be feasible to support this, because although the value of `E`
        // is the result of an exec computation, it *is* fixed.
        // However, it would require us to be careful about cyclicity checking.

        spec fn stuff() -> u64 {
            E
        }
    } => Err(e) => assert_vir_error_msg(e, "cannot read static with mode exec")
}

test_verify_one_file! {
    #[test] reference_static_from_dual_mode_const_unsupported verus_code! {
        exec static E: u64 = 0;

        const s: u64 = E;
    } => Err(e) => assert_vir_error_msg(e, "cannot read static with mode exec")
}

test_verify_one_file! {
    #[test] reference_static_from_proof_block_double_move verus_code! {
        struct X { }

        exec static E: X = X{};

        fn stuff() {
            proof {
                let tracked x = E;
                let tracked y = E;
            }
        }
    } => Err(e) => assert_vir_error_msg(e, "cannot read static with mode exec")
}

test_verify_one_file! {
    #[test] statics_get_type_invariants verus_code! {
        exec static E: u64 = 0;

        fn stuff() {
            let j = E;
            assert(j >= 0);
            assert(j <= 0xffff_ffff_ffff_ffff);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] statics_recurse2 verus_code! {
        exec static E: u64 ensures false {
            proof { let x = F; }
            0
        }
        exec static F: u64 ensures false {
            proof { let x = E; }
            0
        }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "cannot read static with mode exec",
        "cannot read static with mode exec",
    ])
}

test_verify_one_file! {
    #[test] const_recurse2 verus_code! {
        exec const D: u64 = 1;
        exec const E: u64 ensures false {
            proof { let x = D; }
            0
        }
        exec const F: u64 ensures false {
            proof { let x = E; }
            0
        }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "cannot read const with mode exec",
        "cannot read const with mode exec",
    ])
}

test_verify_one_file! {
    #[test] return_static_lifetime verus_code! {
        exec static x: u8 = 0;

        fn stuff() -> &'static u8 {
            &x
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] pub_exec_const verus_code! {
        // https://github.com/verus-lang/verus/issues/858
        const fn foo() -> u64 {
            0
        }

        pub exec const FOO: u64 = foo();
    } => Ok(())
}

test_verify_one_file! {
    #[test] statics_atomics verus_code! {
        use vstd::*;

        pub fn heap_init() {
            increment_thread_count();
        }

        exec static THREAD_COUNT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

        #[inline]
        fn increment_thread_count() {
            THREAD_COUNT.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        }

        #[inline]
        pub fn current_thread_count() -> usize {
            THREAD_COUNT.load(core::sync::atomic::Ordering::Relaxed)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] statics_ens_ordering verus_code! {
        pub fn test() {
            test2();
        }

        exec static X: u32 ensures 2 <= X <= 4 { 3 }

        #[inline]
        fn test2() {
            let y = X;
            assert(2 <= y <= 4);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] arrays verus_code! {
        use vstd::prelude::*;

        const MyArray: [u32; 3] = [1, 2, 3];

        proof fn test() {
            assert(MyArray[2] == 3);
        }

        fn exec_test() {
            let x = MyArray[1];
            assert(x == 2);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] arrays_reference [] => verus_code! {
        use vstd::prelude::*;

        const MyArray: &'static [u32; 3] = &[1, 2, 3];

        proof fn test() {
            assert(MyArray[2] == 3);
        }

        fn exec_test() {
            let x = MyArray[1];
            assert(x == 2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] array_out_of_bounds verus_code! {
        use vstd::prelude::*;

        const MyArray: [u32; 3] = [1, 2, 3];

        proof fn test() {
            assert(MyArray[5] == 3);    // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] array_incorrect_value verus_code! {
        use vstd::prelude::*;

        const MyArray: [u32; 3] = [1, 2, 3];

        proof fn test() {
            assert(MyArray[1] == 42);    // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] exec_const_body_with_proof_assert verus_code! {
        spec fn f() -> int { 1 }
        const fn e() -> (u: u64) ensures u == 1 { 1 }
        exec const E: u64 ensures E == 2 {
            assert(f() == 1);
            1 + e()
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] exec_const_body_with_proof_call verus_code! {
        #[verifier::opaque]
        spec fn f() -> int { 1 }
        proof fn e() -> (u: u64)
            ensures
                u == f(),
                u == 1
        {
            reveal(f);
            1
        }
        exec const E: u64 ensures E == f() {
            proof {
                let x = e();
                assert(x == f());
                assert(x == 1);
            }
            assert(1 == f());
            1
        }
    } => Ok(())
}

// This test is now ignored since this example is no longer
// accepted by standard Rust either;
// See https://play.rust-lang.org/?version=stable&mode=debug&edition=2024&gist=10785374b063ad324e94c239589d5ac2
test_verify_one_file! {
    #[ignore] #[test] allow_external_body_const_regression_1322 verus_code! {
        #[verifier(external_body)]
        const A: usize = unimplemented!();
    } => Err(err) => assert_rust_error_msg(err, "evaluation of constant value failed")
}

test_verify_one_file! {
    #[test] allow_external_body_const_regression_1322_1 verus_code! {
        #[verifier::external]
        const fn stuff() -> usize { 0 }

        #[verifier(external_body)]
        const A: usize = stuff();
    } => Ok(())
}

test_verify_one_file! {
    #[ignore] #[test] allow_external_body_const_regression_1322_2 verus_code! {
        #[verifier::external]
        const fn stuff() -> usize { 0 }

        #[verifier(external_body)]
        const A: usize ensures 32 <= A <= 52 { stuff() }
    } => Ok(())
}

test_verify_one_file! {
    #[test] assoc_const verus_code! {
        verus!{
            struct A {}

            impl A {
                pub const X: usize = 3;
                pub const Y: usize = 1usize << A::X;
                exec const B: u8
                    ensures Self::B < 10
                {
                    7
                }
                exec const C: u8
                    ensures Self::C < 10 // FAILS
                {
                    77
                }
            }

            fn test() {
                let x = A::X;
                let y = A::Y;
                assert(x == 3);
                assert(A::X == 3);
                assert(A::Y == 1usize << 3);
                assert(y == 1usize << 3);
                let b = A::B;
                assert(b < 11);
                assert(b < 9); // FAILS
            }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] assoc_const_fn verus_code! {
        struct A {
            u: u64,
        }

        impl A {
            const fn get_a(&self) -> (ret: u64)
                ensures ret == self.u
            {
                self.u
            }

            exec const R: u64 = Self::get_a(&A { u: 5 });

            fn test(&self) {
                let r = Self::get_a(&A { u: 5 });
                assert(r == 5);
            }

            const fn get_a_fail(&self) -> (ret: u64)
                ensures ret != self.u
            {
                return self.u; // FAILS
            }
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] assoc_const_struct verus_code! {
        pub struct Foo {
        }

        impl Foo {
            pub const BAR: Self = Self { };

            pub fn get_bar(&self) -> Foo {
                Foo::BAR
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] static_cross_modules_issue1810 verus_code! {
        mod mod_a {

            use vstd::prelude::*;

            pub exec static FOO: u64 ensures true
            {
                1
            }

        }

        use mod_a::FOO;
        use vstd::prelude::*;

        fn main() {
            if FOO == 1 {}
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] const_with_ensures_issue2175 code! {
        #[verus_spec(ensures true)]
        pub const C: char = 'x';
    } => Ok(())
}

test_verify_one_file! {
    #[test] const_with_ensures_in_verus_macro_issue2175 verus_code! {
        #[verus_spec(ensures true)]
        pub const C: char = 'x';
    } => Err(err) => {
        assert!(err.warnings.len() == 1);
        assert!(err.errors.len() == 1);
        assert!(err.warnings[0].message.contains("#[verus_spec] is likely used inside a verus! block"));
        assert_vir_error_msg(err, "const is marked `exec` mode but also has an internal `open` attribute (note: this can happen if `#[verus_spec(...)]` is used inside the `verus!` macro)");
    }
}

test_verify_one_file! {
    // https://github.com/verus-lang/verus/issues/2659
    // A type parameter from the surrounding `impl` block should be usable in an
    // associated const's type.
    #[test] assoc_const_impl_type_param_issue2659 verus_code! {
        enum Maybe<T> { Nothing, Just(T) }

        struct WrappedU64<T> {
            val: u64,
            t: Maybe<T>,
        }

        struct MyStruct<T> { t: T }

        impl<T> MyStruct<T> {
            const X: WrappedU64<T> = WrappedU64 {
                val: 42,
                t: Maybe::Nothing,
            };
        }

        fn test() {
            let w = MyStruct::<bool>::X;
            assert(w.val == 42);
        }
    } => Ok(())
}

test_verify_one_file! {
    // Referencing the value of a generic associated const should still verify facts
    // about the value, so a false assertion must fail.
    #[test] assoc_const_impl_type_param_fails_issue2659 verus_code! {
        enum Maybe<T> { Nothing, Just(T) }

        struct WrappedU64<T> {
            val: u64,
            t: Maybe<T>,
        }

        struct MyStruct<T> { t: T }

        impl<T> MyStruct<T> {
            const X: WrappedU64<T> = WrappedU64 {
                val: 42,
                t: Maybe::Nothing,
            };
        }

        fn test() {
            let w = MyStruct::<bool>::X;
            assert(w.val == 43); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // A generic associated const whose type does not mention the type parameter,
    // used from a generic function with a trait bound.
    #[test] assoc_const_impl_type_param_bounded_issue2659 verus_code! {
        trait Tr { spec fn v() -> u64; }

        struct S<T> { t: T }

        impl<T: Tr> S<T> {
            const C: u64 = 7;
        }

        fn test<T: Tr>() {
            let c = S::<T>::C;
            assert(c == 7);
        }
    } => Ok(())
}

test_verify_one_file! {
    // A generic associated const whose type refers to an associated type of a trait
    // bound on the impl's type parameter (`T::Assoc` where `T: Tr`).
    #[test] assoc_const_impl_type_param_assoc_type_issue2659 verus_code! {
        trait Tr {
            type Assoc;
        }

        enum Wrapper<A> { Empty, Full(A) }

        struct MyStruct<T> { t: T }

        impl<T: Tr> MyStruct<T> {
            const X: Wrapper<T::Assoc> = Wrapper::Empty;
        }

        fn test<T: Tr>() {
            let w = MyStruct::<T>::X;
            assert(w is Empty);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] exec_attr_spec_const_issue3147 verus_code! {
        #[verifier::exec]
        spec const C: bool = true;
    } => Err(err) => assert_vir_error_msg(err, "conflicting mode attributes: `exec` and `spec`")
}

test_verify_one_file! {
    #[test] conflicting_const_attrs_without_verus_issue3147 code! {
        #[verifier::exec]
        #[verifier::spec]
        const C: u64 = 5;
    } => Err(err) => assert_vir_error_msg(err, "conflicting mode attributes: `exec` and `spec`")
}

// Rust's const evaluator must not observe items changed by ghost erasure.
test_verify_one_file! {
    #[test] array_length_ghost_const verus_code! {
        use vstd::prelude::*;
        spec const N: usize = 5;
        fn f() -> (r: usize) ensures r == 8 {
            let a = [0u8; core::mem::size_of_val(&N)];
            a.len()
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] const_generic_ghost_const verus_code! {
        use vstd::prelude::*;
        spec const N: usize = 5;
        struct S<const K: usize> { a: [u8; K] }
        fn f() { let s = S::<{ core::mem::size_of_val(&N) }> { a: [0; 8] }; }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] const_default_ghost_const verus_code! {
        use vstd::prelude::*;
        spec const N: usize = 5;
        struct S<const K: usize = { core::mem::size_of_val(&N) }> { a: [u8; K] }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] discriminant_ghost_const verus_code! {
        use vstd::prelude::*;
        spec const N: usize = 5;
        #[repr(usize)]
        enum E { A = core::mem::size_of_val(&N) }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] array_length_ghost_proof verus_code! {
        use vstd::prelude::*;
        const proof fn p() {}
        fn f() { let a = [0u8; { p(); 8 }]; }
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `test_crate::p` with mode proof")
}

test_verify_one_file! {
    #[test] array_length_ghost_associated_const verus_code! {
        use vstd::prelude::*;
        struct S;
        trait T { const N: usize; }
        impl T for S { const N: usize = 7; }
        impl S { spec const N: usize = 0; }
        fn f() -> (r: usize) ensures r == 0 {
            let a = [0u8; S::N];
            a.len()
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] array_length_external_exec_const code! {
        use vstd::prelude::*;
        const C: usize = 5;
        const fn c() -> usize { C }
        verus! {
            assume_specification[C] -> usize returns 5usize;
            assume_specification[c]() -> usize returns 5usize;

            fn f() -> (r: usize) ensures r == 5 {
                let a: [u8; C] = [0u8; c()];
                a.len()
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] array_length_ghost_const_in_exec_const verus_code! {
        use vstd::prelude::*;
        spec const N: usize = 5;
        exec const C: usize = {
            let a = [0u8; core::mem::size_of_val(&N)];
            a.len()
        };
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

// Rust's const evaluator checks arithmetic in anonymous constants; Verus does not verify it.
test_verify_one_file! {
    #[test] array_length_arithmetic_not_verified code! {
        use vstd::prelude::*;
        const K: usize = 3;
        verus! {
            assume_specification[K] -> usize;

            fn f() {
                let a = [0u8; (1 << K) - 1];
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] array_length_external_body_signature verus_code! {
        use vstd::prelude::*;
        spec const N: usize = 5;
        #[verifier::external_body]
        fn make() -> [u8; core::mem::size_of_val(&N)] {
            Default::default()
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    // A `match` or `let` in the initializer of an unannotated const keeps the const readable in
    // spec code, as `if` does
    #[test] dual_const_match_and_let_spec_readable verus_code! {
        use vstd::prelude::*;
        pub const K: u8 = 3;
        pub const A: u8 = if K == 0 { 255 } else { 0 };
        pub const B1: u8 = match K { 0 => 255, _ => 0 };
        pub const B2: u8 = match true { true => 1, false => 0 };
        pub const B3: u8 = { let x = 3u8; if x == 0 { 255 } else { 0 } };
        pub const B4: bool = matches!(3u8, 0);
        pub const B5: u8 = match K { 0 => 255, n => n };
        pub const B6: u8 = match Some(7u8) { Some(n) => n, None => 0 };
        pub const B7: u8 = { let (a, b) = (K, 2u8); if a < b { a } else { b } };
        pub const B8: u8 = match K { 0 => 1, 1 => 2, _ => match K { 3 => 9, _ => 0 } };
        pub const B9: u8 = { let y = K; match y { 3 => 4, _ => 5 } };
        struct S;
        impl S {
            const ASSOC: u8 = match K { 0 => 255, _ => 0 };
        }
        proof fn spec_reads() {
            assert(A == 0);
            assert(B1 == 0);
            assert(B2 == 1);
            assert(B3 == 0);
            assert(!B4);
            assert(B5 == 3);
            assert(B6 == 7);
            assert(B7 == 2);
            assert(B8 == 9);
            assert(B9 == 4);
            assert(S::ASSOC == 0);
        }
        fn exec_reads() {
            let a = B1;
            let b = B5;
            assert(a == 0 && b == 3);
        }
        fn wrong() {
            assert(B5 == 4); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // a `match` whose scrutinee reads an exec-only const is rejected, as the read is
    #[test] dual_const_match_on_exec_only_value_rejected verus_code! {
        use vstd::prelude::*;
        exec const E: u8 = 3;
        const M: u8 = match E { 0 => 1, _ => 2 };
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode exec")
}

test_verify_one_file! {
    // a `match` with an arm that calls an exec function is rejected, as the call is
    #[test] dual_const_match_arm_calls_exec_fn_rejected verus_code! {
        use vstd::prelude::*;
        const fn ex() -> u8 { 3 }
        const N: u8 = match 1u8 { 0 => ex(), _ => 1 };
    } => Err(err) => assert_vir_error_msg(err, "with mode exec")
}

test_verify_one_file! {
    // a `let` whose initializer calls an exec function is rejected, as the call is
    #[test] dual_const_let_of_exec_fn_rejected verus_code! {
        use vstd::prelude::*;
        const fn ex() -> u8 { 3 }
        const L: u8 = { let x = ex(); x };
    } => Err(err) => assert_vir_error_msg(err, "with mode exec")
}

test_verify_one_file! {
    // A panic in a const item: evaluating it is a compile error for the instance that reaches
    // it, so the const's spec value there is an arbitrary value of its type, and the const is
    // spec-readable (the shape of deranged's `NICHE`)
    #[test] dual_const_panic_arm_has_arbitrary_spec_value verus_code! {
        use vstd::prelude::*;
        pub const K: u8 = 3;
        pub const P: u8 = if K == 0 { panic!("x") } else { 0 };
        pub const R: u8 = if K == 3 { 9 } else { unreachable!() };
        pub const T: u8 = match K { 3 => 7, _ => unimplemented!() };
        pub struct S<const MIN: u8, const MAX: u8>(pub u8);
        impl<const MIN: u8, const MAX: u8> S<MIN, MAX> {
            pub const NICHE: u8 =
                if MIN == u8::MIN && MAX == u8::MAX { panic!("full") }
                else if MIN == u8::MIN { u8::MAX } else { u8::MIN };
            pub fn is_niche(&self) -> (r: bool)
                ensures r == (self.0 == Self::NICHE),
            { self.0 == Self::NICHE }
            pub fn niche_spec(&self) -> bool { self.0 == Self::NICHE }
        }
        proof fn spec_reads() {
            assert(P == 0);
            assert(R == 9);
            assert(T == 7);
        }
        proof fn spec_reads_generic<const MIN: u8, const MAX: u8>()
            requires MIN == u8::MIN && MAX < u8::MAX,
        {
            assert(S::<MIN, MAX>::NICHE == u8::MAX);
        }
        fn exec_reads() -> (r: u8)
            ensures r == 0,
        {
            P
        }
    } => Ok(())
}

test_verify_one_file! {
    // the spec value of the panic arm is unconstrained: nothing is learned about it
    #[test] dual_const_panic_arm_value_is_unconstrained verus_code! {
        use vstd::prelude::*;
        pub struct S<const N: u8>;
        impl<const N: u8> S<N> {
            pub const V: u8 = if N == 3 { panic!("three") } else { 7 };
        }
        proof fn other<const N: u8>()
            requires N != 3,
        {
            assert(S::<N>::V == 7);
        }
        proof fn three<const N: u8>()
            requires N == 3,
        {
            assert(S::<N>::V == 7); // FAILS
        }
        proof fn three_other<const N: u8>()
            requires N == 3,
        {
            assert(S::<N>::V != 7); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    // a panic arm does not make an exec call in another arm acceptable
    #[test] dual_const_panic_arm_with_exec_only_call_rejected verus_code! {
        use vstd::prelude::*;
        const fn ex() -> u8 { 3 }
        const K: u8 = 1;
        const N: u8 = if K == 0 { panic!("x") } else { ex() };
    } => Err(err) => assert_vir_error_msg(err, "with mode exec")
}

test_verify_one_file! {
    // shortcut: an `assert!` in a const item (a panic in a statement, of type `()`) is not a
    // panic arm; it is rejected as it was
    #[test] dual_const_assert_statement_rejected verus_code! {
        use vstd::prelude::*;
        const K: u8 = 3;
        const Q: u8 = { assert!(K > 0); 5 };
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `core::panicking::panic` with mode exec")
}

// A const whose spec value is `arbitrary()` where its initializer panics gives proof code no
// value: rustc evaluates a const of a generic impl only where compiled code reads it, so the
// instance that proof code reads need not have a value of its type. `Bad` has no value that
// satisfies its type invariant, and `use_type_invariant` on a proof value of it proves false.
const CONST_BAD: &str = verus_code_str! {
    use vstd::prelude::*;
    pub struct Bad { x: u8 }
    impl Bad {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool { self.x > 5 && self.x < 3 }
    }
    pub struct G<const N: u8>;
    impl<const N: u8> G<N> {
        pub const B: Bad = if N == 0 { panic!("x") } else { panic!("y") };
        pub const W: Bad = Self::B;
    }
};

test_verify_one_file! {
    #[test] const_panic_arm_type_invariant_rejected CONST_BAD.to_string() + verus_code_str! {
        proof fn from_const() ensures false {
            let tracked b = &G::<1>::B;
            use_type_invariant(b);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file_with_options! {
    #[test] const_panic_arm_type_invariant_rejected_no_cheating ["--no-cheating"] => CONST_BAD.to_string() + verus_code_str! {
        proof fn from_const() ensures false {
            let tracked b = &G::<1>::B;
            use_type_invariant(b);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    // a const of such a const
    #[test] const_panic_arm_const_of_const_rejected CONST_BAD.to_string() + verus_code_str! {
        proof fn from_const() ensures false {
            let tracked b = &G::<1>::W;
            use_type_invariant(b);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    // a `tracked` parameter
    #[test] const_panic_arm_tracked_argument_rejected CONST_BAD.to_string() + verus_code_str! {
        proof fn takes(tracked b: &Bad) ensures false { use_type_invariant(b); }
        proof fn from_const() ensures false { takes(&G::<1>::B) }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    // an associated const of a trait impl is checked as before: a panic in it is still rejected
    #[test] const_panic_arm_trait_const_rejected CONST_BAD.to_string() + verus_code_str! {
        pub trait Tr { const T: Bad; }
        impl<const N: u8> Tr for G<N> {
            const T: Bad = if N == 0 { panic!("x") } else { panic!("y") };
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `core::panicking::panic")
}

test_verify_one_file! {
    #[test] const_panic_arm_trait_default_const_rejected CONST_BAD.to_string() + verus_code_str! {
        pub trait Tr { const T: Bad = panic!("d"); }
        impl<const N: u8> Tr for G<N> {}
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `core::panicking::panic")
}

test_verify_one_file! {
    // a trait const cannot read an inherent const with a panic arm: `T::T` for a generic `T` could
    // be that value, and trait consts are not marked
    #[test] const_panic_arm_read_by_trait_const_rejected CONST_BAD.to_string() + verus_code_str! {
        pub trait Tr { const T: Bad; }
        pub struct A;
        impl Tr for A { const T: Bad = G::<1>::B; }
    } => Err(err) => assert_vir_error_msg(err, "cannot read a const whose value is arbitrary")
}

test_verify_one_file! {
    #[test] const_of_const_panic_arm_read_by_trait_const_rejected CONST_BAD.to_string() + verus_code_str! {
        pub trait Tr { const T: Bad; }
        pub struct A;
        impl Tr for A { const T: Bad = G::<1>::W; }
    } => Err(err) => assert_vir_error_msg(err, "cannot read a const whose value is arbitrary")
}

test_verify_one_file! {
    #[test] const_panic_arm_read_by_trait_default_const_rejected CONST_BAD.to_string() + verus_code_str! {
        pub trait Tr { const T: Bad = G::<1>::B; }
    } => Err(err) => assert_vir_error_msg(err, "cannot read a const whose value is arbitrary")
}

test_verify_one_file! {
    // (also with the read in a spec-only position of the initializer)
    #[test] const_panic_arm_read_by_trait_const_generic_rejected CONST_BAD.to_string() + verus_code_str! {
        pub trait Tr { const T: Bad; }
        impl<const N: u8> Tr for G<N> { const T: Bad = G::<N>::B; }
    } => Err(err) => assert_vir_error_msg(err, "cannot read a const whose value is arbitrary")
}

test_verify_one_file! {
    #[test] trait_const_calling_arbitrary_rejected CONST_BAD.to_string() + verus_code_str! {
        pub trait Tr { const T: Bad; }
        pub struct A;
        impl Tr for A { const T: Bad = arbitrary(); }
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `vstd::pervasive::arbitrary`")
}

const TRAIT_CONST_PROOF: &str = verus_code_str! {
    use vstd::prelude::*;
    pub trait Tr { const N: usize; const E: Empty; const D: usize = 7; }
    pub struct Empty { pub x: u8 }
    pub struct A;
    impl Tr for A { const N: usize = 3; const E: Empty = Empty { x: 0 }; }
    proof fn take(tracked n: usize) {}
    proof fn take_empty(tracked x: Empty) {}
};

test_verify_one_file! {
    // reads of trait consts have the modes they have without the match/let rule
    #[test] trait_const_reads_are_proof TRAIT_CONST_PROOF.to_string() + verus_code_str! {
        proof fn f() {
            take(<A as Tr>::N);
            take(A::N);
            take(<A as Tr>::D);
            take_empty(<A as Tr>::E);
            let tracked n = <A as Tr>::N;
        }
        proof fn g<T: Tr>() {
            take(T::N);
            let tracked n = T::N;
            take_empty(T::E);
            take(T::D);
        }
        fn h<T: Tr>() -> (r: usize) ensures r == T::N { T::N }
    } => Ok(())
}

test_verify_one_file! {
    #[test] trait_const_generic_spec_uses_unchanged TRAIT_CONST_PROOF.to_string() + verus_code_str! {
        proof fn f<T: Tr>() requires T::N == 3 ensures T::N + 1 == 4 { let n = T::N; assert(n == 3); }
    } => Ok(())
}

test_verify_one_file! {
    // a const that reads trait consts is not marked
    #[test] const_reading_trait_consts_is_proof TRAIT_CONST_PROOF.to_string() + verus_code_str! {
        pub struct H<T>(T);
        impl<T: Tr> H<T> { pub const Y: usize = T::N; }
        pub const X: usize = <A as Tr>::N;
        proof fn f() { take(X); let tracked x = X; take(H::<A>::Y); }
        proof fn g<T: Tr>() { take(H::<T>::Y); }
    } => Ok(())
}

test_verify_one_file! {
    // the arithmetic of trait consts is not checked, as without the match/let rule
    #[test] trait_const_arithmetic_not_checked verus_code! {
        pub trait Tr {
            const T: u8;
            const D: u8 = Self::T + 1;
        }
        pub struct G<const N: u8>;
        impl<const N: u8> Tr for G<N> {
            const T: u8 = N + 1;
        }
        pub trait Tr2: Tr { const K: u8; const E: u8 = Self::K - 1; }
        impl<const N: u8> Tr2 for G<N> { const K: u8 = N * 2; }
    } => Ok(())
}

test_verify_one_file! {
    // a `match` in a trait const is still rejected
    #[test] trait_impl_const_match_rejected verus_code! {
        pub trait Tr { const T: u8; }
        pub struct A;
        impl Tr for A { const T: u8 = match 3u8 { 0 => 1, n => n }; }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode exec")
}

test_verify_one_file! {
    // a `let` in a trait const is still rejected
    #[test] trait_impl_const_let_initializer_rejected verus_code! {
        pub trait Pack { const LEN: usize; const BITS: usize; }
        pub struct S;
        impl Pack for S {
            const LEN: usize = 3;
            const BITS: usize = { let shift = Self::LEN - 1; shift + 4 };
        }
    } => Err(err) => assert_vir_error_msg(err, "exec code cannot initialize non-exec variables")
}

test_verify_crates! {
    // across crates: a trait const reads a const of another crate that has a panic arm
    #[test] const_panic_arm_read_by_trait_const_other_crate_rejected [
        "a" => CONST_BAD.to_string(),
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            pub trait Tr { const T: Bad; }
            pub struct A;
            impl Tr for A { const T: Bad = G::<1>::B; }
        },
    ] => Err(err) => assert_vir_error_msg(err, "cannot read a const whose value is arbitrary")
}

test_verify_crates! {
    #[test] trait_const_read_other_crate [
        "a" => TRAIT_CONST_PROOF.to_string() + verus_code_str! {
            pub proof fn pub_take(tracked n: usize) {}
            pub proof fn pub_take_empty(tracked x: Empty) {}
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            proof fn f() { pub_take(<A as Tr>::N); pub_take_empty(<A as Tr>::E); }
            proof fn g<T: Tr>() { pub_take(T::N); pub_take_empty(T::E); }
        },
    ] => Ok(())
}

test_verify_crates! {
    // across crates
    #[test] const_panic_arm_other_crate_rejected [
        "a" => CONST_BAD.to_string(),
        "b" => verus_code! {
            use vstd::prelude::*;
            proof fn from_const() ensures false {
                let tracked b = &a::G::<1>::B;
                use_type_invariant(b);
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_crates! {
    #[test] const_panic_arm_const_of_const_other_crate_rejected [
        "a" => CONST_BAD.to_string(),
        "b" => verus_code! {
            use vstd::prelude::*;
            proof fn from_const() ensures false {
                let tracked b = &a::G::<1>::W;
                use_type_invariant(b);
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    // spec reads of such a const are unchanged
    #[test] const_panic_arm_spec_reads_unchanged verus_code! {
        use vstd::prelude::*;
        pub struct R<const MIN: u8>;
        impl<const MIN: u8> R<MIN> {
            pub const C: u8 = if MIN == 0 { panic!("zero") } else { MIN };
        }
        proof fn spec_read<const MIN: u8>()
            requires MIN > 0,
        {
            let x = R::<MIN>::C;
            assert(x == MIN);
        }
        proof fn spec_read_zero() {
            let x = R::<0>::C;
            assert(x == x);
        }
    } => Ok(())
}

test_verify_one_file! {
    // a `let` and a `match` in the initializer of an associated const of an inherent impl: the
    // value is readable, and the initializer is verified as that of a free const is
    #[test] inherent_assoc_const_let_initializer_spec_readable verus_code! {
        pub struct S;
        impl S {
            const LEN: usize = 3;
            const BITS: usize = {
                let shift = Self::LEN - 1;
                shift + 4
            };
            const INHERENT: usize = { let n = 2usize; n * 3 };
            const M: usize = match Self::LEN { 3 => 10, _ => 0 };
        }
        fn uses() -> usize {
            S::BITS + S::INHERENT + S::M
        }
        proof fn spec_reads() {
            assert(S::BITS == 6);
            assert(S::INHERENT == 6);
            assert(S::M == 10);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] inherent_assoc_const_let_initializer_is_verified verus_code! {
        pub struct S;
        impl S {
            const LEN: usize = 3;
            const BITS: usize = {
                let shift = 1usize << (Self::LEN - 1);
                shift | (shift - 1) // FAILS
            };
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // an associated const of a type with const generic parameters, defined by a `match` on them
    #[test] inherent_assoc_const_match_const_generics verus_code! {
        use vstd::prelude::*;
        pub struct S<const MIN: u8, const MAX: u8>(pub u8);
        impl<const MIN: u8, const MAX: u8> S<MIN, MAX> {
            pub const NICHE_IF: u8 = if MIN == u8::MIN { u8::MAX } else { u8::MIN };
            pub const NICHE: u8 = match (MIN, MAX) {
                (u8::MIN, _) => u8::MAX,
                (_, u8::MAX) => 7,
                _ => if MIN == 3 { panic!("no") } else { u8::MIN },
            };
            pub fn is_niche(&self) -> (r: bool)
                ensures r == (self.0 == Self::NICHE),
            { self.0 == Self::NICHE }
        }
        proof fn values() {
            assert(S::<0, 5>::NICHE == 255);
            assert(S::<1, 255>::NICHE == 7);
            assert(S::<1, 5>::NICHE == 0);
        }
    } => Ok(())
}

test_verify_one_file! {
    // arithmetic in an inherent associated const of a generic impl is checked, as on main
    #[test] inherent_assoc_const_arithmetic_checked verus_code! {
        pub struct G<const N: u8>;
        impl<const N: u8> G<N> {
            pub const K: u8 = N * 2; // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

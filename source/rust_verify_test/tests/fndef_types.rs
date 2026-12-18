#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] basic_test ["vstd"] => verus_code! {
        fn llama(x: u8) -> (b: bool)
            requires x == 4 || x == 7,
            ensures b == (x == 4)
        {
            x == 4
        }

        fn test() {
            let t = llama;

            let b = t(4);
            assert(b);

            let b = t(7);
            assert(!b);

            assert(forall |x| (x == 4 || x == 7) ==> call_requires(llama, (x,)));
            assert(forall |x, y| call_ensures(llama, (x,), y) ==> x == 4 ==> y);
            assert(forall |x, y| call_ensures(llama, (x,), y) ==> x == 7 ==> !y);
        }

        fn test2() {
            let t = llama;

            let b = t(4);
            assert(!b);     // FAILS
        }

        fn test3() {
            let t = llama;

            t(12); // FAILS
        }

        fn test4() {
            assert(forall |x| (x == 5) ==> call_requires(llama, (x,))); // FAILS
        }

        fn test5() {
            assert(forall |x, y| call_ensures(llama, (x,), y) ==> x == 4 ==> !y); // FAILS
        }

        fn takes_fn1<F: Fn(u8) -> bool>(f: F)
            requires
                call_requires(f, (4,)),
                call_requires(f, (7,)),
                forall |x, y| call_ensures(f, (x,), y) ==> x == 4 ==> y
        {
        }

        fn test_take1() {
            takes_fn1(llama);
        }

        fn takes_fn2<F: Fn(u8) -> bool>(f: F)
            requires
                call_requires(f, (6,)),
        {
        }

        fn test_take2() {
            takes_fn2(llama); // FAILS
        }

        fn takes_fn3<F: Fn(u8) -> bool>(f: F)
            requires
                forall |x, y| call_ensures(f, (x,), y) ==> x == 7 ==> y
        {
        }

        fn test_take3() {
            takes_fn3(llama); // FAILS
        }
    } => Err(err) => assert_fails(err, 6)
}

test_verify_one_file_with_options! {
    #[test] generics_test ["vstd"] => verus_code! {
        fn llama<T>(x: T, y: T, z: T) -> (b: bool)
            requires x == y,
            ensures b == (y == z),
        {
            // We can't actually implement this, but it doesn't matter for the test
            assume(false);
            true
        }

        fn test() {
            let t = llama;

            let b = t(4, 4, 6);
            assert(!b);

            let b = t(4, 4, 4);
            assert(b);

            assert(forall |x: u8, y: u8, z: u8| (x == y) ==> call_requires(llama, (x,y,z)));
            assert(forall |x: u8, y: u8, z: u8, b| call_ensures(llama, (x,y,z),b) ==> b == (y == z));
        }

        fn test2() {
            let t = llama;

            let b = t(4, 4, 4);
            assert(!b);     // FAILS
        }

        fn test3() {
            let t = llama;

            t(12, 13, 14); // FAILS
        }

        fn test4() {
            assert(forall |x: u8, y: u8, z: u8| (y == z) ==> call_requires(llama, (x,y,z))); // FAILS
        }

        fn test5() {
            assert(forall |x: u8, y: u8, z: u8, b| call_ensures(llama, (x,y,z),b) ==> b == (y != z)); // FAILS
        }

        struct X { x: u8 }

        fn takes_fn1<F: Fn(X, X, X) -> bool>(f: F)
            requires
                call_requires(f, (X { x: 4 }, X { x: 4 } , X { x: 4 })),
                call_requires(f, (X { x: 7 }, X { x: 7 } , X { x: 4 })),
                forall |x: X, y: X, z: X, b| call_ensures(f, (x,y,z), b) ==> b == (y == z)
        {
        }

        fn test_take1() {
            takes_fn1(llama);
        }

        fn takes_fn2<F: Fn(u8, u8, u8) -> bool>(f: F)
            requires
                call_requires(f, (6,7,8)),
        {
        }

        fn test_take2() {
            takes_fn2(llama); // FAILS
        }

        fn takes_fn3<F: Fn(u8, u8, u8) -> bool>(f: F)
            requires
                forall |x: u8, y: u8, z: u8, b| call_ensures(f, (x,y,z), b) ==> b == (y != z)
        {
        }

        fn test_take3() {
            takes_fn3(llama); // FAILS
        }

        fn takes_fn4<T, F: Fn(T, T, T) -> bool>(f: F)
            requires
                forall |x: T, y: T, z: T, b| call_ensures(f, (x,y,z), b) ==> b == (y != z)
        {
        }

        fn test_take4() {
            takes_fn4(llama::<u8>); // FAILS
        }

    } => Err(err) => assert_fails(err, 7)
}

test_verify_one_file_with_options! {
    #[test] with_trait ["vstd"] => verus_code! {
        trait Tr : Sized {
            fn llama(self, y: Self, z: Self) -> (b: bool)
                requires self == y,
                ensures b == (y == z);
        }

        struct X {
            t: u8,
        }

        impl Tr for X {
            fn llama(self, y: Self, z: Self) -> (b: bool)
            {
                assume(false);
                true
            }
        }

        fn test() {
            let t = <X as Tr>::llama;

            let x = X { t: 4 };
            let y = X { t: 4 };
            let z = X { t: 6 };

            let b = t(x, y, z);
            assert(!b);

            let x = X { t: 4 };
            let y = X { t: 4 };
            let z = X { t: 4 };

            let b = t(x, y, z);
            assert(b);

            assert(forall |x: X, y: X, z: X| (x == y) ==> call_requires(X::llama, (x,y,z)));
            assert(forall |x: X, y: X, z: X, b| call_ensures(X::llama, (x,y,z),b) ==> b == (y == z));
        }

        fn test2() {
            let t = <X as Tr>::llama;

            let x = X { t: 4 };
            let y = X { t: 4 };
            let z = X { t: 4 };

            let b = t(x, y, z);
            assert(!b);     // FAILS
        }

        fn test3() {
            let t = <X as Tr>::llama;

            let x = X { t: 12 };
            let y = X { t: 13 };
            let z = X { t: 14 };

            t(x, y, z); // FAILS
        }

        fn test4() {
            assert(forall |x: X, y: X, z: X| (y == z) ==> call_requires(X::llama, (x,y,z))); // FAILS
        }

        fn test5() {
            assert(forall |x: X, y: X, z: X, b| call_ensures(X::llama, (x,y,z),b) ==> b == (y != z)); // FAILS
        }

        fn takes_fn1<F: Fn(X, X, X) -> bool>(f: F)
            requires
                call_requires(f, (X { t: 4 }, X { t: 4 } , X { t: 4 })),
                call_requires(f, (X { t: 7 }, X { t: 7 } , X { t: 4 })),
                forall |x: X, y: X, z: X, b| call_ensures(f, (x,y,z), b) ==> b == (y == z)
        {
        }

        fn test_take1() {
            takes_fn1(X::llama);
        }

        fn takes_fn2<F: Fn(X, X, X) -> bool>(f: F)
            requires
                call_requires(f, (X { t: 6 }, X { t: 7 }, X { t: 8 })),
        {
        }

        fn test_take2() {
            takes_fn2(X::llama); // FAILS
        }

        fn takes_fn3<F: Fn(X, X, X) -> bool>(f: F)
            requires
                forall |x: X, y: X, z: X, b| call_ensures(f, (x,y,z), b) ==> b == (y != z)
        {
        }

        fn test_take3() {
            takes_fn3(X::llama); // FAILS
        }

        fn takes_fn4<T, F: Fn(T, T, T) -> bool>(f: F)
            requires
                forall |x: T, y: T, z: T, b| call_ensures(f, (x,y,z), b) ==> b == (y != z)
        {
        }

        fn test_take4() {
            takes_fn4(X::llama); // FAILS
        }
    } => Err(err) => assert_fails(err, 7)
}

test_verify_one_file! {
    #[test] spec_fn_error verus_code! {
        spec fn foo() -> bool { true }

        fn test() {
            let x = foo;
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use a function as a value unless it has mode `exec`")
}

test_verify_one_file! {
    #[test] proof_fn_error verus_code! {
        proof fn foo() -> bool { true }

        fn test() {
            let x = foo;
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use a function as a value unless it has mode `exec`")
}

test_verify_one_file! {
    #[test] proof_fn_error2 verus_code! {
        proof fn foo() -> bool { true }

        spec fn test() -> bool {
            call_requires(foo, ())
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use a function as a value unless it has mode `exec`")
}

test_verify_one_file! {
    #[test] external_fn_error verus_code! {
        #[verifier::external]
        fn foo() -> bool { true }

        spec fn test() -> bool {
            call_requires(foo, ())
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use function `test_crate::foo` which is ignored")
}

test_verify_one_file! {
    #[test] mut_params_error verus_code! {
        use vstd::prelude::*;

        fn stuff(x: &mut u8)
            requires *x < 5
            ensures *final(x) == *old(x) + 1
        {
            *x += 1;
        }

        fn test() {
            let stuff_fn = stuff;
            let mut x = 0;
            stuff_fn(&mut x);
            assert(x == 1);
        }

        fn test2() {
            let stuff_fn = stuff;
            let mut x = 0;
            stuff_fn(&mut x);
            assert(x == 1);
            assert(false); // FAILS
        }

        fn test3() {
            let stuff_fn = stuff;
            let mut x = 20;
            stuff_fn(&mut x); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] recursion1 verus_code! {
        fn test(x: u8)
            requires call_requires(test, (x,)),
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion2 verus_code! {
        #[verifier::prophetic]
        spec fn s(x: u8) -> bool {
            call_requires(test, (x,))
        }

        fn test(x: u8)
            requires s(x),
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion3 verus_code! {
        #[verifier::prophetic]
        spec fn s(x: u8) -> bool {
            call_requires(test, (x,))
        }

        fn test(x: u8)
            ensures s(x),
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion4 verus_code! {
        #[verifier::prophetic]
        spec fn s(x: u8) -> bool {
            call_ensures(test, (x,), ())
        }

        fn test(x: u8)
            requires s(x),
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion5_okay verus_code! {
        // This is ok because we're only referencing the *type* FnDef(test),
        // but not the 'requires' or 'ensures',
        // which is just a singleton.
        fn test(x: u8)
            requires test == test,
        {
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] recursion6_via_fn_once verus_code! {
        use vstd::prelude::*;
        #[verifier::prophetic]
        spec fn foo<F: FnOnce(u8) -> bool>(f: F) -> bool {
            call_requires(f, (0,))
        }

        fn test(x: u8) -> bool
            requires foo(test)
        {
            false
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion7_via_fn_once verus_code! {
        use vstd::prelude::*;
        #[verifier::prophetic]
        spec fn foo<F: FnOnce<(u8,)>>(f: F) -> bool {
            call_requires(f, (0,))
        }

        fn test(x: u8) -> bool
            requires foo(test)
        {
            false
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion8_via_fn_once verus_code! {
        use vstd::prelude::*;
        spec fn foo<F: FnOnce(u8) -> bool>(f: F) -> bool;

        fn test(x: u8) -> bool
            requires foo(test)
        {
            false
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion9_via_fn_once_with_ref verus_code! {
        use vstd::prelude::*;
        spec fn foo<F: FnOnce(u8) -> bool>(f: F) -> bool;

        fn test(x: u8) -> bool
            requires foo(&test)
        {
            false
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion10_via_fn verus_code! {
        use vstd::prelude::*;
        #[verifier::prophetic]
        spec fn foo<F: Fn(u8)>(f: F) -> bool {
            call_requires(f, (0,))
        }

        fn test(x: u8)
            requires foo(test)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion11_via_fn_mut verus_code! {
        use vstd::prelude::*;
        #[verifier::prophetic]
        spec fn foo<F: FnMut(u8)>(f: F) -> bool {
            call_requires(f, (0,))
        }

        fn test(x: u8)
            requires foo(test)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion12_via_trait_impl_in_function_generics verus_code! {
        trait Tr {
            #[verifier::prophetic]
            spec fn stuff(&self) -> bool;
        }

        trait Qr {
        }

        impl<T> Tr for T
          where T: Qr
        {
            // cyclic dependency with alpaca
            #[verifier::prophetic]
            spec fn stuff(&self) -> bool {
                alpaca(*self)
            }
        }

        #[verifier::prophetic]
        spec fn alpaca<T: Qr>(qr: T) -> bool {
            // depends on the bound `T: Tr`
            // which depends on the implementation `T: Qr --> T: Tr`
            // which in turn depends on `alpaca`
            call_requires(test::<T>, (0,))
        }

        // The definition of `test` itself is fine
        fn test<T: Tr>(x: u8)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "self-reference in a definition")
}

test_verify_one_file! {
    #[test] recursion13_via_trait_impl_in_function_generics verus_code! {
        trait Tr {
            #[verifier::prophetic]
            spec fn stuff(&self) -> bool;
        }

        struct X { }

        impl Tr for X
        {
            // cyclic dependency with alpaca
            #[verifier::prophetic]
            spec fn stuff(&self) -> bool {
                alpaca()
            }
        }

        #[verifier::prophetic]
        spec fn alpaca() -> bool {
            // depends on the bound `X: Tr`
            // which depends on the above trait impl
            // which in turn depends on `alpaca`
            call_ensures(test::<X>, (0,), ())
        }

        // The definition of `test` itself is fine
        fn test<T: Tr>(x: u8)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "self-reference in a definition")
}

test_verify_one_file! {
    #[test] recursion14_via_fn_with_requires_ensures verus_code! {
        use vstd::prelude::*;

        #[verifier::prophetic]
        spec fn foo<F: FnWithRequiresEnsures<(u8,), ()>>(f: F) -> bool {
            f.requires((0,))
        }

        fn test(x: u8)
            requires foo(test)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion15_via_fn_with_requires_ensures verus_code! {
        use vstd::prelude::*;

        #[verifier::prophetic]
        spec fn foo<F: FnWithRequiresEnsures<(u8,), ()>>(f: F) -> bool {
            f.requires((0,))
        }

        fn test(x: u8)
            requires foo(test)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion16_via_trait_impl_in_function_generics_fn_with_requires_ensures verus_code! {
        use vstd::prelude::*;

        trait Tr {
            #[verifier::prophetic]
            spec fn stuff(&self) -> bool;
        }

        struct X { }

        impl Tr for X
        {
            // cyclic dependency with alpaca
            #[verifier::prophetic]
            spec fn stuff(&self) -> bool {
                alpaca()
            }
        }

        #[verifier::prophetic]
        spec fn alpaca() -> bool {
            // depends on the bound `X: Tr`
            // which depends on the above trait impl
            // which in turn depends on `alpaca`
            (test::<X>).requires((0,))
        }

        // The definition of `test` itself is fine
        fn test<T: Tr>(x: u8)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "self-reference in a definition")
}

test_verify_one_file! {
    #[test] recursion17_via_const verus_code! {
        #[verifier::prophetic]
        spec const x: bool = call_requires(f, (0,));

        fn f(y: u8)
            requires (y == 0) != x,
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion18_via_trait_function_with_extended_ensures verus_code! {
        trait Tr {
            fn stuff(&self) -> bool;
        }

        struct X { }

        impl Tr for X {
            fn stuff(&self) -> (res: bool)
                ensures call_ensures(X::stuff, (&self,), res)
            {
                true
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] recursion19_via_trait_function_ensures verus_code! {
        trait Tr {
            fn stuff(&self) -> (res: bool)
                ensures call_ensures(Self::stuff, (&self,), res);
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] recursion20_via_trait_function_requires verus_code! {
        trait Tr {
            fn stuff(&self) -> (res: bool)
                requires call_requires(Self::stuff, (&self,));
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file! {
    #[test] exec_calling1 verus_code! {
        use vstd::*;
        fn a() {
            let x = b;
            x(0);
        }

        fn b(i: u8)
        {
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] exec_calling2 verus_code! {
        use vstd::*;
        fn a() {
            let x = b;
            x();
        }

        fn b()
        {
        }
    } => Ok(())
}

// TODO this is kind of a bad error message, but we should revisit and allow this
test_verify_one_file! {
    #[test] exec_recursion_mutual verus_code! {
        use vstd::*;

        fn a() {
            let x = b;
            x();
        }

        fn b() {
            let y = a;
            y();
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

// ignore; no-vstd flag doesn't work with test harness right now
test_verify_one_file! {
    #[ignore] #[test] exec_calling_no_vstd verus_code! {
        fn a() {
            let x = b;
            x(0);
        }

        fn b(i: u8)
        {
        }
    } => Err(err) => assert_vir_error_msg(err, "non-static calls are not supported with `--no-vstd`")
}

test_verify_one_file! {
    #[test] test_function_takes_trait_bound verus_code! {
        trait Tr {
            spec fn foo(&self) -> bool;
        }

        struct X { u: u64, }

        impl Tr for X {
            uninterp spec fn foo(&self) -> bool;
        }

        fn stuff<T: Tr>(t: T)
            requires t.foo();

        proof fn test(x: X) {
            assert(call_requires(stuff::<X>, (x,)) <== x.foo());
        }

        proof fn test2<T: Tr>(t: T) {
            assert(call_requires(stuff::<T>, (t,)) <== t.foo());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_by_compute verus_code! {
        fn stuff(x: u8)
            requires x == 0,
        { }

        proof fn test2() {
            assert(call_requires(stuff, (0,)) == true) by(compute);
        }

        proof fn test() {
            // We could support this, but it probably isn't very important
            assert(call_requires(stuff, (0,)) == true) by(compute_only); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] test_requires_ensures_off_trait_func verus_code! {
        trait Tr {
            fn stuff(&self, x: u8) -> (b: bool)
                requires x <= 5,
                ensures (b == (x == 0));
        }

        struct X { }

        impl Tr for X {
            fn stuff(&self, x: u8) -> (b: bool)
            {
                x == 0
            }
        }

        proof fn test_req(x: X) {
            assert(call_requires(<X as Tr>::stuff, (&x, 0)));
            assert(call_requires(<X as Tr>::stuff, (&x, 20))); // FAILS
        }

        proof fn test_ens(x: X) {
            assert(!call_ensures(<X as Tr>::stuff, (&x, 0), false));
            assert(!call_ensures(<X as Tr>::stuff, (&x, 0), true)); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] test_requires_ensures_off_trait_func_generically verus_code! {
        trait Tr {
            fn stuff(&self, x: u8) -> (b: bool)
                requires x <= 5,
                ensures (b == (x == 0));
        }

        proof fn test_req<X: Tr>(x: X) {
            assert(call_requires(X::stuff, (&x, 0)));
            assert(call_requires(X::stuff, (&x, 20))); // FAILS
        }

        proof fn test_ens<X: Tr>(x: X) {
            assert(!call_ensures(X::stuff, (&x, 0), false));
            assert(!call_ensures(X::stuff, (&x, 0), true)); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] test_ensures_extension verus_code! {
        trait Tr {
            fn stuff(&self) -> (res: u8)
                ensures res % 2 == 0;
        }

        struct X { t: u8 }

        impl Tr for X {
            fn stuff(&self) -> (res: u8)
                ensures 0 <= res <= self.t
            {
                0
            }
        }

        fn test1(t: u8, res: u8) {
            let x = X { t: t };
            assert(call_ensures(X::stuff, (&x,), res) ==> res % 2 == 0 && 0 <= res <= t);
        }

        fn test2() {
            let x = X { t: 20 };
            assert(!call_ensures(X::stuff, (&x,), 10)); // FAILS
        }

        fn test3<T: Tr>(t: T, res: u8) {
            assert(call_ensures(T::stuff, (&t,), res) ==> res % 2 == 0);
        }

        fn test4<T: Tr>(t: T) {
            assert(!call_ensures(T::stuff, (&t,), 4)); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] test_ensures_extension_1 verus_code! {
        // Similar to test_ensures_extension
        // but there's less code here so tests pruning still works correctly

        trait Tr {
            fn stuff(&self) -> (res: u8)
                ensures res % 2 == 0;
        }

        struct X { t: u8 }

        impl Tr for X {
            fn stuff(&self) -> (res: u8)
                ensures 0 <= res <= self.t
            {
                0
            }
        }

        fn test3<T: Tr>(t: T, res: u8) {
            assert(call_ensures(T::stuff, (&t,), res) ==> res % 2 == 0);
        }

        fn test4<T: Tr>(t: T) {
            assert(!call_ensures(T::stuff, (&t,), 4)); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] test_ensures_extension_2 verus_code! {
        // Similar to test_ensures_extension
        // but there's less code here so tests pruning still works correctly

        trait Tr {
            fn stuff(&self) -> (res: u8)
                ensures res % 2 == 0;
        }

        struct X { t: u8 }

        impl Tr for X {
            fn stuff(&self) -> (res: u8)
                ensures 0 <= res <= self.t
            {
                0
            }
        }

        fn test1(t: u8, res: u8) {
            let x = X { t: t };
            assert(call_ensures(X::stuff, (&x,), res) ==> res % 2 == 0 && 0 <= res <= t);
        }

        fn test2() {
            let x = X { t: 20 };
            assert(!call_ensures(X::stuff, (&x,), 10)); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] test_ensures_extension_3 verus_code! {
        // Similar to test_ensures_extension
        // but without an 'ensures' on the original 'stuff'

        trait Tr {
            fn stuff(&self) -> (res: u8);
        }

        struct X { t: u8 }

        impl Tr for X {
            fn stuff(&self) -> (res: u8)
                ensures 0 <= res <= self.t
            {
                0
            }
        }

        fn test1(t: u8, res: u8) {
            let x = X { t: t };
            assert(call_ensures(X::stuff, (&x,), res) ==> 0 <= res <= t);
        }

        fn test2() {
            let x = X { t: 20 };
            assert(!call_ensures(X::stuff, (&x,), 10)); // FAILS
        }

        fn test4<T: Tr>(t: T) {
            assert(!call_ensures(T::stuff, (&t,), 4)); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] test_visibility verus_code! {
        fn stuff() { }

        pub open spec fn test() -> bool {
            call_ensures(stuff, (), ())
        }
    } => Err(err) => assert_vir_error_msg(err, "in pub open spec function, cannot refer to private function")
}

test_verify_one_file! {
    #[test] trait_method_use_emits_req_ens_axioms_for_impls verus_code! {
        trait VPartialEq {
            fn eq(&self, other: &Self) -> bool;
            fn ne(&self, other: &Self) -> bool;
        }

        trait VEq : VPartialEq {
            spec fn rel(&self, other: &Self) -> bool;

            proof fn reflexive(a: &Self)
                ensures a.rel(a);

            proof fn symmetric(a: &Self, b: &Self)
                ensures a.rel(b) ==> b.rel(a);

            proof fn transitive(a: &Self, b: &Self, c: &Self)
                requires a.rel(b), b.rel(c)
                ensures a.rel(c);

            proof fn fns_correct(a: &Self, b: &Self)
                ensures
                    // call_ensures is a verus verus_builtin that means
                    // "this is a valid input-output pair for the function Self::eq"
                    call_ensures(Self::eq, (a, b), true) ==> a.rel(b),
                    call_ensures(Self::eq, (a, b), false) ==> !a.rel(b),

                    call_ensures(Self::ne, (a, b), true) ==> !a.rel(b),
                    call_ensures(Self::ne, (a, b), false) ==> a.rel(b);
        }

        // Example usage

        struct Mod2 { u: u64 }

        impl Mod2 {
            spec fn view(&self) -> int {
                (self.u % 2) as int
            }
        }

        impl VPartialEq for Mod2 {
            fn eq(&self, other: &Self) -> (b: bool)
                ensures b == (self@ == other@),
            {
                self.u % 2 == other.u % 2
            }

            fn ne(&self, other: &Self) -> (b: bool)
                ensures b == (self@ != other@),
            {
                self.u % 2 != other.u % 2
            }
        }

        impl VEq for Mod2 {
            spec fn rel(&self, other: &Self) -> bool {
                self@ == other@
            }

            // Proof that rel is an equivalence relation

            proof fn reflexive(a: &Self)
            { }

            proof fn symmetric(a: &Self, b: &Self)
            { }

            proof fn transitive(a: &Self, b: &Self, c: &Self)
            { }

            // Proof that `eq` and `ne` return the value of `rel`:

            proof fn fns_correct(a: &Self, b: &Self)
            {
                // Note that this requires the axioms for req and ens
                // for the Mod2::eq and Mod2::ne method impls.
                // However, we never directly reference call_ensures(Mod2::eq, ...)
                // anywhere. Instead, we only have the more general
                // call_ensures invocations from the ensures clause of fns_correct
                // in the trait declaration.
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] trait_method_use_emits_req_ens_axioms_for_impls_fail verus_code! {
        trait VPartialEq {
            fn eq(&self, other: &Self) -> bool;
            fn ne(&self, other: &Self) -> bool;
        }

        trait VEq : VPartialEq {
            spec fn rel(&self, other: &Self) -> bool;

            proof fn reflexive(a: &Self)
                ensures a.rel(a);

            proof fn symmetric(a: &Self, b: &Self)
                ensures a.rel(b) ==> b.rel(a);

            proof fn transitive(a: &Self, b: &Self, c: &Self)
                requires a.rel(b), b.rel(c)
                ensures a.rel(c);

            proof fn fns_correct(a: &Self, b: &Self)
                ensures
                    call_ensures(Self::ne, (a, b), true) ==> !a.rel(b); // FAILS
        }

        // Example usage

        struct Mod2 { u: u64 }

        impl Mod2 {
            spec fn view(&self) -> int {
                (self.u % 2) as int
            }
        }

        impl VPartialEq for Mod2 {
            fn eq(&self, other: &Self) -> (b: bool)
                ensures b == (self@ == other@),
            {
                self.u % 2 == other.u % 2
            }

            fn ne(&self, other: &Self) -> (b: bool)
                ensures b == (self@ == other@),
            {
                self.u % 2 == other.u % 2
            }
        }

        impl VEq for Mod2 {
            spec fn rel(&self, other: &Self) -> bool {
                self@ == other@
            }

            // Proof that rel is an equivalence relation

            proof fn reflexive(a: &Self)
            { }

            proof fn symmetric(a: &Self, b: &Self)
            { }

            proof fn transitive(a: &Self, b: &Self, c: &Self)
            { }

            // Proof that `eq` and `ne` return the value of `rel`:

            proof fn fns_correct(a: &Self, b: &Self)
            {
                // Note that this requires the axioms for req and ens
                // for the Mod2::eq and Mod2::ne method impls.
                // However, we never directly reference call_ensures(Mod2::eq, ...)
                // anywhere. Instead, we only have the more general
                // call_ensures invocations from the ensures clause of fns_correct
                // in the trait declaration.
            }
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] trait_default_method_call_ensures verus_code! {
        trait Tr {
            fn hello(i: u64, j: u64)
                ensures i == j,
            {
                assume(false);
            }
        }

        struct X<A> { a: A }

        impl<A> Tr for X<A> {
        }

        struct Y<A> { a: A }

        impl<A> Tr for Y<A> {
            fn hello(i: u64, j: u64)
                ensures i >= 5,
            {
                assume(false);
            }
        }

        fn test<T: Tr>(i: u64, j: u64) {
            assert(call_ensures(T::hello, (i, j), ()) ==> i == j);
        }

        fn test2(i: u64, j: u64) {
            assert(call_ensures(X::<bool>::hello, (i, j), ()) ==> i == j);
        }

        fn test3(i: u64, j: u64) {
            assert(call_ensures(Y::<bool>::hello, (i, j), ()) ==> i == j && i >= 5);
        }

        fn test4<T: Tr>(i: u64, j: u64) {
            assert(call_ensures(T::hello, (i, j), ()) ==> i == j);
            assert(call_ensures(X::<bool>::hello, (i, j), ()) ==> i == j);
            assert(call_ensures(Y::<bool>::hello, (i, j), ()) ==> i == j && i >= 5);
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] trait_default_method_call_ensures_with_default_spec_fn verus_code! {
        trait Tr {
            spec fn stuff(i: u64, j: u64) -> bool { i == j }

            fn hello(i: u64, j: u64)
                ensures Self::stuff(i, j)
            {
                assume(false);
            }
        }

        struct X<A> { a: A }
        impl<A> Tr for X<A> {
        }

        struct Y<A> { a: A }
        impl<A> Tr for Y<A> {
            fn hello(i: u64, j: u64)
                ensures i >= 5, // and implied stuff()
            {
                assume(false);
            }
        }

        struct Z<A> { a: A }
        impl<A> Tr for Z<A> {
            spec fn stuff(i: u64, j: u64) -> bool { i == j + 1 }
        }

        struct W<A> { a: A }
        impl<A> Tr for W<A> {
            spec fn stuff(i: u64, j: u64) -> bool { i == j + 1 }

            fn hello(i: u64, j: u64)
                ensures i >= 5, // and implied stuff()
            {
                assume(false);
            }
        }

        struct U<A> { a: A }
        trait FromInt : Sized {
            spec fn from_int(i: u64) -> Self;
        }
        impl FromInt for bool {
            spec fn from_int(i: u64) -> Self { i == 4 }
        }
        impl<A: FromInt> Tr for U<A> {
            spec fn stuff(i: u64, j: u64) -> bool { A::from_int(i) == A::from_int(j) }
        }



        fn test<T: Tr>(i: u64, j: u64) {
            assert(call_ensures(T::hello, (i, j), ()) ==> T::stuff(i, j));
        }

        fn test_fail<T: Tr>(i: u64, j: u64) {
            assert(call_ensures(T::hello, (i, j), ()) ==> i == j); // FAILS
        }

        fn test2(i: u64, j: u64) {
            assert(call_ensures(X::<bool>::hello, (i, j), ()) ==> i == j);
        }

        fn test3(i: u64, j: u64) {
            assert(call_ensures(Y::<bool>::hello, (i, j), ()) ==> i == j && i >= 5);
        }

        fn test4(i: u64, j: u64) {
            assert(call_ensures(Z::<bool>::hello, (i, j), ()) ==> i == j + 1);
        }

        fn test4_fail(i: u64, j: u64) {
            assert(call_ensures(Z::<bool>::hello, (i, j), ()) ==> i == j); // FAILS
        }

        fn test5(i: u64, j: u64) {
            assert(call_ensures(W::<bool>::hello, (i, j), ()) ==> i == j + 1 && i >= 5);
        }

        fn test5_fail(i: u64, j: u64) {
            assert(call_ensures(W::<bool>::hello, (i, j), ()) ==> i == j); // FAILS
        }

        fn test6(i: u64, j: u64) {
            assert(call_ensures(U::<bool>::hello, (i, j), ()) ==> (i == 4) == (j == 4));
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] trait_default_method_call_requires_with_default_spec_fn verus_code! {
        trait Tr {
            spec fn stuff(i: u64, j: u64) -> bool { i == j }

            fn hello(i: u64, j: u64)
                requires Self::stuff(i, j)
            {
                assume(false);
            }
        }

        struct X<A> { a: A }
        impl<A> Tr for X<A> {
        }

        struct Y<A> { a: A }
        impl<A> Tr for Y<A> {
            fn hello(i: u64, j: u64)
            {
                assume(false);
            }
        }

        struct Z<A> { a: A }
        impl<A> Tr for Z<A> {
            spec fn stuff(i: u64, j: u64) -> bool { i == j + 1 }
        }

        struct W<A> { a: A }
        impl<A> Tr for W<A> {
            spec fn stuff(i: u64, j: u64) -> bool { i == j + 1 }

            fn hello(i: u64, j: u64)
            {
                assume(false);
            }
        }

        struct U<A> { a: A }
        trait FromInt : Sized {
            spec fn from_int(i: u64) -> Self;
        }
        impl FromInt for bool {
            spec fn from_int(i: u64) -> Self { i == 4 }
        }
        impl<A: FromInt> Tr for U<A> {
            spec fn stuff(i: u64, j: u64) -> bool { A::from_int(i) == A::from_int(j) }
        }



        fn test<T: Tr>(i: u64, j: u64) {
            assert(call_requires(T::hello, (i, j)) <== T::stuff(i, j));
        }

        fn test_fail<T: Tr>(i: u64, j: u64) {
            assert(call_requires(T::hello, (i, j)) <== i == j); // FAILS
        }

        fn test2(i: u64, j: u64) {
            assert(call_requires(X::<bool>::hello, (i, j)) <== i == j);
        }

        fn test3(i: u64, j: u64) {
            assert(call_requires(Y::<bool>::hello, (i, j)) <== i == j);
        }

        fn test4(i: u64, j: u64) {
            assert(call_requires(Z::<bool>::hello, (i, j)) <== i == j + 1);
        }

        fn test4_fail(i: u64, j: u64) {
            assert(call_requires(Z::<bool>::hello, (i, j)) <== i == j); // FAILS
        }

        fn test5(i: u64, j: u64) {
            assert(call_requires(W::<bool>::hello, (i, j)) <== i == j + 1);
        }

        fn test5_fail(i: u64, j: u64) {
            assert(call_requires(W::<bool>::hello, (i, j)) <== i == j); // FAILS
        }

        fn test6(i: u64, j: u64) {
            assert(call_requires(U::<bool>::hello, (i, j)) <== (i == 4) == (j == 4));
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] bound_vars_issue1005 verus_code! {
        use vstd::prelude::*;

        fn vec_map<T, U>(v: &Vec<T>, f: impl Fn(&T) -> U) -> (result: Vec<U>)
            requires
                forall |i| 0 <= i < v.len() ==> call_requires(f, (&v[i],)),
            ensures
                result.len() == v.len(),
                forall |i| 0 <= i < v.len() ==> call_ensures(f, (&v[i],), #[trigger] result[i])
        {
            assume(false);
            Vec::new()
        }

        fn double(x: &u8) -> (res: u8)
            requires 0 <= *x < 128,
            ensures res == 2 * (*x),
        {
            2 * (*x)
        }

        fn test_vec_map() {
            let mut v = Vec::new();
            v.push(0);
            v.push(10);
            v.push(20);

            let w = vec_map(&v, double);
            assert(w[2] == 40);
        }

        // Similar test, but with closures:

        struct X { }

        fn constrain<T>(t: T) -> T
            where T: for<'a> Fn(&'a X) -> &'a X
        {
            t
        }

        fn test() {
            let f = constrain(|x: &X| -> &X {
                &x
            });

            let x = X { };
            let t: &X = f(&x); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] unit_struct_as_fn_not_supported verus_code! {
        struct A();

        fn test()
        {
            let a = A;
        }
    } => Err(err) => assert_vir_error_msg(err, "using a datatype constructor as a function value")
}

test_verify_one_file! {
    #[test] unit_struct_as_fn_not_supported_self_ctor verus_code! {
        struct A();

        impl A {
            fn test()
            {
                let a = Self;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "using a datatype constructor as a function value")
}

test_verify_one_file_with_options! {
    #[test] test_returns_clause ["vstd", "exec_allows_no_decreases_clause"] => verus_code! {
        fn llama(x: u8) -> bool
            requires x == 4 || x == 7,
            returns (x == 4)
        {
            x == 4
        }

        fn test() {
            let t = llama;

            let b = t(4);
            assert(b);

            let b = t(7);
            assert(!b);

            assert(forall |x| (x == 4 || x == 7) ==> call_requires(llama, (x,)));
            assert(forall |x, y| call_ensures(llama, (x,), y) ==> x == 4 ==> y);
            assert(forall |x, y| call_ensures(llama, (x,), y) ==> x == 7 ==> !y);
        }

        fn test2() {
            let t = llama;

            let b = t(4);
            assert(!b);     // FAILS
        }

        fn test3() {
            let t = llama;

            t(12); // FAILS
        }

        fn test4() {
            assert(forall |x| (x == 5) ==> call_requires(llama, (x,))); // FAILS
        }

        fn test5() {
            assert(forall |x, y| call_ensures(llama, (x,), y) ==> x == 4 ==> !y); // FAILS
        }
    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file_with_options! {
    #[test] test_returns_clause2 ["vstd", "exec_allows_no_decreases_clause"] => verus_code! {
        fn llama(x: u8) -> (b: bool)
            requires x == 4 || x == 7 || x == 9,
            ensures x == 4 || x == 7
            returns (x == 4)
        {
            if x == 9 {
                loop { }
            }
            x == 4
        }

        fn test() {
            let t = llama;

            let b = t(4);
            assert(b);

            let b = t(7);
            assert(!b);

            assert(forall |x| (x == 4 || x == 7) ==> call_requires(llama, (x,)));
            assert(forall |x, y| call_ensures(llama, (x,), y) ==>
                (x == 4 || x == 7) && (y == (x == 4)));
        }

        fn test2() {
            let t = llama;

            let b = t(4);
            assert(!b);     // FAILS
        }

        fn test3() {
            let t = llama;

            t(12); // FAILS
        }

        fn test4() {
            assert(forall |x| (x == 5) ==> call_requires(llama, (x,))); // FAILS
        }

        fn test5() {
            let t = llama;

            let b = t(9);
            assert(false);
        }

        fn test6() {
            let t = llama;

            let b = t(7);
            assert(b); // FAILS
        }

        fn test7() {
            let t = llama;

            let b = t(7);
            assert(!b);
        }
    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file_with_options! {
    #[test] call_ensures_return_clause_on_trait_method_decl ["vstd", "exec_allows_no_decreases_clause"] => verus_code! {
        trait Tr : Sized {
            spec fn ens(&self, i: u8, s: &Self) -> bool;
            spec fn ret(&self, i: u8) -> Self;

            fn test(&self, i: u8) -> (s: Self)
                ensures self.ens(i, &s),
                returns self.ret(i);
        }

        // ok

        struct X { j: u8 }

        impl Tr for X {
            spec fn ens(&self, i: u8, s: &Self) -> bool { self.j + i < 250 }
            spec fn ret(&self, i: u8) -> Self {
                X {
                    j: (self.j + i) as u8
                }
            }

            fn test(&self, i: u8) -> (s: Self)
                ensures !(20 <= i < 30),
            {
                if self.j as u64 + i as u64 >= 250 || (20 <= i && i < 30) {
                    loop { }
                }
                X { j: self.j + i }
            }
        }

        // generic

        fn test1<T: Tr>(t: T, i: u8, r: T) {
            assert(call_ensures(T::test, (&t, i), r) ==>
                t.ens(i, &r) && r == t.ret(i));
        }

        fn test1_fail<T: Tr>(t: T, i: u8, r: T) {
            assert(t.ens(i, &r) && r == t.ret(i) ==>
                call_ensures(T::test, (&t, i), r)); // FAILS
        }

        // specific

        fn test2(x: X, i: u8, r: X) {
            assert(call_ensures(X::test, (&x, i), r) ==>
                x.j + i < 250 && r == (X { j: (x.j + i) as u8 }) && !(20 <= i < 30));
        }

        fn test2_fail(x: X, i: u8, r: X) {
            assert(x.j + i < 250 && r == (X { j: (x.j + i) as u8 }) && !(20 <= i < 30)
                ==> call_ensures(X::test, (&x, i), r)); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] call_ensures_return_clause_on_trait_method_impl ["vstd", "exec_allows_no_decreases_clause"] => verus_code! {
        trait Tr : Sized {
            spec fn ens(&self, i: u8, s: &Self) -> bool;

            fn test(&self, i: u8) -> (s: Self)
                ensures self.ens(i, &s);
        }

        // ok

        struct X { j: u8 }

        impl Tr for X {
            spec fn ens(&self, i: u8, s: &Self) -> bool { self.j + i < 250 }

            fn test(&self, i: u8) -> (s: Self)
                ensures !(20 <= i < 30),
                returns (X { j: (self.j + i) as u8 }),
            {
                if self.j as u64 + i as u64 >= 250 || (20 <= i && i < 30) {
                    loop { }
                }
                X { j: self.j + i }
            }
        }

        // specific

        fn test2(x: X, i: u8, r: X) {
            assert(call_ensures(X::test, (&x, i), r) ==>
                x.j + i < 250 && r == (X { j: (x.j + i) as u8 }) && !(20 <= i < 30));
        }

        fn test2_fail(x: X, i: u8, r: X) {
            assert(x.j + i < 250 && r == (X { j: (x.j + i) as u8 }) && !(20 <= i < 30)
                ==> call_ensures(X::test, (&x, i), r)); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    #[test] call_ensures_returns_on_default_method_impl ["exec_allows_no_decreases_clause"] => verus_code! {
        trait Tr : Sized {
            fn test(&self, i: u8) -> (s: &Self)
                ensures 20 <= i < 30,
                returns
                    self
            {
                if !(20 <= i && i < 30) { loop { } }
                self
            }
        }

        struct X { }
        impl Tr for X { }

        struct Y { }
        impl Tr for Y {
            fn test(&self, i: u8) -> (s: &Self)
                ensures 15 <= i < 25,
            {
                if !(20 <= i && i < 25) { loop { } }
                self
            }
        }

        // Generic

        fn test_generic<T: Tr>(t: T, i: u8, r: T) {
            assert(call_ensures(T::test, (&t, i), &r) ==> 20 <= i < 30 && r == t);
        }

        fn test_generic_fails<T: Tr>(t: T, i: u8, r: T) {
            assert(call_ensures(T::test, (&t, i), &r) <== 20 <= i < 30 && r == t); // FAILS
        }

        // Specific

        fn test_x(t: X, i: u8, r: X) {
            assert(call_ensures(X::test, (&t, i), &r) ==> 20 <= i < 30 && r == t);
        }

        fn test_x_fails(t: X, i: u8, r: X) {
            assert(call_ensures(X::test, (&t, i), &r) <== 20 <= i < 30 && r == t); // FAILS
        }

        fn test_y(t: Y, i: u8, r: Y) {
            assert(call_ensures(Y::test, (&t, i), &r) ==> 20 <= i < 35 && r == t);
        }

        fn test_y_fails(t: Y, i: u8, r: Y) {
            assert(call_ensures(Y::test, (&t, i), &r) <== 20 <= i < 35 && r == t); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] unrecognized_trait_impl_issue1332 verus_code! {
        use vstd::prelude::*;

        pub struct Foo {
            val: u64,
        }

        #[verifier::external]
        impl Clone for Foo {
            fn clone(&self) -> Foo {
                Foo { val: self.val }
            }
        }

        impl Foo {
            proof fn lemma_clone()
                ensures
                    forall |a: Self, b: Self| call_ensures(Clone::clone, (&a,), b) ==> a == b,
            { assume(false); }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use function `test_crate::Foo::clone` which is ignored")
}

test_verify_one_file! {
    #[test] clone_assign_type_param_trait_function_to_variable verus_code! {
        use vstd::*;

        pub struct X<T> {
            pub t: T,
        }

        impl<T: Clone> Clone for X<T> {
            fn clone(&self) -> (s: Self)
                ensures
                    call_ensures(T::clone, (&self.t,), s.t)
            {
                let t_clone = T::clone;
                let new_t = t_clone(&self.t);
                X { t: new_t }
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] generic_conditions_for_normal_call verus_code! {
        spec fn foo_req(x: u64) -> bool;
        spec fn foo_ens(x: u64, a: u64) -> bool;

        fn foo(x: u64) -> (a: u64)
            requires foo_req(x),
            ensures foo_ens(x, a),
        {
            assume(false);
            20
        }

        fn test(x: u64) {
            assume(call_requires(foo, (x,)));
            let r = foo(x);
            assert(call_ensures(foo, (x,), r));
        }

        fn test_fails(x: u64) {
            assume(call_requires(foo, (x,)));
            let r = foo(x);
            assert(call_ensures(foo, (x,), r));
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] generic_conditions_for_normal_call_returns_unit verus_code! {
        spec fn foo_req(x: u64) -> bool;
        spec fn foo_ens(x: u64, a: u64) -> bool;

        fn foo(x: u64)
            requires foo_req(x),
            ensures foo_ens(x, 0),
        {
            assume(false);
        }

        fn test(x: u64) {
            assume(call_requires(foo, (x,)));
            foo(x);
            assert(call_ensures(foo, (x,), ()));
        }

        fn test_fails(x: u64) {
            assume(call_requires(foo, (x,)));
            foo(x);
            assert(call_ensures(foo, (x,), ()));
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] generic_conditions_for_normal_call_no_spec verus_code! {
        fn foo(x: u64) -> (a: u64) {
            assume(false);
            20
        }

        fn test(x: u64) {
            assume(call_requires(foo, (x,)));
            let r = foo(x);
            assert(call_ensures(foo, (x,), r));
        }

        fn test_fails(x: u64) {
            assume(call_requires(foo, (x,)));
            let r = foo(x);
            assert(call_ensures(foo, (x,), r));
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] generic_conditions_for_normal_call_return_unit_no_spec verus_code! {
        fn foo(x: u64) {
            assume(false);
        }

        fn test(x: u64) {
            assume(call_requires(foo, (x,)));
            foo(x);
            assert(call_ensures(foo, (x,), ()));
        }

        fn test_fails(x: u64) {
            assume(call_requires(foo, (x,)));
            foo(x);
            assert(call_ensures(foo, (x,), ()));
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] generic_conditions_for_normal_call_traits verus_code! {
        trait Tr : Sized {
            spec fn foo_req(&self) -> bool;
            spec fn foo_ens(&self, a: Self) -> bool;

            fn foo(&self) -> (a: Self)
                requires self.foo_req(),
                ensures self.foo_ens(a);
        }

        struct X { u: u64 }

        struct Y { u: u64 }

        impl Tr for X {
            spec fn foo_req(&self) -> bool;
            spec fn foo_ens(&self, a: Self) -> bool;

            fn foo(&self) -> Self {
                assume(false);
                X { u: 0 }
            }
        }

        impl Tr for Y {
            spec fn foo_req(&self) -> bool;
            spec fn foo_ens(&self, a: Self) -> bool;

            fn foo(&self) -> (res: Self)
                ensures res.u == 0
            {
                assume(false);
                Y { u: 0 }
            }
        }

        fn test_generic<T: Tr>(x: &T) {
            assume(call_requires(T::foo, (x,)));
            let r = x.foo();
            assert(call_ensures(T::foo, (x,), r));
        }

        fn test_x(x: &X) {
            assume(call_requires(X::foo, (x,)));
            let r = x.foo();
            assert(call_ensures(X::foo, (x,), r));
        }

        fn test_y(y: &Y) {
            assume(call_requires(Y::foo, (y,)));
            let r = y.foo();
            assert(call_ensures(Y::foo, (y,), r));
        }

        fn test_generic_fail<T: Tr>(x: &T) {
            assume(call_requires(T::foo, (x,)));
            let r = x.foo();
            assert(call_ensures(T::foo, (x,), r));
            assert(false); // FAILS
        }

        fn test_x_fail(x: &X) {
            assume(call_requires(X::foo, (x,)));
            let r = x.foo();
            assert(call_ensures(X::foo, (x,), r));
            assert(false); // FAILS
        }

        fn test_y_fail(y: &Y) {
            assume(call_requires(Y::foo, (y,)));
            let r = y.foo();
            assert(call_ensures(Y::foo, (y,), r));
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] zero_arg_fn_issue2296 verus_code! {
        use vstd::prelude::*;

        pub fn f() -> bool {
            true
        }

        pub fn call_f() -> (ret: bool)
            ensures
                f.ensures((), ret),
        {
            f()
        }

        pub uninterp spec fn foo() -> bool;

        pub fn g() -> bool
            requires foo()
        {
            true
        }

        pub fn call_g() -> (ret: bool)
            requires
                f.requires(()),
            ensures
                f.ensures((), ret),
        {
            f()
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] fndef_output_through_assoc_type_gh_issue_2427 ["vstd"] => verus_code! {
        use vstd::prelude::*;

        pub trait HasItem { type Item; }

        pub struct Ad<F>(pub F);
        impl<F: FnOnce(u32) -> u32> HasItem for Ad<F> {
            type Item = F::Output;
        }

        pub struct W<I: HasItem> { pub i: I }

        impl<I: HasItem> W<I> {
            pub uninterp spec fn index(self) -> int;
            pub uninterp spec fn seq(self) -> Seq<I::Item>;

            fn touch(&mut self)
                ensures final(self).index() == final(self).seq().len(),
            {
                assume(false);
            }
        }

        fn foo(x: u32) -> u32 { x }

        fn use_top_level_fn() {
            let mut y = W { i: Ad(foo) };
            y.touch();
            assert(y.index() == y.seq().len());
        }

        fn use_closure() {
            let f = |x: u32| -> u32 { x };
            let mut y = W { i: Ad(f) };
            y.touch();
            assert(y.index() == y.seq().len());
        }

        fn id<T>(x: T) -> T { x }

        fn use_generic_fn() {
            let mut y = W { i: Ad(id::<u32>) };
            y.touch();
            assert(y.index() == y.seq().len());
        }


        // Module `a` defines a struct with restricted visibility and a
        // function whose signature mentions it. The function is used as an
        // FnDef value, so Verus emits an auto-generated
        // `<FnDef(takes_hidden) as FnOnce<(Hidden,)>>::Output = Hidden`
        // AssocTypeImpl referencing `Hidden`.
        mod a {
            mod inner {
                pub(super) struct Hidden { pub x: u32 }
            }

            fn takes_hidden(h: inner::Hidden) -> inner::Hidden { h }

            fn use_as_fndef() {
                let _f = takes_hidden;
            }
        }

        // Module `b` cannot see `Hidden`.
        // `b`'s code reaches the `FnOnce::Output` associated-type decl via
        // the `F::Output` projection inside the `HasItem for Ad<F>` impl.
        mod b {
            fn foo(x: u32) -> u32 { x }

            fn use_fn() {
                let _y = crate::W { i: crate::Ad(foo) };
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // Regression test for a panic due to fndef impl path collision across
    // crates.
    //
    // The test defines 12 `Clone` impls in the crate root, which are enough to
    // collide with the `Clone` impls for `Ghost` and `Tracked` in
    // `verus_builtin` at the same disambiguator (brought in by `["vstd"]`).
    #[test] fndef_impl_path_includes_crate ["vstd"] => verus_code! {
        use vstd::prelude::*;

        struct S0;  impl Clone for S0  { fn clone(&self) -> Self { S0  } }
        struct S1;  impl Clone for S1  { fn clone(&self) -> Self { S1  } }
        struct S2;  impl Clone for S2  { fn clone(&self) -> Self { S2  } }
        struct S3;  impl Clone for S3  { fn clone(&self) -> Self { S3  } }
        struct S4;  impl Clone for S4  { fn clone(&self) -> Self { S4  } }
        struct S5;  impl Clone for S5  { fn clone(&self) -> Self { S5  } }
        struct S6;  impl Clone for S6  { fn clone(&self) -> Self { S6  } }
        struct S7;  impl Clone for S7  { fn clone(&self) -> Self { S7  } }
        struct S8;  impl Clone for S8  { fn clone(&self) -> Self { S8  } }
        struct S9;  impl Clone for S9  { fn clone(&self) -> Self { S9  } }
        struct S10; impl Clone for S10 { fn clone(&self) -> Self { S10 } }
        struct S11; impl Clone for S11 { fn clone(&self) -> Self { S11 } }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_broadcast ["vstd"] => verus_code! {
        // Tests type invariant is emitted

        uninterp spec fn a<T>(x: T) -> bool;
        uninterp spec fn b<T>(x: T) -> bool;

        broadcast axiom fn test1<T>(x: T)
            requires #[trigger] a(x),
            ensures b(x);

        fn some_func() { }

        fn test() {
            broadcast use test1;
            let f = some_func;
            assume(a(f));
            assert(b(f));
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_broadcast_with_generics ["vstd"] => verus_code! {
        uninterp spec fn a<T>(x: T) -> bool;
        uninterp spec fn b<T>(x: T) -> bool;

        broadcast axiom fn test1<T>(x: T)
            requires #[trigger] a(x),
            ensures b(x);

        fn some_func<U>() { }

        fn test() {
            broadcast use test1;
            assume(a(some_func::<u64>));
            assert(b(some_func::<u64>));
        }

        fn test_fails() {
            broadcast use test1;
            assume(a(some_func::<u64>));
            assert(b(some_func::<u32>)); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] trait_method_generic_fndef verus_code! {
        trait T<A> {
            fn f<C>(c: C) -> C;
        }

        struct S<U>(U);

        impl<U> T<u8> for S<U> {
            fn f<D>(c: D) -> (r: D)
                ensures r == c,
            {
                c
            }
        }

        proof fn test<U>(r: bool)
            requires call_ensures(<S<U> as T<u8>>::f::<bool>, (true,), r),
        {
            assert(r);
            assert(!r); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] trait_method_generic_fndef_inherited verus_code! {
        trait T {
            fn f<C>(c: C) -> (r: C)
                default_ensures r == c,
            {
                c
            }
        }

        impl T for u8 {}

        proof fn test(r: bool)
            requires call_ensures(<u8 as T>::f::<bool>, (true,), r),
        {
            assert(r);
            assert(!r); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] trait_method_generic_fndef_fn_once ["vstd"] => verus_code! {
        trait T {
            fn f<C>(c: C) -> C;
        }

        impl T for u8 {
            fn f<D>(c: D) -> (r: D)
                ensures r == c,
            {
                c
            }
        }

        fn apply<F: FnOnce<(u32,)>>(f: F) -> (r: F::Output)
            requires call_requires(f, (3,)),
            ensures call_ensures(f, (3,), r),
        {
            f(3)
        }

        fn test() {
            let r = apply(<u8 as T>::f::<u32>);
            assert(r == 3);
            assert(r == 4); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] trait_method_impl_fndef_bounds verus_code! {
        trait Foo {}
        struct Yes;
        struct No;
        impl Foo for Yes {}
        struct S<A>(A);

        trait T {
            fn m() -> u8;
        }

        impl<A: Foo> T for S<A> {
            fn m() -> (r: u8)
                ensures r == 1,
            {
                1
            }
        }

        impl T for S<No> {
            fn m() -> (r: u8)
                ensures r == 2,
            {
                2
            }
        }

        proof fn test(r1: u8, r2: u8)
            requires
                call_ensures(<S<Yes> as T>::m, (), r1),
                call_ensures(<S<No> as T>::m, (), r2),
        {
            assert(r1 == 1);
            assert(r2 == 2);
            assert(r2 == 1); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] call_requires_ensures_iff verus_code! {
        uninterp spec fn r(x: u8) -> bool;
        uninterp spec fn e(x: u8, y: u8) -> bool;

        fn f(x: u8) -> (y: u8)
            requires r(x),
            ensures e(x, y),
        {
            assume(false);
            0
        }

        proof fn test_fn(x: u8, y: u8) {
            assert(call_requires(f, (x,)) <==> r(x));
            assert(call_ensures(f, (x,), y) <==> e(x, y));
        }

        fn test_closure() {
            let clos = |x: u8| -> (y: u8)
                requires r(x),
                ensures e(x, y),
            {
                assume(false);
                0
            };
            proof {
                assert(forall|x: u8| call_requires(clos, (x,)) <==> r(x));
                assert(forall|x: u8, y: u8| call_ensures(clos, (x,), y) <==> e(x, y));
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] call_ensures_trait_method_not_iff verus_code! {
        trait Tr: Sized {
            spec fn ens(&self, i: u8, s: &Self) -> bool;

            fn test(&self, i: u8) -> (s: Self)
                ensures self.ens(i, &s);
        }

        struct X { j: u8 }

        impl Tr for X {
            spec fn ens(&self, i: u8, s: &Self) -> bool { true }

            fn test(&self, i: u8) -> (s: Self)
                ensures !(20 <= i < 30),
            {
                assume(false);
                X { j: 0 }
            }
        }

        // If the trait method's call_ensures axiom were an iff,
        // this would combine with the extended ensures of X::test to prove false
        proof fn trait_iff<T: Tr>(t: T, i: u8, r: T)
            ensures t.ens(i, &r) ==> call_ensures(T::test, (&t, i), r), // FAILS
        {
        }

        proof fn contra(x: X, r: X) {
            trait_iff::<X>(x, 20, r);
            assert(call_ensures(X::test, (&x, 20u8), r));
            assert(false);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] ord_max_unsized_fndef_issue3766 verus_code! {
        use vstd::prelude::*;

        global size_of usize == 8;

        fn use_fnonce<F: FnOnce()>(f: F)
            requires
                f.requires(()),
        {
            f()
        }

        fn use_str_ord(a: &str, b: &str) -> core::cmp::Ordering {
            a.cmp(b)
        }

        fn take_f<F>(_: F) {}

        fn use_max_fndef<T: Ord>() {
            take_f(T::max);
        }

        pub proof fn unsound()
            ensures
                false, // FAILS
        {
            let _ = vstd::raw_ptr::ptr_null::<u8>();
            assert(vstd::layout::size_of::<()>() == 0);
            assert(vstd::layout::size_of::<usize>() == 8);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] unsized_trait_fndef_fnonce_bounds code! {
        use vstd::prelude::*;

        trait Foo {
            fn take_val(self) -> Self
            where
                Self: Sized,
            {
                self
            }

            fn take_ref(&self) {}
        }

        impl Foo for str {}

        verus! {
            global size_of usize == 8;

            #[verifier::external_trait_specification]
            trait ExFoo {
                type ExternalTraitSpecificationFor: Foo;

                // Intentionally omit `where Self: Sized` to test that VIR's FnDef -> FnOnce
                // synthesis independently guards on Sized parameter/return types.
                fn take_val(self) -> Self
                    ensures
                        true,
                    default_ensures
                        true,
                ;

                fn take_ref(&self);
            }

            fn use_fnonce<F: FnOnce()>(f: F)
                requires
                    f.requires(()),
            {
                f()
            }

            fn use_str_foo(a: &str) {
                a.take_ref();
            }

            fn take_f<F>(_: F) {}

            fn use_foo_fndef<T: Foo>() {
                take_f(T::take_val);
            }

            pub proof fn unsound()
                ensures
                    false, // FAILS
            {
                let _ = vstd::raw_ptr::ptr_null::<u8>();
                assert(vstd::layout::size_of::<()>() == 0);
                assert(vstd::layout::size_of::<usize>() == 8);
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] sized_fndef_fnonce_and_projection verus_code! {
        use vstd::prelude::*;

        fn call_once<A, R, F: FnOnce(A) -> R>(f: F, a: A) -> (r: R)
            requires
                f.requires((a,)),
            ensures
                f.ensures((a,), r),
        {
            f(a)
        }

        fn call_fn<A, R, F: Fn(A) -> R>(f: F, a: A) -> (r: R)
            requires
                f.requires((a,)),
            ensures
                f.ensures((a,), r),
        {
            f(a)
        }

        fn inc(x: u32) -> (r: u32)
            requires
                x < u32::MAX,
            ensures
                r == x + 1,
        {
            x + 1
        }

        fn ref_id<'a, T: ?Sized>(x: &'a T) -> (r: &'a T)
            ensures
                r == x,
        {
            x
        }

        fn test_sized_fndef(s: &str) {
            let y = call_once(inc, 41u32);
            assert(y == 42u32);

            let z = call_fn(inc, 10u32);
            assert(z == 11u32);

            let s2 = call_fn(ref_id::<str>, s);
            assert(s2 == s);

            let v = vec![1u32, 2u32];
            let mut it = v.into_iter().map(inc);
            let first = it.next();
            assert(first == Some(2u32));
        }
    } => Ok(())
}

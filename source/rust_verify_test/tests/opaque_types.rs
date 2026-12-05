#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_opaque_return_followed_by_spec_and_proof verus_code! {
        use vstd::prelude::*;

        trait Marker { }
        impl Marker for bool { }

        fn opaque_return() -> impl Marker {
            true
        }

        spec fn ordinary_spec() -> bool {
            true
        }

        proof fn ordinary_proof()
            ensures ordinary_spec(),
        {
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_return_opaque_type verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{}
        impl DummyTrait for bool{}
        fn return_opaque_variable() -> impl DummyTrait{
            true
        }
        fn test(){
            let x = return_opaque_variable();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_return_opaque_type_hides_real_type verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{}
        impl DummyTrait for bool{}
        fn return_opaque_variable() -> impl DummyTrait{
            true
        }
        fn test(){
            let x = return_opaque_variable();
            assert(x);
        }
    } => Err(err) => assert_rust_error_msg_all(err, "mismatched types")
}

test_verify_one_file! {
    #[test] test_return_opaque_type_allows_trait_functions verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;
        }
        impl DummyTrait for bool{
            fn foo(&self) -> (ret: bool)
            {
                false
            }
        }
        fn return_opaque_variable() -> impl DummyTrait{
            true
        }
        fn test(){
            let x = return_opaque_variable();
            let ret = x.foo();
            assert(ret == false);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_return_opaque_type_reveal_real_type verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            type Output;
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;
            fn get_output(&self) -> (ret : Self::Output);
        }
        impl DummyTrait for bool{
            type Output = bool;
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            fn get_output(&self) -> (ret : Self::Output){
                *self
            }
        }
        fn return_opaque_variable() -> impl DummyTrait<Output = bool>{
            true
        }
        fn test(){
            let x = return_opaque_variable();
            let output = x.get_output();
            // Here Verus should be able to infer the type of output, but assertion should fail
            assert(output);  // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] test_no_opaque_types_from_traits verus_code! {
    use vstd::prelude::*;
    trait DummyTraitA{}
    impl<T> DummyTraitA for T {}
    trait DummyTraitB {
        fn foo(&self) -> impl DummyTraitA;
    }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support `impl Trait` types in trait definitions")
}

test_verify_one_file! {
    #[test] test_opaque_function_with_ensures verus_code! {
        use vstd::prelude::*;
        trait DummyTraitA{}
        impl<T> DummyTraitA for T {}
        fn foo() -> (ret: impl DummyTraitA)
            ensures
                ret == ret
        {
            true
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_function_return_value_type verus_code! {
        use vstd::prelude::*;
        trait DummyTraitA{}
        impl<T> DummyTraitA for T {}
        fn foo() -> (ret: impl DummyTraitA)
            ensures
                ret == ret,
                ret == true,
        {
            true
        }
    } => Err(err) => assert_rust_error_msg(err, "the trait bound")
}

test_verify_one_file! {
    #[test] test_opaque_type_projection_without_annotation  verus_code! {
        use vstd::prelude::*;
        trait DummyTraitA{
            type Output;
            spec fn get_output(&self) -> Self::Output;
        }
        impl<T> DummyTraitA for T {
            type Output = T;
            uninterp spec fn get_output(&self) -> Self::Output;
        }
        fn foo() -> (ret: impl DummyTraitA)
            ensures
                ret == ret,
                ret.get_output() == true,
        {
            true
        }
    } => Err(err) => assert_rust_error_msg(err, "the trait bound")
}

test_verify_one_file! {
    #[test] test_opaque_type_projection_with_annotation verus_code! {
        use vstd::prelude::*;
        trait DummyTraitA{
            type Output;
            spec fn get_output(&self) -> Self::Output;
        }
        impl<T> DummyTraitA for T {
            type Output = T;
            uninterp spec fn get_output(&self) -> Self::Output;
        }
        fn foo() -> (ret: impl DummyTraitA)
            ensures
                ret == ret,
                ret.get_output() == true,  // FAILS
        {
            true
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] test_opaque_type_external_body_function verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;
            spec fn bar(&self) -> bool;
        }
        impl DummyTrait for bool{
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            spec fn bar(&self) -> bool {
                true
            }
        }

        #[verifier::external_body]
        fn return_opaque_variable() -> (ret: impl DummyTrait)
            ensures
                ret.bar() == false,
        {
            true
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_assume_spec_ok verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            type Output;
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;

            spec fn bar(&self) -> bool;
        }
        impl<T> DummyTrait for T{
            type Output = T;
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            spec fn bar(&self) -> bool{
                true
            }
        }
        #[verifier::external]
        fn return_opaque_variable<T>(x:T) -> impl DummyTrait<Output = T>
        {
            x
        }
        assume_specification<T> [ return_opaque_variable::<T> ](x:T) -> (ret: impl DummyTrait<Output = T>)
            ensures ret.bar();
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_tuple_opaque_type_assume_spec_ok verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            type Output;
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;

            spec fn bar(&self) -> bool;
        }
        impl<T> DummyTrait for T{
            type Output = T;
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            spec fn bar(&self) -> bool{
                true
            }
        }
        #[verifier::external]
        fn return_opaque_variable<T>(x:T, y:T) -> (impl DummyTrait<Output = T>, impl DummyTrait<Output = T>)
        {
            (x, y)
        }
        assume_specification<T> [ return_opaque_variable::<T> ](x:T, y:T) -> (ret: (impl DummyTrait<Output = T>, impl DummyTrait<Output = T>))
            ensures ret.0.bar();
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_assume_spec_fail verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            type Output;
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;

            spec fn bar(&self) -> bool;
        }
        impl<T> DummyTrait for T{
            type Output = T;
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            spec fn bar(&self) -> bool{
                true
            }
        }
        #[verifier::external]
        fn return_opaque_variable<T>(x:T) -> impl DummyTrait<Output = T>
        {
            x
        }
        assume_specification<T> [ return_opaque_variable::<T> ](x:T) -> (ret: impl DummyTrait)
            ensures ret.bar();
    }  => Err(err) => assert_vir_error_msg(err, "`assume_specification` requires function type signature to match")
}

test_verify_one_file! {
    #[test] test_nested_opaque_type_assume_spec_ok verus_code! {
        use vstd::prelude::*;
         trait DummyTrait{
            type Output;
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;

            spec fn bar(&self) -> bool;
            spec fn get_self(&self) -> Self::Output;
        }
        impl DummyTrait for bool{
            type Output = bool;
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            spec fn bar(&self) -> bool{
                true
            }

            spec fn get_self(&self) -> Self::Output{
                *self
            }
        }
        #[verifier::external]
        fn return_opaque_variable() -> impl DummyTrait<Output = impl DummyTrait>
        {
            true
        }
        assume_specification [ return_opaque_variable ]() -> (ret: impl DummyTrait<Output = impl DummyTrait>)
            ensures ret.get_self().bar()
            ;

        fn test(){
            let ret = return_opaque_variable();
            assert(ret.get_self().bar());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_nested_opaque_type_assume_spec_fail verus_code! {
        use vstd::prelude::*;
         trait DummyTrait{
            type Output;
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;

            spec fn bar(&self) -> bool;
            spec fn get_self(&self) -> Self::Output;
        }
        impl DummyTrait for bool{
            type Output = bool;
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            spec fn bar(&self) -> bool{
                true
            }

            spec fn get_self(&self) -> Self::Output{
                *self
            }
        }
        #[verifier::external]
        fn return_opaque_variable() -> impl DummyTrait<Output = impl DummyTrait<Output = bool>>
        {
            true
        }
        assume_specification [ return_opaque_variable ]() -> (ret: impl DummyTrait<Output = impl DummyTrait>)
            ensures ret.get_self().bar()
            ;
    } => Err(err) => assert_vir_error_msg(err, "`assume_specification` requires function type signature to match")
}

test_verify_one_file! {
    #[test] test_opaque_type_returns_error verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            type Output;
            fn foo(&self) -> (ret: bool)
            ensures
                ret == false;

            spec fn bar(&self) -> bool;
        }
        impl<T> DummyTrait for T{
            type Output = T;
            fn foo(&self) -> (ret: bool)
            {
                false
            }
            spec fn bar(&self) -> bool{
                true
            }
        }
        fn return_opaque_variable<T>(x:T) -> impl DummyTrait<Output = T>
            returns x
        {
            x
        }
    }  => Err(err) => assert_vir_error_msg(err, "`returns` clause is not allowed for function that returns an `impl Trait` type")
}

test_verify_one_file! {
    #[test] test_tuple_of_opaque_types_ok verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            spec fn bar(&self) -> bool;
        }
        impl DummyTrait for bool{
            spec fn bar(&self) -> bool{
                true
            }
        }
        fn foo() -> (ret:(impl DummyTrait, impl DummyTrait))
            ensures
                ret.0.bar(),
                ret.1.bar(),
        {
            (true, true)
        }
    }  => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_from_opaque_type_ok verus_code! {
        use vstd::prelude::*;
        trait DummyTrait{
            spec fn bar(&self) -> bool;
        }
        impl DummyTrait for bool{
            spec fn bar(&self) -> bool{
                true
            }
        }
        fn foo() -> (ret:(impl DummyTrait, impl DummyTrait))
            ensures
                ret.0.bar(),
                ret.1.bar(),
        {
            (true, true)
        }
        fn bar() -> (ret:(impl DummyTrait, impl DummyTrait))
            ensures
                ret.0.bar(),
                ret.1.bar(),
        {
            foo()
        }
    }  => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_projection_fail verus_code! {
        use vstd::prelude::*;
        trait Tr{
            spec fn dummy_spec(&self) -> bool;
            type T;
            type Y;
            spec fn ret_y(&self) -> Self::Y;
        }
        impl Tr for bool{
            spec fn dummy_spec(&self) -> bool{
                true
            }
            type T = bool;
            type Y = Self;
            uninterp spec fn ret_y(&self) -> Self::Y;
        }
        fn boo() -> (ret: impl Tr<T = impl Tr<T = bool>, Y = impl Tr<T = bool>>)
            ensures
                // ret.ret_y().dummy_spec(),
        {
            true
        }
        fn bar() -> (ret: impl Tr<Y = impl Tr<T = bool>, T = impl Tr<T = bool>>)
            ensures
                ret.ret_y().dummy_spec(), // FAILS
        {
            boo()
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] test_opaque_type_projection_ok verus_code! {
        use vstd::prelude::*;
        trait Tr{
            spec fn dummy_spec(&self) -> bool;
            type T;
            type Y;
            spec fn ret_y(&self) -> Self::Y;
        }
        impl Tr for bool{
            spec fn dummy_spec(&self) -> bool{
                true
            }
            type T = bool;
            type Y = Self;
            uninterp spec fn ret_y(&self) -> Self::Y;
        }

        fn boo() -> (ret: impl Tr<T = impl Tr<T = bool>, Y = impl Tr<T = bool>>)
            ensures
                ret.ret_y().dummy_spec(),
        {
            true
        }
        fn bar() -> (ret: impl Tr<Y = impl Tr<T = bool>, T = impl Tr<T = bool>>)
            ensures
                ret.ret_y().dummy_spec(),
        {
            boo()
        }
    }  => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_projection_inherent_ok verus_code! {
        use vstd::prelude::*;
        trait Tr{
            spec fn dummy_spec(&self) -> bool;
            type T;
            type Y;
            spec fn ret_y(&self) -> Self::Y;
        }
        impl Tr for bool{
            spec fn dummy_spec(&self) -> bool{
                true
            }
            type T = bool;
            type Y = Self;
            uninterp spec fn ret_y(&self) -> Self::Y;
        }

        fn boo() -> (ret: impl Tr<T = impl Tr<T = bool>, Y = bool>)
            ensures
                // ret.ret_y().dummy_spec(),
        {
            true
        }
        fn bar() -> (ret: impl Tr<Y = impl Tr<T = bool>, T = impl Tr<T = bool>>)
            ensures
                ret.ret_y().dummy_spec(),
        {
            boo()
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // Regression test for ensuring opaque type constructor context is present
    // in spinoff queries. -V spinoff-all verifies every function in its own context.
    #[test] opaque_type_in_spinoff_context ["-V spinoff-all"] => verus_code! {
        trait DummyTrait {}
        impl DummyTrait for bool {}
        fn return_opaque() -> impl DummyTrait {
            true
        }
        fn test() {
            let x = return_opaque();
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] issue2541 ["--no-lifetime"] => code! {
        use std::future::Future;
        #[allow(unused_imports)]
        use vstd::prelude::*;

        pub trait F<T> {
            fn f(x: &T) -> impl Future + Send;
        }

        struct E;
        struct S;

        #[allow(refining_impl_trait)]
        impl F<E> for S {
            async fn f(_x: &E) {}
        }

        fn main() {}
    } => Ok(())
}

test_verify_one_file! {
    #[test] opaque_type_spec_fn verus_code! {
        struct X { }
        trait Tr { }
        impl Tr for X { }

        spec fn foo() -> impl Tr {
            X{}
        }
    } => Err(err) => assert_vir_error_msg(err, "impl trait in return position is only supported for `exec` functions")
}

test_verify_one_file! {
    #[test] opaque_type_proof_fn verus_code! {
        struct X { }
        trait Tr { }
        impl Tr for X { }

        proof fn foo() -> Option<impl Tr> {
            Some(X{})
        }
    } => Err(err) => assert_vir_error_msg(err, "impl trait in return position is only supported for `exec` functions")
}

test_verify_one_file! {
    #[test] opaque_type_when_used_as_spec verus_code! {
        struct X { }
        trait Tr { }
        impl Tr for X { }

        spec fn foo2() -> X {
            X{}
        }

        #[verifier::when_used_as_spec(foo2)]
        fn foo() -> impl Tr {
            X{}
        }
    } => Err(err) => assert_vir_error_msg(err, "impl trait in return position is not supported together with `when_used_as_spec`")
}

test_verify_one_file! {
    // g's nested opaque type must be instantiated with g's type args (u8), not with f's T
    #[test] test_nested_opaque_type_args_fail verus_code! {
        use vstd::prelude::*;

        pub trait K { spec fn k() -> int; }
        impl K for u8 { open spec fn k() -> int { 0 } }
        impl K for u16 { open spec fn k() -> int { 1 } }

        pub trait Tr { type X; }
        pub trait Tr2 { type Y; }
        pub struct W<A>(pub A);
        impl<A> Tr for W<A> { type X = W<A>; }
        impl<A> Tr2 for W<A> { type Y = A; }

        fn g<T>(t: T) -> impl Tr<X = impl Tr2<Y = T>> { W(t) }

        fn f<T: K>(x: u8) -> impl Tr<X = impl Tr2<Y = u8>>
            ensures T::k() == u8::k() // FAILS
        {
            g::<u8>(x)
        }

        fn test() {
            f::<u16>(0);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_nested_opaque_type_args_renamed_fail verus_code! {
        use vstd::prelude::*;

        pub trait K { spec fn k() -> int; }
        impl K for u8 { open spec fn k() -> int { 0 } }
        impl K for u16 { open spec fn k() -> int { 1 } }

        pub trait Tr { type X; }
        pub trait Tr2 { type Y; }
        pub struct W<A>(pub A);
        impl<A> Tr for W<A> { type X = W<A>; }
        impl<A> Tr2 for W<A> { type Y = A; }

        fn g<Q>(t: Q) -> impl Tr<X = impl Tr2<Y = Q>> { W(t) }

        fn f<T: K>(x: u8) -> impl Tr<X = impl Tr2<Y = u8>>
            ensures T::k() == u8::k() // FAILS
        {
            g::<u8>(x)
        }

        fn test() {
            f::<u16>(0);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_nested_opaque_type_args_ok verus_code! {
        use vstd::prelude::*;

        pub trait Tr { type X; spec fn sx(&self) -> Self::X; }
        pub trait Tr2 { type Y; spec fn sy(&self) -> Self::Y; spec fn good(&self) -> bool; }
        pub struct W<A>(pub A);
        impl<A> Tr for W<A> { type X = W<A>; open spec fn sx(&self) -> W<A> { W(self.0) } }
        impl<A> Tr2 for W<A> {
            type Y = A;
            open spec fn sy(&self) -> A { self.0 }
            open spec fn good(&self) -> bool { true }
        }

        fn g<Q>(t: Q) -> (r: impl Tr<X = impl Tr2<Y = Q>>)
            ensures r.sx().good()
        {
            W(t)
        }

        fn f<T>(x: T) -> (r: impl Tr<X = impl Tr2<Y = T>>)
            ensures r.sx().good()
        {
            g::<T>(x)
        }

        fn h(x: u8) -> (r: impl Tr<X = impl Tr2<Y = u8>>)
            ensures r.sx().good()
        {
            g::<u8>(x)
        }

        fn test() {
            let r = h(0);
            assert(r.sx().good());
        }
    } => Ok(())
}

test_verify_one_file! {
    // the same trait appears twice with different trait args, in opposite order in f and g
    #[test] test_nested_opaque_type_trait_args_fail verus_code! {
        use vstd::prelude::*;

        pub trait K { spec fn k() -> int; }
        impl K for u8 { open spec fn k() -> int { 0 } }
        impl K for u16 { open spec fn k() -> int { 1 } }

        pub trait Tr<P> { type X; }
        pub trait Tr2 { type Y; }
        pub struct W<A>(pub A);
        pub struct V<A, B>(pub A, pub B);
        impl<A> Tr2 for W<A> { type Y = A; }
        impl<A, B> Tr<u8> for V<A, B> { type X = W<A>; }
        impl<A, B> Tr<u16> for V<A, B> { type X = W<B>; }

        fn g<T>(t: T) -> impl Tr<u8, X = impl Tr2<Y = u8>> + Tr<u16, X = impl Tr2<Y = T>> {
            V(0u8, t)
        }

        fn f<T: K>(t: T) -> impl Tr<u16, X = impl Tr2<Y = T>> + Tr<u8, X = impl Tr2<Y = u8>>
            ensures T::k() == u8::k() // FAILS
        {
            g::<T>(t)
        }

        fn test() {
            f::<u16>(0);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_nested_opaque_type_trait_args_ok verus_code! {
        use vstd::prelude::*;

        pub trait Tr<P> { type X; spec fn sx(&self) -> Self::X; }
        pub trait Tr2 { type Y; spec fn good(&self) -> bool; }
        pub struct W<A>(pub A);
        pub struct V<A, B>(pub A, pub B);
        impl<A> Tr2 for W<A> { type Y = A; open spec fn good(&self) -> bool { true } }
        impl<A, B> Tr<u8> for V<A, B> { type X = W<A>; open spec fn sx(&self) -> W<A> { W(self.0) } }
        impl<A, B> Tr<u16> for V<A, B> { type X = W<B>; open spec fn sx(&self) -> W<B> { W(self.1) } }

        fn g<T>(t: T) -> (r: impl Tr<u8, X = impl Tr2<Y = u8>> + Tr<u16, X = impl Tr2<Y = T>>)
            ensures
                <_ as Tr<u8>>::sx(&r).good(),
                <_ as Tr<u16>>::sx(&r).good(),
        {
            V(0u8, t)
        }

        fn f<T>(t: T) -> (r: impl Tr<u16, X = impl Tr2<Y = T>> + Tr<u8, X = impl Tr2<Y = u8>>)
            ensures
                <_ as Tr<u8>>::sx(&r).good(),
                <_ as Tr<u16>>::sx(&r).good(),
        {
            g::<T>(t)
        }

        fn test() {
            let r = f::<u32>(0);
            assert(<_ as Tr<u8>>::sx(&r).good());
            assert(<_ as Tr<u16>>::sx(&r).good());
        }
    } => Ok(())
}

// https://github.com/verus-lang/verus/issues/3014

test_verify_one_file! {
    #[test] test_issue3014_const_ptr_cast_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn to_const_ptr(c: *mut u64) -> (ret: impl Tr)
            ensures ret.is_mut() // FAILS
        {
            c as *const u64
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_issue3014_const_ptr_cast_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn to_const_ptr(c: *mut u64) -> (ret: impl Tr)
            ensures !ret.is_mut()
        {
            c as *const u64
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_issue3014_const_ptr_coercion_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn to_const_ptr(c: *mut u64) -> (ret: impl Tr)
            ensures ret.is_mut() // FAILS
        {
            let p: *const u64 = c;
            p
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_issue3014_const_ptr_coercion_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn to_const_ptr(c: *mut u64) -> (ret: impl Tr)
            ensures !ret.is_mut()
        {
            let p: *const u64 = c;
            p
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_issue3014_field_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_x(&self) -> bool; }
        struct X { i: i64 }
        impl Tr for X { spec fn is_x(&self) -> bool { true } }
        impl Tr for i64 { spec fn is_x(&self) -> bool { false } }

        fn to_field(x: X) -> (ret: impl Tr)
            ensures ret.is_x() // FAILS
        {
            x.i
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_issue3014_field_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_x(&self) -> bool; }
        struct X { i: i64 }
        impl Tr for X { spec fn is_x(&self) -> bool { true } }
        impl Tr for i64 { spec fn is_x(&self) -> bool { false } }

        fn to_field(x: X) -> (ret: impl Tr)
            ensures !ret.is_x()
        {
            x.i
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_issue3014_array_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn valid(&self) -> bool; }
        impl Tr for u64 { spec fn valid(&self) -> bool { true } }

        fn make() -> (ret: [impl Tr; 1])
            ensures ret[0].valid()
        {
            [0u64]
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_issue3014_array_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn valid(&self) -> bool; }
        impl Tr for u64 { spec fn valid(&self) -> bool { true } }

        fn make() -> (ret: [impl Tr; 1])
            ensures !ret[0].valid() // FAILS
        {
            [0u64]
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_opaque_type_early_return_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn good(&self) -> bool; }
        struct X { i: u64 }
        impl Tr for X { spec fn good(&self) -> bool { true } }

        fn f(b: bool, x: X, y: X) -> (r: impl Tr)
            ensures r.good()
        {
            if b {
                return x;
            }
            y
        }

        fn g(x: X) -> (r: impl Tr)
            ensures r.good()
        {
            let mut i: u64 = 0;
            while i < 10
                invariant i <= 10,
                decreases 10 - i,
            {
                if i == 5 {
                    return x;
                }
                i = i + 1;
            }
            x
        }

        fn h(x: X) -> (r: impl Tr)
            ensures r.good()
        {
            let mut i: u64 = 0;
            loop
                invariant i <= 10,
                decreases 10 - i,
            {
                if i >= 5 {
                    return x;
                }
                i = i + 1;
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    // the return inside the loop body is checked in a separate query
    #[test] test_opaque_type_early_return_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn g(c: *mut u64) -> (r: impl Tr)
            ensures r.is_mut() // FAILS
        {
            let p: *const u64 = c;
            let mut i: u64 = 0;
            while i < 10
                invariant i <= 10,
                decreases 10 - i,
            {
                if i == 5 {
                    return p; // FAILS
                }
                i = i + 1;
            }
            p
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] test_opaque_type_async_early_return_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        async fn f(b: bool, c: *mut u64) -> (ret: impl Tr)
            ensures !ret.is_mut()
        {
            if b {
                return c as *const u64;
            }
            return c as *const u64;
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_async_early_return_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        async fn f(b: bool, c: *mut u64) -> (ret: impl Tr)
            ensures ret.is_mut()
        {
            if b {
                return c as *const u64; // FAILS
            }
            return c as *const u64; // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] test_opaque_type_generic_hidden_type_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn good(&self) -> bool; }
        struct W<T>(T);
        impl<T> Tr for W<T> { spec fn good(&self) -> bool { true } }

        fn f<T>(t: T) -> (r: impl Tr)
            ensures r.good()
        {
            W(t)
        }

        fn test() {
            let r = f::<u8>(0);
            assert(r.good());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_tuple_const_ptr_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn f(c: *mut u64) -> (r: (impl Tr, u8))
            ensures !r.0.is_mut()
        {
            (c as *const u64, 0u8)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_tuple_const_ptr_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn is_mut(&self) -> bool; }
        impl Tr for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl Tr for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn f(c: *mut u64) -> (r: (impl Tr, u8))
            ensures r.0.is_mut() // FAILS
        {
            (c as *const u64, 0u8)
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_opaque_type_ref_in_tuple_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn good(&self) -> bool; }
        struct X { i: u64 }
        impl Tr for X { spec fn good(&self) -> bool { true } }

        fn f<'a>(x: &'a X) -> (r: (&'a impl Tr, u8))
            ensures r.0.good()
        {
            (x, 0u8)
        }

        trait TrP { spec fn is_mut(&self) -> bool; }
        impl TrP for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl TrP for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn g<'a>(c: &'a *mut u64) -> (r: (&'a impl TrP, u8))
            ensures r.0.is_mut()
        {
            (c, 0u8)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_ref_in_tuple_fail verus_code! {
        use vstd::prelude::*;
        trait TrP { spec fn is_mut(&self) -> bool; }
        impl TrP for *mut u64 { spec fn is_mut(&self) -> bool { true } }
        impl TrP for *const u64 { spec fn is_mut(&self) -> bool { false } }

        fn g<'a>(c: &'a *mut u64) -> (r: (&'a impl TrP, u8))
            ensures !r.0.is_mut() // FAILS
        {
            (c, 0u8)
        }
    } => Err(err) => assert_one_fails(err)
}

// A function returning `impl Trait` packs its hidden type with the impls by which the hidden type
// meets the opaque type's bounds, so the call graph has edges from the function to those impls
// (vir::recursion::expand_call_graph). Code that uses an opaque value got it from the function, by
// a call, through call_ensures/call_requires, or by naming the function as a value.

test_verify_one_file! {
    // https://github.com/verus-lang/verus/issues/3179 (shape 3): S::m calls itself through the
    // opaque value of mk; the compiled program overflows the stack
    #[test] test_opaque_type_impl_cycle_issue3179_exec_fail verus_code! {
        use vstd::prelude::*;
        trait T {
            fn m(&self) -> (r: u8)
                ensures false;
        }

        struct S;

        impl T for S {
            fn m(&self) -> (r: u8) {
                let x = mk();
                x.m()
            }
        }

        fn mk() -> impl T {
            S
        }

        fn bad() -> (r: u8)
            ensures r == 1,
        {
            let s = S;
            s.m();
            0
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_generic_trait_exec_fail verus_code! {
        use vstd::prelude::*;
        trait T<X> {
            fn m(&self, x: X) -> (r: u8)
                ensures false;
        }

        struct S;

        impl T<u8> for S {
            fn m(&self, x: u8) -> (r: u8) {
                let y = mk();
                y.m(x)
            }
        }

        fn mk() -> impl T<u8> {
            S
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_exec_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            fn f(&self) -> u8;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        // Runs forever: g calls A::f through the opaque value
        pub fn g() {
            let r = mk();
            r.f();
        }

        impl T1 for A {
            fn f(&self) -> u8 {
                g();
                0
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_exec_call_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            fn f(&self) -> u8;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        // Terminates, but mk packs A with A's T1 impl, which contains A::f: a cycle in the
        // dictionary encoding of traits, as for an associated type `type X: T1 = A` of a trait
        // impl for A that A::f uses (see recursive_types::check_traits)
        impl T1 for A {
            fn f(&self) -> u8 {
                let _r = mk();
                0
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_closure_clone_fail verus_code! {
        use vstd::prelude::*;
        pub struct U {
            pub x: u8,
        }

        pub fn mk() -> impl Fn() -> u8 + Clone {
            let u = U { x: 3 };
            move || {
                let v = &u;
                v.x
            }
        }

        // Runs forever: cloning the closure clones the U it captures
        impl Clone for U {
            fn clone(&self) -> (r: Self) {
                let c = mk();
                let _d = c.clone();
                U { x: self.x }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_exec_ok verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            spec fn v(&self) -> int;

            fn f(&self) -> (r: u8)
                ensures
                    r as int == self.v();
        }

        pub struct A;

        impl T1 for A {
            open spec fn v(&self) -> int {
                3
            }

            fn f(&self) -> (r: u8) {
                3
            }
        }

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            open spec fn v(&self) -> int {
                self.0.v()
            }

            fn f(&self) -> (r: u8) {
                self.0.f()
            }
        }

        pub fn mk() -> (r: impl T1)
            ensures
                r.v() == 3,
        {
            A
        }

        pub fn wrap<X: T1>(x: X) -> (r: impl T1)
            ensures
                r.v() == x.v(),
        {
            W(x)
        }

        #[verifier::external_body]
        pub fn mk_ext_body() -> impl T1 {
            A
        }

        pub async fn mk_async() -> impl T1 {
            A
        }

        pub struct B;

        // B's impl uses opaque values whose hidden types do not use B's impl
        impl T1 for B {
            open spec fn v(&self) -> int {
                0
            }

            fn f(&self) -> (r: u8) {
                let a = mk();
                let x = a.f();
                let w = wrap(mk());
                let y = w.f();
                let e = mk_ext_body();
                let _z = e.f();
                let _fut = mk_async();
                assert(x == 3 && y == 3);
                0
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_hidden_closure_clone_ok verus_code! {
        use vstd::prelude::*;
        pub struct U {
            pub x: u8,
        }

        impl Clone for U {
            fn clone(&self) -> (r: Self) {
                U { x: self.x }
            }
        }

        pub fn helper() -> u8 {
            3
        }

        pub fn mk_closure() -> impl Fn() -> u8 + Clone {
            || 3u8
        }

        pub fn mk_capture() -> impl Fn() -> u8 + Clone {
            let u = U { x: 3 };
            move || {
                let v = &u;
                v.x
            }
        }

        pub fn mk_fn_item() -> impl Fn() -> u8 + Clone {
            helper
        }

        pub fn mk_map(v: &Vec<u8>) -> impl Iterator<Item = u8> + Clone + '_ {
            v.iter().map(|x| *x)
        }

        pub fn caller(v: &Vec<u8>) {
            let c1 = mk_closure();
            let _d1 = c1.clone();
            let c2 = mk_capture();
            let _d2 = c2.clone();
            let c3 = mk_fn_item();
            let _d3 = c3.clone();
            let it = mk_map(v);
            let _it2 = it.clone();
        }
    } => Ok(())
}

test_verify_one_file! {
    // Naming a function item adds a call-graph edge only if the function returns an opaque type:
    // f names g but does not call it
    #[test] test_fn_item_without_opaque_type_adds_no_edge_ok verus_code! {
        use vstd::prelude::*;
        pub struct S<F> {
            pub f: F,
        }

        fn f() {
            let _s = S { f: g };
        }

        fn g() {
            f();
        }
    } => Ok(())
}

// The same cycles in proof code, which gets an opaque value from the function item (through
// call_ensures, or by passing or naming the item) and calls a trait method of it, which dispatches
// to the hidden type's impl. The cycle check rejects these before any AIR is generated.

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_call_ensures_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }

        pub proof fn bad()
            ensures false,
        {
            A.f();
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_generic_proof_fn_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        // R is mk's opaque type when F is mk's function item
        pub proof fn g<F: Fn() -> R, R: T1>(f: F)
            ensures false,
        {
            let r: R = vstd::pervasive::arbitrary();
            r.f();
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        impl T1 for A {
            proof fn f(&self) {
                g(mk);
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_hidden_closure_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        impl<F: Fn() -> u8> T1 for F {
            proof fn f(&self) {
                g();
            }
        }

        // The hidden type is a closure, which meets T1 through the blanket impl
        pub fn mk() -> impl T1 {
            || 0u8
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_blanket_impl_fail verus_code! {
        use vstd::prelude::*;
        pub trait T0 {
            proof fn f0(&self)
                ensures false;
        }

        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        // A: T1 through the blanket impl, which needs A: T0
        impl<X: T0> T1 for X {
            proof fn f(&self) {
                self.f0();
            }
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
        }

        impl T0 for A {
            proof fn f0(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_async_fail verus_code! {
        use vstd::prelude::*;
        use vstd::future::FutureSpec;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        // the future's output is an opaque type, whose hidden type is A
        pub async fn mk() -> impl T1 {
            A
        }

        pub proof fn g()
            ensures false,
        {
            let fut = choose |fut| call_ensures(mk, (), fut);
            let r = fut@;
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_spec_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            #[verifier::prophetic]
            spec fn v(&self) -> int;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::prophetic]
        pub open spec fn s() -> int {
            (choose |r| call_ensures(mk, (), r)).v() + 1
        }

        // s() == s() + 1 if this were accepted
        impl T1 for A {
            #[verifier::prophetic]
            open spec fn v(&self) -> int {
                s()
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_fn_item_constructor_fail verus_code! {
        use vstd::prelude::*;
        use core::marker::PhantomData;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::reject_recursive_types(F)]
        #[verifier::reject_recursive_types(R)]
        pub struct Wrap<F: FnOnce() -> R, R>(pub F, pub PhantomData<R>);

        pub open spec fn phantom_of<T>(t: T) -> PhantomData<T> {
            PhantomData
        }

        // g names mk only as a value in a constructor (no call and no Fn bound of a callee):
        // the type of r is inferred to be mk's opaque type
        pub proof fn g()
            ensures false,
        {
            let w = Wrap(mk, PhantomData);
            let r = choose |r| phantom_of(r) == w.1;
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_closure_body_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            fn f(&self) -> u8;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        // Runs forever: h gets the opaque value from a closure that returns it
        pub fn h() -> u8 {
            let c = || mk();
            let r = c();
            r.f()
        }

        impl T1 for A {
            fn f(&self) -> u8 {
                h()
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        #[verifier::external_body]
        pub fn mk() -> impl T1 {
            A
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_assume_specification_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        #[verifier::external]
        pub fn mk() -> impl T1 {
            A
        }

        pub assume_specification[ mk ]() -> impl T1;

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_option_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> Option<impl T1> {
            Some(A)
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            if let Some(x) = r {
                x.f();
            } else {
                let x = choose |x| r == Some(x);
                x.f();
            }
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_tuple_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> (u8, impl T1) {
            (3, A)
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.1.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_generic_impl_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            proof fn f(&self) {
                self.0.f();
            }
        }

        pub fn mk() -> impl T1 {
            W(A)
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_supertrait_fail verus_code! {
        use vstd::prelude::*;
        pub trait T0 {
            proof fn f0(&self)
                ensures false;
        }

        pub trait T1: T0 {
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (), r);
            r.f0();
        }

        impl T0 for A {
            proof fn f0(&self) {
                g();
            }
        }

        impl T1 for A {
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_chained_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        pub fn mk2() -> impl T1 {
            mk()
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_inherent_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub struct C;

        impl C {
            pub fn mk(&self) -> impl T1 {
                A
            }
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(C::mk, (&C,), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_assoc_binding_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub trait Iter1 {
            type Item;
            fn get(&self) -> Self::Item;
        }

        pub struct A;

        pub struct I1;

        impl Iter1 for I1 {
            type Item = A;
            fn get(&self) -> A {
                A
            }
        }

        pub fn mk() -> impl Iter1<Item = impl T1> {
            I1
        }

        pub proof fn g()
            ensures false,
        {
            let it = choose |it| call_ensures(mk, (), it);
            let x = choose |x| call_ensures(Iter1::get, (&it,), x);
            x.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_fn_item_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::prophetic]
        pub open spec fn some_result<F: FnOnce() -> R, R>(f: F) -> R {
            choose |r: R| call_ensures(f, (), r)
        }

        pub proof fn g()
            ensures false,
        {
            let h = mk;
            let r = some_result(h);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_lifetime_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk<'a>(x: &'a A) -> impl T1 + 'a {
            x
        }

        pub proof fn g(a: &A)
            ensures false,
        {
            let r = choose |r| call_ensures(mk, (a,), r);
            r.f();
        }

        impl<'b> T1 for &'b A {
            proof fn f(&self) {
                g(*self);
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_generic_fn_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        // The hidden type is the type parameter: the caller's impl paths contain A: T1
        pub fn mk<X: T1>(x: X) -> impl T1 {
            x
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk::<A>, (A,), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

// The hidden type of a function whose body is not in VIR may be another function's opaque type:
// its impls are that function's hidden type's, and no call in VIR leads to them

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_chain_exec_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            fn f(&self) -> u8;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            mk()
        }

        // Runs forever: A::f calls itself through mk2's opaque value, whose hidden type is mk's
        impl T1 for A {
            fn f(&self) -> u8 {
                let r = mk2();
                r.f()
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_generic_exec_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            fn f(&self) -> u8;
        }

        pub struct A;

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            fn f(&self) -> u8 {
                self.0.f()
            }
        }

        // W<X>: T1 needs X: T1, which wrap's callers supply
        pub fn wrap<X: T1>(x: X) -> impl T1 {
            W(x)
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            wrap(A)
        }

        impl T1 for A {
            fn f(&self) -> u8 {
                let r = mk2();
                r.f()
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_closure_clone_fail verus_code! {
        use vstd::prelude::*;
        pub struct U {
            pub x: u8,
        }

        pub fn mk() -> impl Clone {
            U { x: 3 }
        }

        #[verifier::external_body]
        pub fn mk2() -> impl Fn() -> u8 + Clone {
            let u = mk();
            move || {
                let _v = &u;
                3
            }
        }

        // Runs forever: cloning the closure clones the U it captures
        impl Clone for U {
            fn clone(&self) -> (r: Self) {
                let c = mk2();
                let _d = c.clone();
                U { x: self.x }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_external_body_exec_ok verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            fn f(&self) -> u8;
        }

        pub struct A;

        impl T1 for A {
            fn f(&self) -> u8 {
                3
            }
        }

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            fn f(&self) -> u8 {
                self.0.f()
            }
        }

        pub fn wrap<X: T1>(x: X) -> impl T1 {
            W(x)
        }

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            mk()
        }

        #[verifier::external_body]
        pub fn mk3() -> impl T1 {
            wrap(mk2())
        }

        #[verifier::external]
        pub fn mk4() -> impl T1 {
            wrap(mk())
        }

        pub assume_specification[ mk4 ]() -> impl T1;

        #[verifier::external_body]
        pub fn mk5() -> impl Iterator<Item = impl T1> {
            std::iter::once(mk3())
        }

        #[verifier::external_body]
        pub async fn mk6() -> impl T1 {
            mk3()
        }

        pub struct B;

        // B's impl uses mk2 .. mk6, whose hidden types do not use B's impl
        impl T1 for B {
            fn f(&self) -> u8 {
                let _a = mk2().f();
                let _b = mk3().f();
                let _c = mk4().f();
                let _i = mk5();
                let _fut = mk6();
                0
            }
        }
    } => Ok(())
}

// The same in proof code, which gets the opaque value through the function item

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_chain_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            mk()
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_assume_specification_chain_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external]
        pub fn mk2() -> impl T1 {
            mk()
        }

        pub assume_specification[ mk2 ]() -> impl T1;

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_generic_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            proof fn f(&self) {
                self.0.f();
            }
        }

        // W<X>: T1 needs X: T1, which wrap's callers supply
        pub fn wrap<X: T1>(x: X) -> impl T1 {
            W(x)
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            wrap(A)
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_external_fn_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        // not in VIR at all
        #[verifier::external]
        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            mk()
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_nested_arg_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            proof fn f(&self) {
                self.0.f();
            }
        }

        pub fn wrap<X: T1>(x: X) -> impl T1 {
            W(x)
        }

        pub fn mk() -> impl T1 {
            A
        }

        // wrap's opaque type, instantiated with mk's
        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            wrap(mk())
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_two_level_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external_body]
        pub fn mk1() -> impl T1 {
            mk()
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            mk1()
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_projection_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub struct Caller<F>(pub F);

        impl<F, R> T1 for Caller<F> where F: Fn() -> R, R: T1 {
            proof fn f(&self) {
                let r: R = vstd::pervasive::arbitrary();
                r.f();
            }
        }

        #[verifier::external]
        pub fn mk() -> impl T1 {
            A
        }

        // Caller<mk>: T1 needs R: T1 for R = <mk as FnOnce<()>>::Output, mk's opaque type
        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            Caller(mk)
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_async_fail verus_code! {
        use vstd::prelude::*;
        use vstd::future::FutureSpec;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        // the future's output is an opaque type, whose hidden type is mk's
        #[verifier::external_body]
        pub async fn mk2() -> impl T1 {
            mk()
        }

        pub proof fn g()
            ensures false,
        {
            let fut = choose |fut| call_ensures(mk2, (), fut);
            let r = fut@;
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_assoc_binding_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        // the Item opaque type's hidden type, <Once<mk's opaque type> as Iterator>::Item, is mk's
        #[verifier::external_body]
        pub fn mk2() -> impl Iterator<Item = impl T1> {
            std::iter::once(mk())
        }

        pub uninterp spec fn item_of<I: Iterator>(i: I) -> I::Item;

        pub proof fn g()
            ensures false,
        {
            let i = choose |i| call_ensures(mk2, (), i);
            let r = item_of(i);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_external_body_generic_identity_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct A;

        pub fn mk() -> impl T1 {
            A
        }

        // id's hidden type is its type parameter, instantiated with mk's opaque type
        pub fn id<X: T1>(x: X) -> impl T1 {
            x
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            id(mk())
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }

        impl T1 for A {
            proof fn f(&self) {
                g();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_cycle_self_dictionary_fail verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            proof fn f(&self)
                ensures false;
        }

        pub struct Caller<F>(pub F);

        impl<F, R> T1 for Caller<F> where F: Fn() -> R, R: T1 {
            proof fn f(&self) {
                let r: R = vstd::pervasive::arbitrary();
                r.f();
            }
        }

        // mk's T1 dictionary is Caller's impl applied to mk's T1 dictionary itself (R is mk's
        // opaque type), so Caller<mk>::f calls itself
        pub fn mk() -> impl T1 {
            Caller(mk)
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            mk()
        }

        pub proof fn g()
            ensures false,
        {
            let r = choose |r| call_ensures(mk2, (), r);
            r.f();
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic")
}

// Function items of functions returning `impl Trait`, and closures returning `impl Trait` values,
// whose `FnOnce::Output` is an opaque type (AIR used to see its uses before its declaration)

test_verify_one_file! {
    #[test] test_closure_returning_opaque_type_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn val(&self) -> u8; }
        impl Tr for u8 { spec fn val(&self) -> u8 { *self } }

        fn mk(x: u8) -> (r: impl Tr)
            ensures r.val() == x
        {
            x
        }

        fn apply<R, F: FnOnce(u8) -> R>(f: F) -> (r: R)
            requires call_requires(f, (1u8,)),
            ensures call_ensures(f, (1u8,), r),
        {
            f(1)
        }

        // A closure whose return type (its `FnOnce::Output`) is an opaque type
        fn unused_closure() {
            let _c = |x: u8| mk(x);
        }

        fn called_closure() {
            let c = |x: u8| mk(x);
            let _r = c(2);
            let _s = apply(c);
        }

        // A closure that captures a value of an opaque type and returns it
        fn capturing_closure() {
            let o = mk(3);
            let c = move || o;
            let _r = c();
        }

        // The postcondition of `mk` holds where `mk` is called
        fn direct_call() {
            let r = mk(4);
            assert(r.val() == 4);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_closure_returning_opaque_type_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn val(&self) -> u8; }
        impl Tr for u8 { spec fn val(&self) -> u8 { *self } }

        fn mk(x: u8) -> (r: impl Tr)
            ensures r.val() == x
        {
            x
        }

        fn apply<R, F: FnOnce(u8) -> R>(f: F) -> (r: R)
            requires call_requires(f, (1u8,)),
            ensures call_ensures(f, (1u8,), r),
        {
            f(1)
        }

        // The closures have no postconditions, so nothing is known about their results
        fn called_closure() {
            let c = |x: u8| mk(x);
            let r = c(2);
            assert(r.val() == 2); // FAILS
        }

        fn through_generic() {
            let r = apply(|x: u8| mk(x));
            assert(r.val() == 1); // FAILS
        }

        fn capturing_closure() {
            let o = mk(3);
            let c = move || o;
            let r = c();
            assert(r.val() == 3); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] test_fn_item_returning_opaque_type_ok verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn val(&self) -> u8; }
        impl Tr for u8 { spec fn val(&self) -> u8 { *self } }

        fn mk(x: u8) -> (r: impl Tr)
            ensures r.val() == x
        {
            x
        }

        fn apply<R, F: FnOnce(u8) -> R>(f: F) -> (r: R)
            requires call_requires(f, (1u8,)),
            ensures call_ensures(f, (1u8,), r),
        {
            f(1)
        }

        // A function item whose return type (its `FnOnce::Output`) is an opaque type
        fn unused_item() {
            let _f = mk;
        }

        fn called_item() {
            let f = mk;
            let r = f(2);
            assert(r.val() == 2);
            let s = apply(mk);
            assert(s.val() == 1);
        }

        proof fn item_ensures() {
            let r = choose |r| call_ensures(mk, (5u8,), r);
            assert(call_ensures(mk, (5u8,), r) ==> r.val() == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_fn_item_returning_opaque_type_fail verus_code! {
        use vstd::prelude::*;
        trait Tr { spec fn val(&self) -> u8; }
        impl Tr for u8 { spec fn val(&self) -> u8 { *self } }

        fn mk(x: u8) -> (r: impl Tr)
            ensures r.val() == x
        {
            x
        }

        fn called_item() {
            let f = mk;
            let r = f(2);
            assert(r.val() == 3); // FAILS
        }

        proof fn item_ensures() {
            let r = choose |r| call_ensures(mk, (5u8,), r);
            assert(r.val() == 5); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

// Non-cyclic uses of opaque values from proof, spec and exec code

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_ok verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            spec fn v(&self) -> int;

            proof fn f(&self)
                ensures
                    self.v() >= 0;
        }

        pub struct A;

        impl T1 for A {
            open spec fn v(&self) -> int {
                3
            }

            proof fn f(&self) {
            }
        }

        pub fn mk() -> (r: impl T1)
            ensures
                r.v() == 3,
        {
            A
        }

        pub proof fn g() {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
            assert(r.v() >= 0);
        }

        #[verifier::prophetic]
        pub open spec fn s() -> int {
            (choose |r| call_ensures(mk, (), r)).v()
        }

        pub fn caller() -> (x: u8)
            ensures
                x == 3,
        {
            let r = mk();
            proof {
                r.f();
                g();
            }
            assert(r.v() == 3);
            3
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_other_fn_ok verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            spec fn v(&self) -> int;

            proof fn f(&self)
                ensures
                    self.v() >= 0;
        }

        pub struct A;

        pub struct B;

        impl T1 for B {
            open spec fn v(&self) -> int {
                3
            }

            proof fn f(&self) {
            }
        }

        pub fn mk() -> (r: impl T1)
            ensures
                r.v() == 3,
        {
            B
        }

        pub proof fn lemma() {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
        }

        // A's impl uses mk, whose hidden type is B, not A
        impl T1 for A {
            open spec fn v(&self) -> int {
                0
            }

            proof fn f(&self) {
                lemma();
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_generic_ok verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            spec fn v(&self) -> int;

            proof fn f(&self)
                ensures
                    self.v() >= 0;
        }

        pub struct A;

        impl T1 for A {
            open spec fn v(&self) -> int {
                3
            }

            proof fn f(&self) {
            }
        }

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            open spec fn v(&self) -> int {
                self.0.v() + 1
            }

            proof fn f(&self) {
                self.0.f();
            }
        }

        pub fn wrap<X: T1>(x: X) -> (r: impl T1)
            ensures
                r.v() == x.v() + 1,
        {
            W(x)
        }

        pub proof fn use_bound<Y: T1>(y: Y)
            ensures
                y.v() >= 0,
        {
            y.f();
        }

        pub proof fn g() {
            let r = choose |r| call_ensures(wrap::<A>, (A,), r);
            use_bound(r);
            r.f();
        }

        pub fn caller() {
            let r = wrap(A);
            let r2 = wrap(r);
            proof {
                use_bound(r2);
            }
            assert(r2.v() == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_external_ok verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            spec fn v(&self) -> int;

            proof fn f(&self)
                ensures
                    self.v() >= 0;
        }

        pub struct A;

        impl T1 for A {
            open spec fn v(&self) -> int {
                3
            }

            proof fn f(&self) {
            }
        }

        #[verifier::external_body]
        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external]
        pub fn mk_ext() -> impl T1 {
            A
        }

        pub assume_specification[ mk_ext ]() -> impl T1;

        pub proof fn g() {
            let r = choose |r| call_ensures(mk, (), r);
            r.f();
            assert(r.v() >= 0);
            let r2 = choose |r| call_ensures(mk_ext, (), r);
            r2.f();
            assert(r2.v() >= 0);
        }

        pub fn caller() {
            let r = mk();
            let r2 = mk_ext();
            proof {
                r.f();
                r2.f();
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_lifetime_ok verus_code! {
        use vstd::prelude::*;
        pub trait T1 {
            spec fn v(&self) -> int;

            proof fn f(&self)
                ensures
                    self.v() >= 0;
        }

        pub struct A;

        impl<'b> T1 for &'b A {
            open spec fn v(&self) -> int {
                3
            }

            proof fn f(&self) {
            }
        }

        pub fn mk<'a>(x: &'a A) -> impl T1 + 'a {
            x
        }

        pub proof fn g(a: &A) {
            let r = choose |r| call_ensures(mk, (a,), r);
            r.f();
            assert(r.v() >= 0);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_opaque_type_impl_no_cycle_external_nested_ok verus_code! {
        use vstd::prelude::*;
        use vstd::future::FutureSpec;
        pub trait T1 {
            spec fn v(&self) -> int;

            proof fn f(&self)
                ensures
                    self.v() >= 0;
        }

        pub struct A;

        impl T1 for A {
            open spec fn v(&self) -> int {
                3
            }

            proof fn f(&self) {
            }
        }

        pub struct W<X>(pub X);

        impl<X: T1> T1 for W<X> {
            open spec fn v(&self) -> int {
                self.0.v()
            }

            proof fn f(&self) {
                self.0.f();
            }
        }

        pub fn wrap<X: T1>(x: X) -> impl T1 {
            W(x)
        }

        pub fn mk() -> impl T1 {
            A
        }

        #[verifier::external_body]
        pub fn mk2() -> impl T1 {
            mk()
        }

        #[verifier::external_body]
        pub fn mk3() -> impl T1 {
            wrap(A)
        }

        #[verifier::external_body]
        pub fn mk4() -> impl T1 {
            wrap(mk2())
        }

        #[verifier::external]
        pub fn mk5() -> impl T1 {
            wrap(mk())
        }

        pub assume_specification[ mk5 ]() -> impl T1;

        #[verifier::external_body]
        pub fn mk6() -> impl Iterator<Item = impl T1> {
            std::iter::once(mk3())
        }

        #[verifier::external_body]
        pub async fn mk7() -> impl T1 {
            mk4()
        }

        pub uninterp spec fn item_of<I: Iterator>(i: I) -> I::Item;

        pub proof fn g() {
            let r2 = choose |r| call_ensures(mk2, (), r);
            r2.f();
            assert(r2.v() >= 0);
            let r3 = choose |r| call_ensures(mk3, (), r);
            r3.f();
            let r4 = choose |r| call_ensures(mk4, (), r);
            r4.f();
            let r5 = choose |r| call_ensures(mk5, (), r);
            r5.f();
            assert(r5.v() >= 0);
            let i6 = choose |i| call_ensures(mk6, (), i);
            item_of(i6).f();
            let f7 = choose |f| call_ensures(mk7, (), f);
            f7@.f();
        }

        pub fn caller() {
            let r2 = mk2();
            let r3 = mk3();
            let r4 = mk4();
            let r5 = mk5();
            proof {
                r2.f();
                r3.f();
                r4.f();
                r5.f();
            }
        }

        // B's impl reaches mk2 .. mk7, whose hidden types do not use B's impl
        pub struct B;

        impl T1 for B {
            open spec fn v(&self) -> int {
                0
            }

            proof fn f(&self) {
                g();
            }
        }
    } => Ok(())
}

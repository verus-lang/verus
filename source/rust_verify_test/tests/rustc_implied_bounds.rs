#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Verus relies on rustc's lifetime check for exec code. These tests are the shapes through which
// open rustc soundness bugs (rust-lang/rust#100051, #164416, #84591) let verified code prove
// false postconditions; each is rejected, and each probe verified before the check existed.

// rust-lang/rust#100051: the impl's implied bound `'a: 'b` comes from the projection in its
// header, and is not proven by a caller, which normalizes the projection to `()`
test_verify_one_file! {
    #[test] projection_in_impl_header_100051 verus_code! {
        pub trait Trait { type Type; }
        impl<T> Trait for T { type Type = (); }
        pub trait Extend<'a, 'b> {
            fn extend(self, s: &'a u32) -> (r: &'b u32) ensures *r == *s;
        }
        impl<'a, 'b> Extend<'a, 'b> for <&'b &'a () as Trait>::Type
        where for<'what, 'ever> &'what &'ever (): Trait,
        {
            fn extend(self, s: &'a u32) -> (r: &'b u32) { s }
        }
        fn dangling() -> (r: &'static u32) ensures *r == 7 {
            let b = Box::new(7u32);
            <() as Extend<'_, '_>>::extend((), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#100051")
}

// the same bound, assumed by a function whose parameter type is such a projection
test_verify_one_file! {
    #[test] projection_in_fn_signature_100051 verus_code! {
        pub trait Trait { type Type; }
        impl<T> Trait for T { type Type = (); }
        fn extend<'a, 'b>(_x: <&'b &'a () as Trait>::Type, s: &'a u32) -> (r: &'b u32)
            ensures *r == *s
        {
            s
        }
    } => Err(err) => assert_vir_error_msg(err, "implies an outlives bound that does not follow")
}

// a bound `T: 'a` that only the projection implies
test_verify_one_file! {
    #[test] projection_type_parameter_bound verus_code! {
        pub trait Trait { type Type; }
        impl<T> Trait for T { type Type = (); }
        fn f<'a, T>(_x: <&'a T as Trait>::Type) {}
    } => Err(err) => assert_vir_error_msg(err, "`T: 'a`")
}

// rust-lang/rust#164416: a projection through a higher-ranked `dyn`
test_verify_one_file! {
    #[test] projection_through_higher_ranked_dyn_164416 verus_code! {
        pub trait Trait { type Type; }
        impl<T> Trait for T { type Type = (); }
        pub trait Id<'h> { type Out: ?Sized; }
        fn f<'a, 'b>(
            s: &'b u32,
            _: <dyn for<'h> Id<'h, Out = <&'a &'h () as Trait>::Type> as Id<'b>>::Out,
        ) -> (r: &'a u32)
            where &'a &'b (): Trait,
            ensures *r == *s
        {
            s
        }
        fn dangling() -> (r: &'static u32) ensures *r == 7 {
            let b = Box::new(7u32);
            f(&*b, ())
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#164416")
}

// rust-lang/rust#84591: the supertrait predicate that rustc elaborates from a higher-ranked
// predicate lacks the bound `'a: 'b` that the arguments of the subtrait predicate imply
test_verify_one_file! {
    #[test] higher_ranked_supertrait_loses_bound_84591 verus_code! {
        pub trait Supertrait<'a, 'b> {
            fn convert(x: &'a u32) -> (r: &'b u32) ensures *r == *x;
        }
        pub trait Subtrait<'a, 'b, R>: Supertrait<'a, 'b> {}
        fn need_super<'a_, 'b_, S>(x: &'a_ u32) -> (r: &'b_ u32)
            where S: for<'a, 'b> Supertrait<'a, 'b>,
            ensures *r == *x
        {
            S::convert(x)
        }
        fn need_sub<'a_, 'b_, S>(x: &'a_ u32) -> (r: &'b_ u32)
            where S: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()>,
            ensures *r == *x
        {
            need_super::<S>(x)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84591")
}

// the same in the where-clause of an impl and in the supertrait bound of a trait
test_verify_one_file! {
    #[test] higher_ranked_supertrait_loses_bound_in_impl_84591 verus_code! {
        pub trait Supertrait<'a, 'b> {}
        pub trait Subtrait<'a, 'b, R>: Supertrait<'a, 'b> {}
        pub struct W<S>(S);
        impl<S> W<S>
            where S: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()>,
        {
            fn id(&self) {}
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84591")
}

test_verify_one_file! {
    #[test] higher_ranked_supertrait_loses_bound_in_trait_84591 verus_code! {
        pub trait Supertrait<'a, 'b> {}
        pub trait Subtrait<'a, 'b, R>: Supertrait<'a, 'b> {}
        pub trait Tr<S> where S: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()> {
            fn id(&self);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84591")
}

test_verify_one_file! {
    #[test] higher_ranked_supertrait_loses_bound_in_supertrait_bound_84591 verus_code! {
        pub trait Supertrait<'a, 'b> {}
        pub trait Subtrait<'a, 'b, R>: Supertrait<'a, 'b> {}
        pub trait Tr: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()> {
            fn id(&self);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84591")
}

test_verify_one_file! {
    #[test] higher_ranked_supertrait_loses_bound_in_associated_type_84591 verus_code! {
        pub trait Supertrait<'a, 'b> {}
        pub trait Subtrait<'a, 'b, R>: Supertrait<'a, 'b> {}
        pub trait Tr {
            type A: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()>;
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84591")
}

test_verify_one_file! {
    #[test] higher_ranked_supertrait_loses_bound_in_impl_trait_84591 verus_code! {
        pub trait Supertrait<'a, 'b> {}
        pub trait Subtrait<'a, 'b, R>: Supertrait<'a, 'b> {}
        fn f() -> impl for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()> {
            loop {}
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84591")
}

test_verify_one_file! {
    #[test] higher_ranked_supertrait_loses_bound_in_dyn_84591 verus_code! {
        pub trait Supertrait<'a, 'b> {}
        pub trait Subtrait<'a, 'b, R>: Supertrait<'a, 'b> {}
        fn f(_x: &dyn for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()>) {}
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84591")
}

// Shapes that are accepted: nothing is lost

test_verify_one_file_with_options! {
    #[test] benign_fn_bounds ["vstd"] => verus_code! {
        fn apply<T, F: Fn(&T) -> bool>(_f: F, _x: &T) {}
        fn apply_id<T, F>(_f: F, x: &T) -> (r: &T)
            where F: for<'a> Fn(&'a T) -> &'a T,
        {
            x
        }
        fn two<T, F>(_f: F, _x: &T, _y: &T) where F: Fn(&T, &T) {}
        trait Tr<T> { fn call<F: for<'a> Fn(&'a T) -> &'a T>(&self, f: F); }
    } => Ok(())
}

test_verify_one_file! {
    #[test] benign_impl_for_reference verus_code! {
        pub trait Tr { fn get(&self) -> u8; }
        impl<'a, T: 'a> Tr for &'a T {
            fn get(&self) -> u8 { 0 }
        }
        pub trait Tr2<'a> { type Out; }
        impl<'a, T> Tr2<'a> for &'a T { type Out = &'a T; }
        fn id<'a, T>(x: <&'a T as Tr2<'a>>::Out) -> (r: &'a T) { x }
    } => Ok(())
}

test_verify_one_file! {
    #[test] benign_projection_implied_by_other_parameter verus_code! {
        pub trait Key<'a> { type Key; }
        pub struct Pair<K, V>(K, V);
        impl<'a, K, V> Key<'a> for &'a Pair<K, V> { type Key = K; }
        fn f<'a, K, V>(_m: &'a Pair<K, V>, _k: <&'a Pair<K, V> as Key<'a>>::Key) {}
        pub trait It { type Item; }
        fn g<'a, I: It>(_x: &'a I, _y: I::Item) {}
    } => Ok(())
}

// the header of the probe of #100051 with the bound stated as a where-clause of the impl
test_verify_one_file! {
    #[test] projection_in_impl_header_bound_stated verus_code! {
        pub trait Trait { type Type; }
        impl<T> Trait for T { type Type = (); }
        pub trait Extend<'a, 'b> {
            fn extend(self, s: &'a u32) -> (r: &'b u32) ensures *r == *s;
        }
        impl<'a: 'b, 'b> Extend<'a, 'b> for <&'b &'a () as Trait>::Type {
            fn extend(self, s: &'a u32) -> (r: &'b u32) { s }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] benign_projection_without_regions verus_code! {
        pub trait Trait { type Type; }
        impl<T> Trait for T { type Type = u8; }
        pub trait Tr { fn get(&self) -> u8; }
        impl Tr for <u32 as Trait>::Type {
            fn get(&self) -> u8 { *self }
        }
        fn f<T>(x: <T as Trait>::Type) -> <T as Trait>::Type { x }
    } => Ok(())
}

// Round 2. #100051 with a where-clause that mentions a type parameter: a caller discharges the
// clause `for<'x, 'y> &'x &'y T: Trait` by the blanket impl, and normalizes the projection
test_verify_one_file! {
    #[test] impl_clause_with_type_parameter_100051 verus_code! {
        pub trait Trait { type Type; }
        impl<T> Trait for T { type Type = (); }
        pub trait Extend<'a, 'b, T> {
            fn extend(self, s: &'a u32) -> (r: &'b u32) ensures *r == *s;
        }
        impl<'a, 'b, T> Extend<'a, 'b, T> for <&'b &'a T as Trait>::Type
        where for<'what, 'ever> &'what &'ever T: Trait, T: 'a,
        {
            fn extend(self, s: &'a u32) -> (r: &'b u32) { s }
        }
        fn dangling() -> (r: &'static u32) ensures *r == 7 {
            let b = Box::new(7u32);
            <() as Extend<'_, '_, ()>>::extend((), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#100051")
}

// the where-clause has a type parameter as its self type, and its argument implies `'a: 'b`;
// the caller proves the clause by the blanket impl without proving the bound
test_verify_one_file! {
    #[test] impl_clause_with_parameter_self_type_100051 verus_code! {
        pub trait Tr<X> { type Type; }
        impl<T, X> Tr<X> for T { type Type = (); }
        pub trait Extend<'a, 'b, T> {
            fn extend(self, s: &'a u32) -> (r: &'b u32) ensures *r == *s;
        }
        impl<'a, 'b, T> Extend<'a, 'b, T> for <T as Tr<&'b &'a ()>>::Type
        where T: Tr<&'b &'a ()>,
        {
            fn extend(self, s: &'a u32) -> (r: &'b u32) { s }
        }
        fn dangling() -> (r: &'static u32) ensures *r == 7 {
            let b = Box::new(7u32);
            <() as Extend<'_, '_, ()>>::extend((), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#100051")
}

// rust-lang/rust#152489 and #84591 through a closure bound: a higher-ranked clause whose
// types imply `'hr: 'a` and `'b: 'hr`, and no supertrait to lose it
test_verify_one_file! {
    #[test] closure_higher_ranked_clause_152489 verus_code! {
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> {
            fn extend(x: &'b u32) -> (r: &'a u32) ensures *r == *x;
        }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            fn extend(x: &'b u32) -> (r: &'a u32) { x }
        }
        fn extend_via<'a, 'b, F>(_f: F, x: &'b u32) -> (r: &'a u32)
        where
            F: for<'hr> Fn(&'hr ()) -> W<&'a &'hr (), &'hr &'b ()>,
            for<'hr> W<&'a &'hr (), &'hr &'b ()>: Extend<'a, 'b>,
            ensures *r == *x,
        {
            <<F as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#152489")
}

// the same with a type-outlives bound (`T: 'hr`) as the only lost bound
test_verify_one_file! {
    #[test] higher_ranked_clause_type_outlives_bound verus_code! {
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub struct Wp<'hr, T>(&'hr T);
        pub trait Ext<T> { fn ext(t: T) -> Box<dyn Show>; }
        impl<'hr, T: Show> Ext<T> for Wp<'hr, T> {
            fn ext(t: T) -> Box<dyn Show> { Box::new(t) }
        }
        fn go<T, F>(_f: F, t: T) -> Box<dyn Show>
        where
            T: Show,
            for<'hr> Wp<'hr, T>: Ext<T>,
        {
            <Wp<'static, T> as Ext<T>>::ext(t)
        }
    } => Err(err) => assert_vir_error_msg(err, "`T: 'hr`")
}

// the bounds that the input types of an `Fn`, `FnMut` or `FnOnce` bound imply are not rejected
test_verify_one_file_with_options! {
    #[test] benign_fn_family_bounds ["vstd"] => verus_code! {
        fn f1<T, F: Fn(&T)>(_f: F) {}
        fn f2<T, F: for<'a> Fn(&'a T) -> &'a T>(_f: F) {}
        fn f3<T, F: FnMut(&T, &T) -> bool>(_f: F) {}
        fn f4<T, U, F: FnOnce(&T) -> U>(_f: F) {}
        fn f5<'b, T, F: for<'a> FnOnce(&'a T, &'b T) -> &'a T>(_f: F) {}
        trait Tr { fn m<G: Fn(&Self) -> bool>(&self, _g: G); }
    } => Ok(())
}

// the output of an `Fn` bound is not exempt: `'b: 'hr` is implied by the output only
test_verify_one_file_with_options! {
    #[test] fn_output_bound_not_exempt ["vstd"] => verus_code! {
        fn f<'b, F: for<'hr> Fn(&'hr ()) -> &'hr &'b ()>(_f: F) {}
    } => Err(err) => assert_vir_error_msg(err, "'b: 'hr")
}

// an `Fn` bound whose output implies a bound with the binder's lifetime that the inputs do not
// imply is rejected; a `'static` bound, or a named lifetime in the output, fixes it
test_verify_one_file_with_options! {
    #[test] fn_output_reference_to_parameter ["vstd"] => verus_code! {
        use vstd::prelude::*;
        fn apply<A, B, F: Fn(&A) -> &B>(f: F, a: &A) -> (r: &B)
            requires f.requires((a,))
        {
            f(a)
        }
    } => Err(err) => assert_vir_error_msg(err, "`B: '")
}

test_verify_one_file_with_options! {
    #[test] fn_output_reference_fixes ["vstd"] => verus_code! {
        use vstd::prelude::*;
        fn apply_static<A, B: 'static, F: Fn(&A) -> &B>(f: F, a: &A) -> (r: &B)
            requires f.requires((a,))
        {
            f(a)
        }
        fn apply_named<'x, A, B, F: Fn(&A) -> &'x B>(f: F, a: &A) -> (r: &'x B)
            requires f.requires((a,))
        {
            f(a)
        }
        pub struct Pair<A, B>(pub A, pub B);
        fn apply_input_implies<A, B, F: Fn(&Pair<A, B>) -> &B>(f: F, a: &Pair<A, B>) -> (r: &B)
            requires f.requires((a,))
        {
            f(a)
        }
    } => Ok(())
}

// the same bound in a struct definition (every user of the type pays) and with a mutable
// reference output; the error names the elided lifetime of the bound and the fixes
test_verify_one_file_with_options! {
    #[test] fn_output_reference_in_struct_bound ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct Hold<A, B, F: Fn(&A) -> &B> { pub f: F, pub x: Option<A>, pub y: Option<B> }
    } => Err(err) => {
        assert_vir_error_msg(err.clone(), "`B: '_`");
        assert_vir_error_msg(err, "require `B: 'static`");
    }
}

test_verify_one_file_with_options! {
    #[test] fn_mut_output_in_trait_method ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Tr { fn m<A, B, F: for<'a> FnMut(&'a mut A) -> &'a mut B>(&self, f: F); }
    } => Err(err) => assert_vir_error_msg(err, "`B: 'a`")
}

test_verify_one_file_with_options! {
    #[test] fn_output_in_struct_bound_fixes ["vstd"] => verus_code! {
        use vstd::prelude::*;
        #[verifier::reject_recursive_types(B)]
        pub struct Hold<A, B: 'static, F: Fn(&A) -> &B> { pub f: F, pub x: Option<A>, pub y: Option<B> }
        pub struct Pair<A, B>(pub A, pub B);
        #[verifier::reject_recursive_types(B)]
        pub struct Hold2<A, B, F: Fn(&Pair<A, B>) -> &B> { pub f: F, pub x: Option<A>, pub y: Option<B> }
    } => Ok(())
}

// the type of an associated const, in an inherent impl and in a trait impl, has the shape of
// rust-lang/rust#100051 (#164506)
test_verify_one_file! {
    #[test] assoc_const_type_projection_164506 verus_code! {
        pub trait Id<T> { type Out; }
        impl<T, U> Id<T> for U { type Out = T; }
        pub struct S<'a, 'b>(&'a u32, &'b u32);
        impl<'a, 'b> S<'a, 'b> {
            pub const C: <&'a &'b () as Id<u32>>::Out = 5;
        }
    } => Err(err) => assert_vir_error_msg(err, "this associated const")
}

test_verify_one_file! {
    #[test] assoc_const_type_projection_in_trait_impl_164506 verus_code! {
        pub trait Id<T> { type Out; }
        impl<T, U> Id<T> for U { type Out = T; }
        pub struct S<'a, 'b>(&'a u32, &'b u32);
        pub trait HasD<'a, 'b> { const D: <&'a &'b () as Id<u32>>::Out; }
        impl<'a, 'b> HasD<'a, 'b> for S<'a, 'b> {
            const D: <&'a &'b () as Id<u32>>::Out = 5;
        }
    } => Err(err) => assert_any_vir_error_msg(err, "this associated const")
}

test_verify_one_file! {
    #[test] benign_const_types verus_code! {
        pub trait Id<T> { type Out; }
        impl<T, U> Id<T> for U { type Out = T; }
        pub struct S<'a, 'b>(&'a u32, &'b u32);
        impl<'a, 'b: 'a> S<'a, 'b> {
            pub const C: <&'a &'b () as Id<u32>>::Out = 5;
            pub const D: u32 = 6;
        }
        pub const E: <&'static &'static () as Id<u32>>::Out = 7;
        exec static X: <&'static &'static () as Id<u32>>::Out ensures true { 5 }
        pub struct W<T>(T);
        impl<T> W<T> { pub const F: usize = 3; }
    } => Ok(())
}

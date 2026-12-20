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

// Higher-ranked types and values that rustc normalizes without checking well-formedness
// (rust-lang/rust#152489). The higher-ranked type is named only inside a projection in a body,
// where rustc normalizes it away and Verus never converts it, or it is the type of a function
// used as a value.

// a higher-ranked `dyn` type with an associated type binding, named in a projection in a body
test_verify_one_file! {
    #[test] dyn_with_binding_in_body_152489 verus_code! {
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> { fn extend(x: &'b u32) -> (r: &'a u32) ensures *r == *x; }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            fn extend(x: &'b u32) -> (r: &'a u32) { x }
        }
        pub trait Trait<'hr> { type Assoc; }
        fn extend_via<'a, 'b>(x: &'b u32) -> (r: &'a u32) ensures *r == *x {
            <<dyn for<'hr> Trait<'hr, Assoc = W<&'a &'hr (), &'hr &'b ()>> as Trait<'_>>::Assoc
                as Extend<'a, 'b>>::extend(x)
        }
        fn extend<'b>(x: &'b u32) -> (r: &'static u32) ensures *r == *x { extend_via(x) }
    } => Err(err) => assert_vir_error_msg(err, "has a higher-ranked bound")
}

// the same through a `dyn Fn` type, whose output is its binding
test_verify_one_file! {
    #[test] dyn_fn_in_body_152489 verus_code! {
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> { fn extend(x: &'b u32) -> (r: &'a u32) ensures *r == *x; }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            fn extend(x: &'b u32) -> (r: &'a u32) { x }
        }
        fn extend_via<'a, 'b>(x: &'b u32) -> (r: &'a u32) ensures *r == *x {
            <<dyn for<'hr> Fn(&'hr ()) -> W<&'a &'hr (), &'hr &'b ()> as FnOnce<(&(),)>>::Output
                as Extend<'a, 'b>>::extend(x)
        }
        fn extend<'b>(x: &'b u32) -> (r: &'static u32) ensures *r == *x { extend_via(x) }
    } => Err(err) => assert_vir_error_msg(err, "has a higher-ranked bound")
}

// the same through a function pointer type in a body (Verus does not convert function pointer types here)
test_verify_one_file! {
    #[test] fn_ptr_in_body_152489 verus_code! {
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> { fn extend(x: &'b u32) -> (r: &'a u32) ensures *r == *x; }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            fn extend(x: &'b u32) -> (r: &'a u32) { x }
        }
        fn extend_via<'a, 'b>(x: &'b u32) -> (r: &'a u32) ensures *r == *x {
            <<for<'hr> fn(&'hr ()) -> W<&'a &'hr (), &'hr &'b ()> as FnOnce<(&(),)>>::Output
                as Extend<'a, 'b>>::extend(x)
        }
        fn extend<'b>(x: &'b u32) -> (r: &'static u32) ensures *r == *x { extend_via(x) }
    } => Err(err) => assert_vir_error_msg(err, "has a higher-ranked bound")
}

// the same through a type alias for the function pointer type
test_verify_one_file! {
    #[test] fn_ptr_alias_in_body_152489 verus_code! {
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> { fn extend(x: &'b u32) -> (r: &'a u32) ensures *r == *x; }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            fn extend(x: &'b u32) -> (r: &'a u32) { x }
        }
        pub type F<'a, 'b> = for<'hr> fn(&'hr ()) -> W<&'a &'hr (), &'hr &'b ()>;
        fn extend_via<'a, 'b>(x: &'b u32) -> (r: &'a u32) ensures *r == *x {
            <<F<'a, 'b> as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
        fn extend<'b>(x: &'b u32) -> (r: &'static u32) ensures *r == *x { extend_via(x) }
    } => Err(err) => assert_vir_error_msg(err, "has a higher-ranked bound")
}

// rustc records the types of a body with their free lifetimes erased; a bound that the input of the
// type implies on one lifetime must not count as proof of the output's bound on another
test_verify_one_file! {
    #[test] fn_ptr_in_body_erased_regions_152489 verus_code! {
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> { fn extend(x: &'b u32) -> (r: &'a u32) ensures *r == *x; }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            fn extend(x: &'b u32) -> (r: &'a u32) { x }
        }
        fn extend_via<'a, 'b>(x: &'b u32) -> (r: &'a u32) ensures *r == *x {
            <<for<'hr> fn(&'b &'hr (), &'hr &'b ()) -> W<&'a &'hr (), &'hr &'b ()>
                as FnOnce<(&'b &'b (), &'b &'b ())>>::Output as Extend<'a, 'b>>::extend(x)
        }
        fn extend<'b>(x: &'b u32) -> (r: &'static u32) ensures *r == *x { extend_via(x) }
    } => Err(err) => assert_vir_error_msg(err, "has a higher-ranked bound")
}

// a function item with a higher-ranked output passed as a value to a generic function whose
// where-clauses imply no bound
test_verify_one_file_with_options! {
    #[test] fn_item_value_in_exec_code_152489 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> { fn extend(x: &'b u32) -> (r: &'a u32) ensures *r == *x; }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            fn extend(x: &'b u32) -> (r: &'a u32) { x }
        }
        fn extend_via<'a, 'b, T>(_f: T, x: &'b u32) -> (r: &'a u32)
            where
                T: for<'hr> FnOnce<(&'hr (),)>,
                for<'hr> <T as FnOnce<(&'hr (),)>>::Output: Extend<'a, 'b>,
            ensures *r == *x,
        {
            <<T as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
        fn mk<'hr, 'b>(_x: &'hr ()) -> W<&'static &'hr (), &'hr &'b ()> { W(&&(), &&()) }
        fn extend<'b>(x: &'b u32) -> (r: &'static u32) ensures *r == *x { extend_via(mk::<'b>, x) }
    } => Err(err) => assert_vir_error_msg(err, "this function or closure used as a value")
}

// the same in a proof function: rustc's lifetime check covers proof code
test_verify_one_file_with_options! {
    #[test] fn_item_value_in_proof_fn_152489 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) ensures r == x;
        }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) { x }
        }
        proof fn extend_via<'a, 'b, T>(f: T, tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>)
            where
                T: for<'hr> FnOnce<(&'hr (),)>,
                for<'hr> <T as FnOnce<(&'hr (),)>>::Output: Extend<'a, 'b>,
            ensures r == x,
        {
            <<T as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
        fn mk<'hr, 'b>(_x: &'hr ()) -> W<&'static &'hr (), &'hr &'b ()> { W(&&(), &&()) }
        proof fn extend_ref<'b>(tracked x: &'b PointsTo<u32>) -> (tracked r: &'static PointsTo<u32>)
            ensures r == x
        {
            extend_via(mk, x)
        }
    } => Err(err) => assert_vir_error_msg(err, "this function or closure used as a value")
}

// the same in a proof block of an exec function
test_verify_one_file_with_options! {
    #[test] fn_item_value_in_proof_block_152489 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) ensures r == x;
        }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) { x }
        }
        proof fn extend_via<'a, 'b, T>(f: T, tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>)
            where
                T: for<'hr> FnOnce<(&'hr (),)>,
                for<'hr> <T as FnOnce<(&'hr (),)>>::Output: Extend<'a, 'b>,
            ensures r == x,
        {
            <<T as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
        fn mk<'hr, 'b>(_x: &'hr ()) -> W<&'static &'hr (), &'hr &'b ()> { W(&&(), &&()) }
        fn example() -> (v: u32) ensures v == 7 {
            let (p, Tracked(perm)) = PPtr::new(7u32);
            let tracked r;
            proof { r = extend_via(mk, &perm); }
            let _v = p.into_inner(Tracked(perm));
            p.read(Tracked(r))
        }
    } => Err(err) => assert_vir_error_msg(err, "this function or closure used as a value")
}

// the function item is the result of a `spec_fn` closure: the body of the closure is erased, but
// its type keeps the function item type
test_verify_one_file_with_options! {
    #[test] fn_item_returned_by_spec_fn_152489 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) ensures r == x;
        }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) { x }
        }
        proof fn extend_via<'a, 'b, T>(f: T, tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>)
            where
                T: for<'hr> FnOnce<(&'hr (),)>,
                for<'hr> <T as FnOnce<(&'hr (),)>>::Output: Extend<'a, 'b>,
            ensures r == x,
        {
            <<T as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
        fn mk<'hr, 'b>(_x: &'hr ()) -> W<&'static &'hr (), &'hr &'b ()> { W(&&(), &&()) }
        fn example() -> (v: u32) ensures v == 7 {
            let (p, Tracked(perm)) = PPtr::new(7u32);
            let tracked r;
            let ghost g = |i: int| mk;
            proof { r = extend_via(g(0), &perm); }
            let _v = p.into_inner(Tracked(perm));
            p.read(Tracked(r))
        }
    } => Err(err) => assert_vir_error_msg(err, "this function or closure used as a value")
}

// the function item type comes into the code only by type inference from an erased `assert`: the
// types that the borrow-checked code uses are checked, wherever they come from
test_verify_one_file_with_options! {
    #[test] fn_item_type_inferred_from_erased_assert_152489 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) ensures r == x;
        }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) { x }
        }
        proof fn extend_via<'a, 'b, T>(f: T, tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>)
            where
                T: for<'hr> FnOnce<(&'hr (),)>,
                for<'hr> <T as FnOnce<(&'hr (),)>>::Output: Extend<'a, 'b>,
            ensures r == x,
        {
            <<T as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
        pub open spec fn same<T>(a: T, b: T) -> bool { true }
        fn mk<'hr, 'b>(_x: &'hr ()) -> W<&'static &'hr (), &'hr &'b ()> { W(&&(), &&()) }
        fn example() -> (v: u32) ensures v == 7 {
            let (p, Tracked(perm)) = PPtr::new(7u32);
            let tracked r;
            let ghost t = vstd::pervasive::arbitrary();
            assert(same(t, mk));
            proof { r = extend_via(t, &perm); }
            let _v = p.into_inner(Tracked(perm));
            p.read(Tracked(r))
        }
    } => Err(err) => assert_vir_error_msg(err, "after the erasure of spec code")
}

// the function item is an argument of `call_requires` in a `ghost` let: it is not erased
test_verify_one_file_with_options! {
    #[test] fn_item_in_call_requires_in_ghost_let_152489 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        pub struct W<T, U>(T, U);
        pub trait Extend<'a, 'b> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) ensures r == x;
        }
        impl<'a, 'hr, 'b> Extend<'a, 'b> for W<&'a &'hr (), &'hr &'b ()> {
            proof fn extend(tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>) { x }
        }
        proof fn extend_via<'a, 'b, T>(f: T, tracked x: &'b PointsTo<u32>) -> (tracked r: &'a PointsTo<u32>)
            where
                T: for<'hr> FnOnce<(&'hr (),)>,
                for<'hr> <T as FnOnce<(&'hr (),)>>::Output: Extend<'a, 'b>,
            ensures r == x,
        {
            <<T as FnOnce<(&(),)>>::Output as Extend<'a, 'b>>::extend(x)
        }
        fn mk<'hr, 'b>(_x: &'hr ()) -> W<&'static &'hr (), &'hr &'b ()> { W(&&(), &&()) }
        fn example() -> (v: u32) ensures v == 7 {
            let (p, Tracked(perm)) = PPtr::new(7u32);
            let ghost b = call_requires(mk, (&(),));
            let _v = p.into_inner(Tracked(perm));
            7
        }
    } => Err(err) => assert_vir_error_msg(err, "this function or closure used as a value")
}

// a late-bound lifetime of the function in a higher-ranked `dyn` type of its signature is not an
// error; and function items and closures used as values, and spec expressions that name
// function items, are accepted
test_verify_one_file_with_options! {
    #[test] benign_higher_ranked_types_and_values ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Tr<'a, X> { fn get(&self) -> u8; }
        fn g<'x>(_x: &'x u8, _d: &dyn for<'a> Tr<'a, &'x u8>) {}
        pub fn is_zero(x: &u32) -> bool { *x == 0 }
        #[verifier::external_body]
        fn apply<F: Fn(&u32) -> bool>(f: F, x: &u32) -> bool { f(x) }
        fn h(x: &u32) -> bool {
            let a = apply(is_zero, x);
            let b = apply(|y: &u32| *y > 1, x);
            a && b
        }
        proof fn proof_with_spec_value(x: u32)
            ensures call_ensures(is_zero, (&x,), true) == call_ensures(is_zero, (&x,), true),
        {
        }
    } => Ok(())
}

// A projection `<A as Tr>::X` outlives a region when every component of its arguments does. A
// function used as a value, and a bound `F: Fn(&T) -> &T::A`, whose output is a reference to an
// associated type of a type parameter, are accepted: the input `&'a T` gives `T: 'a`
test_verify_one_file_with_options! {
    #[test] projection_outlives_by_components_fn_values ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use std::ops::Deref;
        pub trait Tr { type A; fn get(&self) -> &Self::A; }
        fn apply<F, X>(_f: F, _x: X) {}
        fn use_value<T: Tr>(t: &T) {
            apply(T::get, t);
        }
        fn map_deref<T: Deref>(o: Option<&T>) {
            let _x = o.map(T::deref);
        }
        #[verifier::external_body]
        fn apply_where<T: Tr, F>(t: &T, f: F) where F: for<'a> Fn(&'a T) -> &'a T::A {}
        #[verifier::external_body]
        fn apply_impl<T: Tr>(t: &T, f: impl for<'a> Fn(&'a T) -> &'a T::A) {}
    } => Ok(())
}

// the rule needs every component: an input that does not mention the type parameter, a second
// argument, a lifetime that the bound does not relate, and a generic associated type
test_verify_one_file! {
    #[test] projection_outlives_needs_every_component_parameter verus_code! {
        pub trait Tr { type A; }
        #[verifier::external_body]
        fn app<T: Tr, U, F>(_f: F) where F: for<'a> Fn(&'a U) -> &'a T::A {}
    } => Err(err) => assert_vir_error_msg(err, "<T as Tr>::A: 'a")
}

test_verify_one_file! {
    #[test] projection_outlives_needs_every_component_argument verus_code! {
        pub trait Tr<X> { type A; }
        #[verifier::external_body]
        fn app<T, U, F>(_f: F)
            where F: for<'a> Fn(&'a T) -> &'a <T as Tr<&'a U>>::A, T: for<'q> Tr<&'q U>
        {}
    } => Err(err) => assert_vir_error_msg(err, "implies the outlives bound")
}

test_verify_one_file! {
    #[test] projection_outlives_needs_every_component_gat verus_code! {
        pub trait Tr { type G<'x> where Self: 'x; }
        #[verifier::external_body]
        fn app<T: Tr, F>(_f: F)
            where F: for<'a, 'b> Fn(&'a T, &'b u8) -> &'b T::G<'a>
        {}
    } => Err(err) => assert_vir_error_msg(err, "implies the outlives bound")
}

// the rule is about projections only: a bound on a type parameter that no input states is still
// rejected, as is a reference to a type parameter in the arguments of a bound
test_verify_one_file! {
    #[test] projection_outlives_does_not_cover_type_parameters verus_code! {
        fn f<C>(_c: C) where for<'a> &'a C: IntoIterator {}
    } => Err(err) => assert_vir_error_msg(err, "`C: 'a`")
}

// an impl of a generic associated type with a type parameter is not supported (it was a panic)
test_verify_one_file! {
    #[test] impl_generic_assoc_type_with_type_param verus_code! {
        pub trait Has { type A<T>: Copy; }
        pub struct H;
        impl Has for H { type A<T> = u8; }
    } => Err(err) => assert_any_vir_error_msg(err, "generic associated types")
}

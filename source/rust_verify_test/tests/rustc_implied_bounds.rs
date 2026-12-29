#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Verus relies on rustc's lifetime check for exec code. These tests are the shapes through which
// open rustc soundness bugs (rust-lang/rust#100051, #164416, #84591, #84366) let verified code prove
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

// an impl of a generic associated type with a type parameter is not supported (it was a panic)
test_verify_one_file! {
    #[test] impl_generic_assoc_type_with_type_param verus_code! {
        pub trait Has { type A<T>: Copy; }
        pub struct H;
        impl Has for H { type A<T> = u8; }
    } => Err(err) => assert_any_vir_error_msg(err, "generic associated types")
}

// rust-lang/rust#84366: the outlives components of a closure type are the types of its
// captures, and those of a function item type its type and constant arguments (not its lifetime
// arguments, rust-lang/rust#70917), so `F: 'a` holds for a closure or function item whose
// signature mentions a shorter region, and rustc proves `<F as Call<X>>::Out: 'a` from it. A
// generic body that needs `<F as Call<X>>::Out: 'a` (to coerce a value of that type to a `dyn`
// type with the region `'a`, or to call an item with a bound on that type) without a where-clause
// that says so is rejected where it is checked: the callers then need no rule of their own. The
// programs verified (and the binary read freed memory) when a caller instantiated `F` with a
// closure that returns a reference to a local.

// the coercion of a projection to a `dyn` type
test_verify_one_file_with_options! {
    #[test] callee_coerces_projection_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a callee with a bound `T: 'a` on a projection
test_verify_one_file_with_options! {
    #[test] callee_with_bound_on_projection_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        #[verifier::external_body]
        fn ident<'a, T: 'a>(t: T) -> T { t }
        pub fn pass<'a, F: Call<u32> + 'a>(o: <F as Call<u32>>::Out) -> <F as Call<u32>>::Out {
            ident::<'a, _>(o)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the projection of `Self` in a provided method of a trait
test_verify_one_file_with_options! {
    #[test] provided_method_coerces_projection_of_self_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Tr {
            type Out;
            fn go<'a>(self, o: Self::Out) -> Box<dyn Show + 'a>
                where Self: Sized + 'a, Self::Out: Show
            {
                Box::new(o)
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a projection in a field of a type that the coerced value has (`Two<I>` names only `I`)
test_verify_one_file_with_options! {
    #[test] callee_coerces_struct_with_projection_field_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn boxit<'a, I: Iterator + 'a>(t: Two<I>) -> Box<dyn Show + 'a> where I::Item: Show {
            Box::new(t)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same bodies with the bound stated are accepted (the callers must prove it), and so are
// bodies that need no bound on a projection
test_verify_one_file_with_options! {
    #[test] callee_states_bound_on_projection_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32> + 'a,
                  <F as Call<&'static u32>>::Out: Show + 'a,
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn ident<'a, T: 'a>(t: T) -> T { t }
        fn pass<'a, F: Call<u32> + 'a>(o: <F as Call<u32>>::Out) -> <F as Call<u32>>::Out
            where <F as Call<u32>>::Out: 'a
        {
            ident::<'a, _>(o)
        }
        // the projection is used by value, and `Option::map` normalizes the output of a closure
        fn by_value<F: Call<u32>>(o: <F as Call<u32>>::Out) -> <F as Call<u32>>::Out { o }
        fn m(o: Option<&u32>) -> Option<&u32> { o.map(|x| x) }
    } => Ok(())
}

// A body without type parameters: `Two<Map<Iter<'static, u32>, C>>` is `'static` by the components
// of the closure `C`, which leave out the region of its signature, and the field `Option<I::Item>`
// holds a reference to a local. The coercion to `dyn Show + 'static` forgets it. (Nothing in the
// body names a projection of a parameter.)
test_verify_one_file_with_options! {
    #[test] closure_in_struct_with_projection_field_coerced_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let q = Some(E.iter().map(cl));
            let t = Two { it: q, h: Some(&*b) };
            Box::new(t)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the projection is in a field of a type that a field of the coerced type has
test_verify_one_file_with_options! {
    #[test] closure_in_nested_struct_with_projection_field_coerced_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        pub struct Peek<I: Iterator> { pub peeked: Option<Option<I::Item>> }
        pub struct Wrap<I: Iterator> { pub it: Option<I>, pub p: Peek<I> }
        impl<I: Iterator> Show for Wrap<I> {
            #[verifier::external_body]
            fn show(&self) -> u32 { 0 }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let cl = |v: &'static u32| -> &u32 { v };
            Box::new(Wrap { it: Some(E.iter().map(cl)), p: Peek { peeked: None } })
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a closure in a type without a field that has a projection, and a type with such a field that
// holds no closure, are accepted: the signature's region is not hidden from rustc's check of the
// coercion
test_verify_one_file_with_options! {
    #[test] closure_in_type_without_projection_field_coerced_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        pub struct W<F>(pub F);
        impl<F> Show for W<F> {
            #[verifier::external_body]
            fn show(&self) -> u32 { 0 }
        }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> {
            #[verifier::external_body]
            fn show(&self) -> u32 { 0 }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let v: &'static u32 = &5;
            let cl = move |_u: ()| -> &u32 { v };
            Box::new(W(cl))
        }
        fn go2() -> Box<dyn Show> {
            Box::new(Two { it: Some(E.iter()), h: None })
        }
    } => Ok(())
}

// A function item with an early-bound lifetime parameter (one that a where-clause mentions) is
// rejected as a generic argument of a callee (also inside another type): its outlives
// components leave the lifetime out, whatever a callee, a wrapper or a body without type
// parameters does with its projections.
test_verify_one_file_with_options! {
    #[test] fn_item_with_early_bound_lifetime_as_callee_argument_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        fn mk<'s>(v: &'static u32) -> &'s u32 where 's: 's { v }
        #[verifier::external_body]
        fn take<F: Fn(&'static u32) -> &'static u32>(f: F) {}
        fn go() {
            take(mk);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] fn_item_with_early_bound_lifetime_in_local_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        fn mk<'s>(v: &'static u32) -> &'s u32 where 's: 's { v }
        #[verifier::external_body]
        fn take_option<F>(f: Option<F>) {}
        fn go() {
            let f = Some(mk);
            take_option(f);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the method of an impl with a lifetime parameter, as a value
test_verify_one_file_with_options! {
    #[test] method_of_impl_with_lifetime_as_value_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct S<'a>(pub &'a u32);
        impl<'a> S<'a> {
            fn get(&self) -> &'a u32 { self.0 }
        }
        #[verifier::external_body]
        fn take<F: Fn(&S<'static>) -> &'static u32>(f: F) {}
        fn go() {
            take(S::<'static>::get);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// function items without lifetime arguments, called directly or passed as values, are accepted
test_verify_one_file_with_options! {
    #[test] fn_items_without_early_bound_lifetimes_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        fn id<'a>(x: &'a u32) -> &'a u32 { x }
        fn is_zero(x: &u32) -> bool { *x == 0 }
        pub struct S<'a>(pub &'a u32);
        impl<'a> S<'a> {
            fn get(&self) -> &'a u32 { self.0 }
        }
        #[verifier::external_body]
        fn apply<F: Fn(&u32) -> bool>(f: F, x: &u32) -> bool { f(x) }
        fn go(r: &u32) {
            let a = apply(is_zero, r);
            let b = id(r);
            let s = S(r);
            let c = s.get();
            let d = S::get(&s);
        }
    } => Ok(())
}

// a function item that only erased spec code holds, in a tuple that nothing passes on (the spec
// function of an impl with a lifetime parameter, called in a ghost argument), is accepted
test_verify_one_file_with_options! {
    #[test] fn_item_held_by_erased_code_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct It<'a, V> { r: &'a V }
        impl<'a, V> It<'a, V> {
            pub closed spec fn index(&self) -> nat { 0 }
            proof fn f(tracked m: Map<nat, V>, it: &Self)
                requires m.dom().contains(it.index()),
            {
                let tracked p = m.tracked_borrow(it.index());
            }
        }
    } => Ok(())
}

// The output of an `async fn` that mentions a type parameter or a lifetime that no argument
// mentions: the outlives components of its future are its captures, the arguments.
test_verify_one_file_with_options! {
    #[test] async_fn_output_with_type_parameter_of_no_argument_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        async fn out_only<T: Default>() -> T { T::default() }
        fn go() {
            let f = out_only::<u32>();
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] async_fn_output_with_lifetime_of_no_argument_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        async fn out_only<'a>(x: &'static u32) -> &'a u32 where 'a: 'a { x }
        fn go() {
            let f = out_only(&5);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// an `async fn` as a value
test_verify_one_file_with_options! {
    #[test] async_fn_with_hidden_output_parameter_as_value_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        async fn out_only<T: Default>() -> T { T::default() }
        #[verifier::external_body]
        fn take<F: Fn() -> G, G>(f: F) {}
        fn go() {
            take(out_only::<u32>);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// an `async fn` whose output mentions only parameters that its arguments mention is accepted
test_verify_one_file_with_options! {
    #[test] async_fn_output_parameters_in_arguments_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        async fn same<T>(x: T) -> T { x }
        async fn plain(x: &u32) -> u32 { 0 }
        async fn with_ref<'a>(x: &'a u32) -> &'a u32 { x }
        async fn in_struct<'a, T>(x: &'a Option<T>) -> &'a Option<T> { x }
        fn go(r: &u32) {
            let a = same(5u32);
            let b = plain(r);
            let c = with_ref(r);
            let o = Some(1u8);
            let d = in_struct(&o);
        }
    } => Ok(())
}

// rust-lang/rust#84366, as the caller of an item that Verus does not verify (an
// `external_body` function stands for a function of the standard library or of a crate that Verus
// does not verify, whose body rustc accepts and which derives `<F as Call<X>>::Out: 'a` from
// `F: 'a`). The outlives components of a closure type are the types of its captures, and those
// of a function item type its type and constant arguments (not its lifetime arguments,
// rust-lang/rust#70917). So `F: 'a` holds for a closure or function item whose signature
// mentions a shorter region. The callee `boxit` returns a `Box<dyn Show + 'a>` of a value of that
// type, and a caller passes a reference to a local (the programs verified, and the binary read
// freed memory, before the check). Such a closure, function item or coroutine type is rejected
// as an argument of a callee for a parameter that the callee can use through a projection, and as
// an argument of the type of a local.

// a closure whose output has a region of its own
test_verify_one_file_with_options! {
    #[test] closure_with_hidden_output_region_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            boxit::<'static, _>(cl, &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a closure that captures the reference that it returns: the regions of its signature are not those of its captures
test_verify_one_file_with_options! {
    #[test] closure_capturing_returned_reference_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let v: &'static u32 = &5;
            let cl = move |_u: &'static u32| -> &u32 { v };
            boxit::<'static, _>(cl, &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a function item with an early-bound lifetime parameter
test_verify_one_file_with_options! {
    #[test] fn_item_with_early_bound_lifetime_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        fn mk<'s>(v: &'static u32) -> &'s u32 where 's: 's { v }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            boxit::<'static, _>(mk, &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the function item as a value in a local, and in the type of a local
test_verify_one_file_with_options! {
    #[test] fn_item_value_in_local_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        fn mk<'s>(v: &'static u32) -> &'s u32 where 's: 's { v }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let f = mk;
            boxit::<'static, _>(f, &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] fn_item_in_struct_local_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        pub struct Holder<F>(Option<F>);
        impl<F> Holder<F> {
            #[verifier::external_body]
            fn boxit2<'a>(self, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
                where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
            {
                Box::new(o)
            }
        }
        fn mk<'s>(v: &'static u32) -> &'s u32 where 's: 's { v }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let h = Holder(Some(mk));
            h.boxit2::<'static>(&*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the future of an async block has the same components (its result type is not among them); Verus
// does not support coroutine types, so the shape is rejected for that reason
test_verify_one_file_with_options! {
    #[test] future_with_hidden_output_region_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Future>::Output) -> Box<dyn Show + 'a>
            where F: Future, F: 'a, <F as Future>::Output: Show
        {
            Box::new(o)
        }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let v: &'static u32 = &5;
            let f = async move { let r: &u32 = v; r };
            boxit::<'static, _>(f, &*b)
        }
    } => Err(err) => assert_any_vir_error_msg(err, "coroutine")
}

// closures with only bound regions in their signature, function items without early-bound
// lifetimes, closures that are called or stored (not passed to a callee through a bound),
// and `async fn`s are accepted
test_verify_one_file_with_options! {
    #[test] closures_function_items_and_futures_without_hidden_regions_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn apply<F: Fn(&u32) -> bool>(f: F, x: &u32) -> bool { f(x) }
        #[verifier::external_body]
        fn apply2<F: for<'x> Fn(&'x u32) -> &'x u32>(f: F, x: &u32) -> u32 { *f(x) }
        fn id<'a>(x: &'a u32) -> &'a u32 { x }
        fn is_zero(x: &u32) -> bool { *x == 0 }
        async fn plain(x: &u32) -> u32 { 0 }
        async fn with_ref<'a>(x: &'a u32) -> &'a u32 { x }
        fn h(r: &u32) {
            let a = apply(|y: &u32| *y > 1, r);
            let b = apply(|y: &u32| *y > *r, r);
            let c = apply2(|v| v, r);
            let d = apply2(id, r);
            let e = apply(is_zero, r);
            let _f = plain(r);
            let _g = with_ref(r);
        }
        // (the bound of `Option::map` normalizes the output of the closure to a parameter)
        fn m(o: Option<&u32>) {
            let a = o.map(|x| x);
            let b = o.map(|x: &u32| -> &u32 { x });
        }
        fn k() {
            let v: &'static u32 = &5;
            let c = move |_u: ()| -> &u32 { v };
            let a = c(());
            let o = Some(c);
            let bx = Box::new(c);
        }
    } => Ok(())
}

// a closure or function item wrapped in an ADT (`Box`, `Option`, a user struct) is an argument of
// the callee for a parameter that it can use through a projection: every type in the argument is
// walked, not only the arguments of the ADT for parameters that a clause of the ADT mentions
test_verify_one_file_with_options! {
    #[test] closure_in_box_passed_to_projecting_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub struct W<F>(pub F);
        impl<F: Fn(X) -> R, X, R> Call<X> for W<F> { type Out = R; }
        impl<F: Fn(X) -> R, X, R> Call<X> for Option<F> { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            boxit::<'static, _>(Box::new(cl), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] closure_in_user_wrapper_passed_to_projecting_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub struct W<F>(pub F);
        impl<F: Fn(X) -> R, X, R> Call<X> for W<F> { type Out = R; }
        impl<F: Fn(X) -> R, X, R> Call<X> for Option<F> { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            boxit::<'static, _>(W(cl), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] closure_in_option_passed_to_projecting_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub struct W<F>(pub F);
        impl<F: Fn(X) -> R, X, R> Call<X> for W<F> { type Out = R; }
        impl<F: Fn(X) -> R, X, R> Call<X> for Option<F> { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            boxit::<'static, _>(Some(cl), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] fn_item_in_box_passed_to_projecting_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub struct W<F>(pub F);
        impl<F: Fn(X) -> R, X, R> Call<X> for W<F> { type Out = R; }
        impl<F: Fn(X) -> R, X, R> Call<X> for Option<F> { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        fn mk<'s>(v: &'static u32) -> &'s u32 where 's: 's { v }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            boxit::<'static, _>(Box::new(mk), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] closure_in_wrapper_as_trait_self_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Tr { type Out;
            #[verifier::external_body]
            fn go<'a>(self, o: Self::Out) -> Box<dyn Show + 'a>
                where Self: Sized + 'a, Self::Out: Show { Box::new(o) } }
        impl<F: Fn(&'static u32) -> R, R> Tr for F { type Out = R; }
        pub struct W<F>(pub F);
        impl<F: Fn(&'static u32) -> R, R> Tr for W<F> { type Out = R; }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            Tr::go::<'static>(W(cl), &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] closure_in_box_in_struct_with_bounded_parameter_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub struct W<F>(pub F);
        impl<F: Fn(X) -> R, X, R> Call<X> for W<F> { type Out = R; }
        impl<F: Fn(X) -> R, X, R> Call<X> for Option<F> { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        pub struct H<F: Call<&'static u32>>(pub F);
        impl<F: Call<&'static u32>> Call<&'static u32> for H<F> { type Out = F::Out; }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let h = H(Box::new(cl));
            boxit::<'static, _>(h, &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a callee with only `F: Fn(X) -> R` (whose output the bound normalizes) can still pass a type
// that contains `F` to an item that uses a projection of it (`<Box<F> as Call<X>>::Out`, which is
// `R`, outlives `'a` by `Box<F>: 'a`), so an `Fn` bound counts as a use of the parameter
test_verify_one_file_with_options! {
    #[test] closure_for_fn_bound_passed_on_in_box_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        fn outer<'a, F: Fn(&'static u32) -> R + 'a, R: Show>(f: F, o: R) -> Box<dyn Show + 'a> {
            boxit::<'a, _>(Box::new(f), o)
        }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            outer::<'static, _, _>(cl, &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a value of a type of the crate whose parameter has a bound (`Two<I: Iterator>`, with a field
// `Option<I::Item>`) holds a reference to a local in the field; its argument `Map<_, C>` (a type
// of another crate, whose `F` has no bound) is walked in full, so the closure in it is seen. (The
// outlives components of `Two<Map<Iter<'static, u32>, C>>` are those of `C`, so it can be coerced
// to `Box<dyn Show + 'static>` without any callee that projects.)
test_verify_one_file_with_options! {
    #[test] closure_in_iterator_adaptor_in_struct_with_projection_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let q = Some(E.iter().map(cl));
            let t = Two { it: q, h: Some(&*b) };
            Box::new(t)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// The hidden type of an `impl Trait` that a body returns must outlive the region bound of the
// opaque type, and rustc proves that from the components of the hidden type. A generic body
// that returns a projection `<F as Call<X>>::Out` as `impl Show + 'a` relies on `F: 'a`.
test_verify_one_file_with_options! {
    #[test] callee_returns_projection_as_impl_trait_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub fn opq<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> impl Show + 'a
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            o
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same with the bound stated, and a body that returns an `impl Trait` of a plain type
test_verify_one_file_with_options! {
    #[test] callee_returns_impl_trait_with_stated_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        fn opq<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> impl Show + 'a
            where F: Call<&'static u32> + 'a,
                  <F as Call<&'static u32>>::Out: Show + 'a,
        {
            o
        }
        fn plain<'a>(x: &'a u32) -> impl Show + 'a { x }
        fn num() -> impl Show { 5u32 }
    } => Ok(())
}

// A trait method is called on a projection, and the impl that rustc selects for it has a bound
// `T: 'static`: the call needs `<F as Call<X>>::Out: 'static`, which rustc proves from `F: 'static`.
test_verify_one_file_with_options! {
    #[test] callee_calls_method_of_impl_with_static_bound_on_projection_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Leak { fn leak(self) -> Box<dyn Show>; }
        impl<T: Show + 'static> Leak for T {
            fn leak(self) -> Box<dyn Show> { Box::new(self) }
        }
        pub fn call_leak<F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show>
            where F: Call<&'static u32> + 'static, <F as Call<&'static u32>>::Out: Show
        {
            o.leak()
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the bound stated for the region that the impl needs (`'static`) is accepted; a bound for
// another region does not say that the projection is `'static`
test_verify_one_file_with_options! {
    #[test] callee_states_static_bound_for_impl_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Leak { fn leak(self) -> Box<dyn Show>; }
        impl<T: Show + 'static> Leak for T {
            fn leak(self) -> Box<dyn Show> { Box::new(self) }
        }
        fn call_leak<F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show>
            where F: Call<&'static u32> + 'static,
                  <F as Call<&'static u32>>::Out: Show + 'static,
        {
            o.leak()
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] callee_states_bound_for_other_region_than_impl_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Leak { fn leak(self) -> Box<dyn Show>; }
        impl<T: Show + 'static> Leak for T {
            fn leak(self) -> Box<dyn Show> { Box::new(self) }
        }
        pub fn call_leak<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show>
            where F: Call<&'static u32> + 'static,
                  <F as Call<&'static u32>>::Out: Show + 'a,
        {
            o.leak()
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A closure that captures a value whose type is a projection has the components of the
// projection as its own: `{closure}: 'a` follows from `F: 'a` as well.
test_verify_one_file_with_options! {
    #[test] callee_coerces_closure_capturing_projection_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Run { fn run(&self) -> u32; }
        impl<C: Fn() -> u32> Run for C {
            #[verifier::external_body]
            fn run(&self) -> u32 { self() }
        }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Run + 'a>
            where F: Call<&'static u32> + 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(move || o.show())
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a closure that captures a plain value is accepted
test_verify_one_file_with_options! {
    #[test] callee_coerces_closure_capturing_plain_value_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Run { fn run(&self) -> u32; }
        impl<C: Fn() -> u32> Run for C {
            #[verifier::external_body]
            fn run(&self) -> u32 { self() }
        }
        fn boxit<'a, T: Copy + 'a>(t: T) -> Box<dyn Run + 'a> {
            Box::new(move || { let _x = t; 0 })
        }
    } => Ok(())
}

// The same through two crates that Verus verifies: a generic function of the first crate that relies
// on the bound is rejected where it is checked (a program that calls it never gets to see it
// unchecked), and a body of the second crate that has no type parameter is checked on its own.
test_verify_crates! {
    #[test] callee_of_other_crate_relies_on_projection_bound_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Call<X> { type Out; }
            impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
                where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
            {
                Box::new(o)
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let cl = |v: &'static u32| -> &u32 { v };
                boxit::<'static, _>(cl, &*b)
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_crates! {
    #[test] closure_in_struct_of_other_crate_with_projection_field_coerced_to_dyn_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
            impl<I: Iterator> Show for Two<I> where I::Item: Show {
                #[verifier::external_body]
                fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
            fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let cl = |v: &'static u32| -> &u32 { v };
                let q = Some(E.iter().map(cl));
                let t = Two { it: q, h: Some(&*b) };
                Box::new(t)
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a callee of another crate that Verus does not check (`external_body`): the closure is rejected as
// its argument
test_verify_crates! {
    #[test] closure_passed_to_unchecked_callee_of_other_crate_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Call<X> { type Out; }
            impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            #[verifier::external_body]
            pub fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
                where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
            {
                Box::new(o)
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            pub fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let cl = |v: &'static u32| -> &u32 { v };
                boxit::<'static, _>(cl, &*b)
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A library built without lifetime checking did not run the checks of rust-lang/rust#84366 on its
// functions: a crate that imports it judges them by their where-clauses and signature (here the
// library function relies on the unstated bound, which rule 1 rejects when the library is built
// normally, and a where-clause mentions its parameter).
#[test]
fn library_without_lifetime_checking_is_unchecked_84366() {
    let lib = verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
    };
    let user = verus_code! {
        use vstd::prelude::*;
        use a::*;
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            boxit::<'static, _>(cl, &*b)
        }
    };
    let crates = vec![("a", None, lib), ("b", None, user)];
    let result = verify_crates_with_lib_options(
        "library_without_lifetime_checking_is_unchecked_84366",
        crates,
        &[],
        &["--no-lifetime"],
    );
    let err = result.err().expect("the importer must be rejected");
    assert!(err.errors.iter().any(|e| e.message.contains("built without lifetime checks")));
    assert_vir_error_msg(err, "rust-lang/rust#84366");
}

// ... but only for the parameters that its where-clauses mention (the caller-side rule): a library
// function that has no where-clause on its parameter is accepted with a closure that has a
// `'static` region in its signature.
#[test]
fn library_without_lifetime_checking_unconstrained_parameter_is_accepted_84366() {
    let lib = verus_code! {
        use vstd::prelude::*;
        pub fn id<T>(t: T) -> T { t }
    };
    let user = verus_code! {
        use vstd::prelude::*;
        use a::*;
        pub fn go() {
            let cl = |v: &'static u32| -> u32 { 7 };
            let _f = id(cl);
        }
    };
    let crates = vec![("a", None, lib), ("b", None, user)];
    let result = verify_crates_with_lib_options(
        "library_without_lifetime_checking_unconstrained_parameter_is_accepted_84366",
        crates,
        &[],
        &["--no-lifetime"],
    );
    assert!(result.is_ok());
}

// An export is only used with the `rlib` of its own build: the importer trusts the facts in it
// about the code in the library (here a library of the same name whose function differs).
#[test]
fn export_of_another_build_than_the_rlib_is_rejected() {
    let build = |dir: &std::path::Path, body: &str| {
        std::fs::create_dir_all(dir).unwrap();
        let file = dir.join("a.rs");
        let code = format!(
            "{FEATURE_PRELUDE}{USE_PRELUDE}\nuse vstd::prelude::*; verus!{{ pub fn f() -> u32 {{ {body} }} }}\n"
        );
        std::fs::write(&file, code).unwrap();
        let rlib = dir.join("liba.rlib");
        let vir = dir.join("a.vir");
        let args = CrateArgs { export: Some((rlib.clone(), vir.clone())), ..Default::default() };
        let out = run_verus_with_crate_args(&["--crate-name=a"], dir, &file, true, true, &args);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        (rlib, vir)
    };
    let user = |dir: &std::path::Path, rlib: std::path::PathBuf, vir: std::path::PathBuf| {
        let file = dir.join("b.rs");
        let code = format!(
            "{}{}\n{}",
            FEATURE_PRELUDE,
            USE_PRELUDE,
            "use vstd::prelude::*; verus!{ fn g() -> u32 { a::f() } } fn main() {}\n"
        );
        std::fs::write(&file, code).unwrap();
        let args = CrateArgs { deps: vec![("a".to_string(), rlib, vir)], ..Default::default() };
        run_verus_with_crate_args(&["--crate-name=b"], dir, &file, true, true, &args)
    };
    let current_exe = std::env::current_exe().unwrap();
    let target_dir = current_exe.parent().unwrap().parent().unwrap();
    let root = target_dir.join("test_inputs").join("export_of_another_build_84366");
    let _ = std::fs::remove_dir_all(&root);
    let (rlib1, vir1) = build(&root.join("one"), "1");
    let (rlib2, _vir2) = build(&root.join("two"), "2");
    let ok = user(&root.join("one"), rlib1.clone(), vir1.clone());
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    let bad = user(&root.join("one"), rlib2, vir1);
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("does not belong to the library"));
    std::fs::remove_dir_all(&root).unwrap();
}

// A binary has no metadata, and rustc does not hash its HIR without incremental compilation: its
// export is written without the crate hash (nothing can import a binary), instead of an internal
// compiler error when the hash is asked for
#[test]
fn export_of_a_binary_is_written_without_crate_hash() {
    let current_exe = std::env::current_exe().unwrap();
    let target_dir = current_exe.parent().unwrap().parent().unwrap();
    let dir = target_dir.join("test_inputs").join("export_of_a_binary_84366");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("m.rs");
    let code = format!(
        "{FEATURE_PRELUDE}{USE_PRELUDE}\nuse vstd::prelude::*; verus!{{ fn f(x: u8) -> (r: u8) ensures r == x {{ x }} fn main() {{ let _ = f(1); }} }}\n"
    );
    std::fs::write(&file, code).unwrap();
    let vir = dir.join("m.vir");
    let args = CrateArgs { export: Some((dir.join("m"), vir.clone())), ..Default::default() };
    let out = run_verus_with_crate_args(
        &["--crate-name=m", "--crate-type=bin"],
        &dir,
        &file,
        true,
        true,
        &args,
    );
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(vir.exists());
    std::fs::remove_dir_all(&dir).unwrap();
}

// the callee that states the bound, and a closure without a region in its signature, are accepted
test_verify_crates! {
    #[test] callee_of_other_crate_states_projection_bound_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Call<X> { type Out; }
            impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
            pub trait Show { fn show(&self) -> u32; }
            impl Show for u32 { fn show(&self) -> u32 { *self } }
            pub fn boxit<'a, F>(_f: F, o: <F as Call<u32>>::Out) -> Box<dyn Show + 'a>
                where F: Call<u32> + 'a, <F as Call<u32>>::Out: Show + 'a
            {
                Box::new(o)
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            fn go() -> Box<dyn Show> {
                let cl = |v: u32| -> u32 { v };
                boxit::<'static, _>(cl, 5u32)
            }
        },
    ] => Ok(())
}

// A bound that states `<F as Call<X>>::Out: 'a` for a region other than the one that the item has for
// `F` (`F: 'b`) does not cover the proof that rustc makes from `F: 'b`: a caller passes a short `'a`
// and `'static` for `'b`.
test_verify_one_file_with_options! {
    #[test] callee_states_bound_for_other_region_than_parameter_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub fn boxit<'a, 'b, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'b>
            where F: Call<&'static u32> + 'b, <F as Call<&'static u32>>::Out: Show + 'a
        {
            Box::new(o)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// `F: 'a` that the argument type `&'a F` implies counts as a bound on the parameter, so a bound
// stated for an unrelated region does not cover what rustc proves from it
test_verify_one_file_with_options! {
    #[test] callee_states_bound_for_other_region_than_implied_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub fn boxit<'a, 'c, F>(_f: &'a F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, <F as Call<&'static u32>>::Out: Show + 'c
        {
            Box::new(o)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the bound stated for the region of the implied bound is accepted
test_verify_one_file_with_options! {
    #[test] callee_states_bound_for_the_region_of_implied_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        fn boxit<'a, F>(_f: &'a F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, <F as Call<&'static u32>>::Out: Show + 'a
        {
            Box::new(o)
        }
    } => Ok(())
}

// the bound stated for the same region, for a longer region (`'a: 'b`), and for `'static`, are accepted
test_verify_one_file_with_options! {
    #[test] callee_states_bound_for_the_region_of_parameter_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        fn same<'b, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'b>
            where F: Call<&'static u32> + 'b, <F as Call<&'static u32>>::Out: Show + 'b
        {
            Box::new(o)
        }
        fn longer<'a, 'b, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'b>
            where 'a: 'b, F: Call<&'static u32> + 'b, <F as Call<&'static u32>>::Out: Show + 'a
        {
            Box::new(o)
        }
        fn forever<'b, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'b>
            where F: Call<&'static u32> + 'b, <F as Call<&'static u32>>::Out: Show + 'static
        {
            Box::new(o)
        }
    } => Ok(())
}

// A body with no type parameter proves `X: 'r` for a type `X` that holds a closure with a hidden
// region inside an ADT with a projection field (`Two<Map<Iter, C>>`, field `Option<I::Item>`) from
// the components of `X`, which skip the field's type. The coercion to a `dyn` type can be in a
// callee: the caller proves the callee's clause, the bound that the callee's signature implies, or
// the clause of the impl that rustc selects. Each program below verified and read freed memory
// without the rule; the callee is verified, `external_body`, in another crate, or in vstd.

// the callee states `T: 'static`
test_verify_one_file_with_options! {
    #[test] callee_clause_on_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep<T: Show + 'static>(t: T) -> Box<dyn Show> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            keep(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the bound `T: 'a` is implied by the argument `&'a T` (the callee states nothing)
test_verify_one_file_with_options! {
    #[test] callee_implied_bound_of_shared_reference_on_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = Two { it: Some(E.iter().map(cl)), h: None };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
                r = keep2(t1, &t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same for `&'a mut T`
test_verify_one_file_with_options! {
    #[test] callee_implied_bound_of_mutable_reference_on_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep3<'a, T: Show>(t: T, w: &'a mut T) -> Box<dyn Show + 'a> {
            let _w = w;
            Box::new(t)
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &'static u32| -> &u32 { v };
            let mut t2 = Two { it: Some(E.iter().map(cl)), h: None };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
                r = keep3(t1, &mut t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a trait method whose selected impl has `T: 'static`
test_verify_one_file_with_options! {
    #[test] selected_impl_clause_on_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub trait Leak { fn leak(self) -> Box<dyn Show>; }
        impl<T: Show + 'static> Leak for T {
            fn leak(self) -> Box<dyn Show> { Box::new(self) }
        }
        pub fn call_leak<T: Leak>(t: T) -> Box<dyn Show> { t.leak() }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            t.leak()
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same through a callee with a bound `T: Leak`
test_verify_one_file_with_options! {
    #[test] selected_impl_clause_through_generic_callee_on_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub trait Leak { fn leak(self) -> Box<dyn Show>; }
        impl<T: Show + 'static> Leak for T {
            fn leak(self) -> Box<dyn Show> { Box::new(self) }
        }
        pub fn call_leak<T: Leak>(t: T) -> Box<dyn Show> { t.leak() }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            call_leak(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a closure that captures the value, passed to a callee with `F: 'static`
test_verify_one_file_with_options! {
    #[test] closure_capturing_type_with_projecting_field_passed_to_static_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub trait Thunk { fn go(&self) -> u32; }
        impl<F: Fn() -> u32> Thunk for F {
            #[verifier::external_body]
            fn go(&self) -> u32 { self() }
        }
        pub fn keepf<F: Thunk + 'static>(f: F) -> Box<dyn Thunk> { Box::new(f) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Thunk> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            keepf(move || t.show())
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.go() }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a user struct with an `Option<I::Item>` field
test_verify_one_file_with_options! {
    #[test] user_struct_with_projecting_field_passed_to_static_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Held<I: Iterator> { pub src: I, pub last: Option<<I as Iterator>::Item> }
        impl<I: Iterator> Show for Held<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.last { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep<T: Show + 'static>(t: T) -> Box<dyn Show> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Held { src: E.iter().map(cl), last: Some(&*b) };
            keep(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a struct that holds a struct with the projecting field
test_verify_one_file_with_options! {
    #[test] nested_struct_with_projecting_field_passed_by_reference_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        pub struct Outer<I: Iterator> { pub inner: Two<I>, pub n: u32 }
        impl<I: Iterator> Show for Outer<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.inner.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = Outer { inner: Two { it: Some(E.iter().map(cl)), h: None }, n: 0 };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Outer { inner: Two { it: Some(E.iter().map(cl)), h: Some(&*b) }, n: 0 };
                r = keep2(t1, &t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the callee is `external_body`
test_verify_one_file_with_options! {
    #[test] unchecked_callee_implied_bound_on_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        #[verifier::external_body]
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = Two { it: Some(E.iter().map(cl)), h: None };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
                r = keep2(t1, &t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a callee of vstd (`F: 'static`, `external_body`)
test_verify_one_file_with_options! {
    #[test] vstd_spawn_of_closure_capturing_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        #[verifier::external_body]
        fn pause() { std::thread::sleep(std::time::Duration::from_millis(500)); }
        fn main_() -> u32 {
            let cl = |v: &'static u32| -> &u32 { v };
            let h;
            {
                let b = Box::new(7u32);
                let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
                h = vstd::thread::spawn(move || { pause(); t.show() });
            }
            let _o = Box::new(99u32);
            match h.join() { Ok(v) => v, Err(_) => 0 }
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the callee has no bound on `T` but `T: 'static` (the impl `impl<T: 'static> Obj for T` makes the coercion work)
test_verify_one_file_with_options! {
    #[test] callee_with_only_static_bound_on_type_with_projecting_field_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub trait Obj { fn obj(&self) -> u32; }
        impl<T: 'static> Obj for T {
            #[verifier::external_body]
            fn obj(&self) -> u32 { 0 }
        }
        pub fn keep0<T: 'static>(t: T) -> Box<dyn Obj> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Obj> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            keep0(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.obj() }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same, the callee is verified, in another crate
test_verify_crates! {
    #[test] callee_of_other_crate_with_only_static_bound_on_type_with_projecting_field_84366 [
        "a" => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub trait Obj { fn obj(&self) -> u32; }
        impl<T: 'static> Obj for T {
            #[verifier::external_body]
            fn obj(&self) -> u32 { 0 }
        }
        pub fn keep0<T: 'static>(t: T) -> Box<dyn Obj> { Box::new(t) }
        },
        "b" => verus_code! {
        use vstd::prelude::*;
        use a::*;
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Obj> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            keep0(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.obj() }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the callee is verified, in another crate
test_verify_crates! {
    #[test] callee_clause_of_other_crate_on_type_with_projecting_field_84366 [
        "a" => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep<T: Show + 'static>(t: T) -> Box<dyn Show> { Box::new(t) }
        },
        "b" => verus_code! {
        use vstd::prelude::*;
        use a::*;
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            keep(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the bound implied by `&'a T`, the callee is verified, in another crate
test_verify_crates! {
    #[test] callee_implied_bound_of_other_crate_on_type_with_projecting_field_84366 [
        "a" => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        },
        "b" => verus_code! {
        use vstd::prelude::*;
        use a::*;
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = Two { it: Some(E.iter().map(cl)), h: None };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
                r = keep2(t1, &t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a generic callee of another crate with `T: Leak`
test_verify_crates! {
    #[test] selected_impl_clause_of_other_crate_on_type_with_projecting_field_84366 [
        "a" => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub trait Leak { fn leak(self) -> Box<dyn Show>; }
        impl<T: Show + 'static> Leak for T {
            fn leak(self) -> Box<dyn Show> { Box::new(self) }
        }
        pub fn call_leak<T: Leak>(t: T) -> Box<dyn Show> { t.leak() }
        },
        "b" => verus_code! {
        use vstd::prelude::*;
        use a::*;
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
            call_leak(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the callee is `external_body`, in another crate
test_verify_crates! {
    #[test] unchecked_callee_of_other_crate_implied_bound_on_type_with_projecting_field_84366 [
        "a" => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        #[verifier::external_body]
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        },
        "b" => verus_code! {
        use vstd::prelude::*;
        use a::*;
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = Two { it: Some(E.iter().map(cl)), h: None };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Two { it: Some(E.iter().map(cl)), h: Some(&*b) };
                r = keep2(t1, &t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same programs with a closure that has no region in its signature are accepted

// the callee states `T: 'static`
test_verify_one_file_with_options! {
    #[test] callees_with_closure_without_hidden_region_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep<T: Show + 'static>(t: T) -> Box<dyn Show> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &u32| -> u32 { *v };
            let t = Two { it: Some(E.iter().map(cl)), h: None };
            keep(t)
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
    } => Ok(())
}

// the bound implied by `&'a T`
test_verify_one_file_with_options! {
    #[test] implied_bound_with_closure_without_hidden_region_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &u32| -> u32 { *v };
            let t2 = Two { it: Some(E.iter().map(cl)), h: None };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Two { it: Some(E.iter().map(cl)), h: None };
                r = keep2(t1, &t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
    } => Ok(())
}

// a selected impl with `T: 'static`, a nested struct
test_verify_one_file_with_options! {
    #[test] selected_impl_clause_with_closure_without_hidden_region_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        pub struct Outer<I: Iterator> { pub inner: Two<I>, pub n: u32 }
        impl<I: Iterator> Show for Outer<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.inner.h { Some(x) => x.show(), None => 0 } }
        }
        pub trait Leak { fn leak(self) -> Box<dyn Show>; }
        impl<T: Show + 'static> Leak for T {
            fn leak(self) -> Box<dyn Show> { Box::new(self) }
        }
        pub fn call_leak<T: Leak>(t: T) -> Box<dyn Show> { t.leak() }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &u32| -> u32 { *v };
            let t = Outer { inner: Two { it: Some(E.iter().map(cl)), h: None }, n: 0 };
            t.leak()
        }
        fn main_() -> u32 { let r = go(); let _o = Box::new(99u32); r.show() }
    } => Ok(())
}

// the callee is in another crate
test_verify_crates! {
    #[test] callee_of_other_crate_with_closure_without_hidden_region_84366 [
        "a" => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct Two<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        impl<I: Iterator> Show for Two<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.h { Some(x) => x.show(), None => 0 } }
        }
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        },
        "b" => verus_code! {
        use vstd::prelude::*;
        use a::*;
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn main_() -> u32 {
            let cl = |v: &u32| -> u32 { *v };
            let t2 = Two { it: Some(E.iter().map(cl)), h: None };
            let r;
            {
                let b = Box::new(7u32);
                let t1 = Two { it: Some(E.iter().map(cl)), h: None };
                r = keep2(t1, &t2);
            }
            let _o = Box::new(99u32);
            r.show()
        }
        },
    ] => Ok(())
}

// a generic body that passes on a reference that its own signature gives it: the bound that the type
// `&'a F::Out` implies is the signature's, and the callers prove it
test_verify_one_file_with_options! {
    #[test] generic_body_passes_on_reference_with_implied_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        fn forward<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out, w: &'a <F as Call<&'static u32>>::Out)
            -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, <F as Call<&'static u32>>::Out: Show
        {
            keep2(o, w)
        }
    } => Ok(())
}

// A field that only `Ghost` holds has no value at run time: a type whose only projecting field is a
// ghost one (the wrapper of a `for` loop over `v.iter().map(|x| ..)`) is accepted at the sites of a
// callee (here the bound that the type of an argument implies, for a callee with no where-clause);
// the same type with an exec projecting field is rejected. The coercion to a `dyn` type counts a ghost
// field as before.
test_verify_one_file_with_options! {
    #[test] ghost_projecting_field_at_callee_sites_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct G<I: Iterator> { pub it: Option<I>, pub g: Ghost<Seq<I::Item>> }
        pub fn take<'a, T>(_t: T, _w: &'a T) {}
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = G { it: Some(E.iter().map(cl)), g: Ghost(Seq::empty()) };
            let t1 = G { it: Some(E.iter().map(cl)), g: Ghost(Seq::empty()) };
            take(t1, &t2);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] exec_projecting_field_at_callee_sites_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct G<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        pub fn take<'a, T>(_t: T, _w: &'a T) {}
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = G { it: Some(E.iter().map(cl)), h: None };
            let t1 = G { it: Some(E.iter().map(cl)), h: None };
            take(t1, &t2);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A field that `Tracked` holds counts at the sites of a callee: a tracked value is held for proofs,
// and a tracked reference that outlives what it refers to could justify a read of freed memory.
test_verify_one_file_with_options! {
    #[test] tracked_projecting_field_at_callee_sites_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct G<I: Iterator> { pub it: Option<I>, pub t: Tracked<Option<I::Item>> }
        pub fn take<'a, T>(_t: T, _w: &'a T) {}
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() {
            let cl = |v: &'static u32| -> &u32 { v };
            let t2 = G { it: Some(E.iter().map(cl)), t: Tracked(None) };
            let t1 = G { it: Some(E.iter().map(cl)), t: Tracked(None) };
            take(t1, &t2);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] ghost_projecting_field_coerced_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        pub struct G<I: Iterator> { pub it: Option<I>, pub g: Ghost<Seq<I::Item>> }
        impl<I: Iterator> Show for G<I> {
            #[verifier::external_body]
            fn show(&self) -> u32 { 0 }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let cl = |v: &'static u32| -> &u32 { v };
            Box::new(G { it: Some(E.iter().map(cl)), g: Ghost(Seq::empty()) })
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A value with a named region of the item that its signature does not give comes from a callee whose
// result region no argument has (`Box::leak`: `fn leak<'a>(b: Box<T>) -> &'a mut T`). The caller
// chooses `'a`, so `T: 'a` is a bound that rustc proves from `F: 'a` for `T = <F as Make>::Out`: the
// item must state it. The program that uses the value as a reference argument was rejected only
// where a closure with a hidden region is passed to it, and not for an item of another crate whose
// signature names the projection only inside a struct.
test_verify_one_file_with_options! {
    #[test] generic_body_with_region_from_leak_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type Out; }
        impl<F: Fn(&'static u32) -> R, R> Make for F { type Out = R; }
        pub struct W<F: Make> { pub v: F::Out, pub p: core::marker::PhantomData<F> }
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T {
            #[verifier::external_body]
            fn show(&self) -> u32 { 0 }
        }
        pub assume_specification<'a, T: ?Sized, A: core::alloc::Allocator>[ Box::<T, A>::leak ](
            b: Box<T, A>,
        ) -> &'a mut T where A: 'a;
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        pub fn g<'a, F: Make + 'a>(w1: W<F>, w2: W<F>) -> Box<dyn Show + 'a> {
            let w: &'a mut <F as Make>::Out = Box::leak(Box::new(w2.v));
            keep2(w1.v, &*w)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_crates! {
    #[test] callee_of_other_crate_with_region_from_leak_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Make { type Out; }
            impl<F: Fn(&'static u32) -> R, R> Make for F { type Out = R; }
            pub struct W<F: Make> { pub v: F::Out, pub p: core::marker::PhantomData<F> }
            pub trait Show { fn show(&self) -> u32; }
            impl<T> Show for T {
                #[verifier::external_body]
                fn show(&self) -> u32 { 0 }
            }
            pub assume_specification<'a, T: ?Sized, A: core::alloc::Allocator>[ Box::<T, A>::leak ](
                b: Box<T, A>,
            ) -> &'a mut T where A: 'a;
            pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
            pub fn g<'a, F: Make + 'a>(w1: W<F>, w2: W<F>) -> Box<dyn Show + 'a> {
                let w: &'a mut <F as Make>::Out = Box::leak(Box::new(w2.v));
                keep2(w1.v, &*w)
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            fn ph<F>(_f: &F) -> core::marker::PhantomData<F> { core::marker::PhantomData }
            fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let c = Box::new(8u32);
                let cl = |v: &'static u32| -> &u32 { v };
                let w1 = W { v: &*b, p: ph(&cl) };
                let w2 = W { v: &*c, p: ph(&cl) };
                g::<'static, _>(w1, w2)
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the item that states the bound is accepted
test_verify_one_file_with_options! {
    #[test] generic_body_with_region_from_leak_states_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type Out; }
        impl<F: Fn(&'static u32) -> R, R> Make for F { type Out = R; }
        pub struct W<F: Make> { pub v: F::Out, pub p: core::marker::PhantomData<F> }
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T {
            #[verifier::external_body]
            fn show(&self) -> u32 { 0 }
        }
        pub assume_specification<'a, T: ?Sized, A: core::alloc::Allocator>[ Box::<T, A>::leak ](
            b: Box<T, A>,
        ) -> &'a mut T where A: 'a;
        pub fn keep2<'a, T: Show>(t: T, _w: &'a T) -> Box<dyn Show + 'a> { Box::new(t) }
        pub fn g<'a, F: Make + 'a>(w1: W<F>, w2: W<F>) -> Box<dyn Show + 'a>
            where <F as Make>::Out: 'a
        {
            let w: &'a mut <F as Make>::Out = Box::leak(Box::new(w2.v));
            keep2(w1.v, &*w)
        }
    } => Ok(())
}

// A bound `T: 'static` that the signature of a callee implies (`Option<&'static T>`), or that a type
// written in the body implies (`let n: Option<&'static T> = None;`), is a need of a generic body
// like a callee's where-clause: rustc proves it for a projection from `F: 'static`.
test_verify_one_file_with_options! {
    #[test] callee_implies_static_bound_on_projection_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type Out; }
        impl<F: Fn(&'static u32) -> R, R> Make for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T {
            #[verifier::external_body]
            fn show(&self) -> u32 { 0 }
        }
        #[verifier::external_body]
        pub fn take<T: Show>(_p: Option<&'static T>, t: T) -> Box<dyn Show> { Box::new(t) }
        pub fn g<F: Make + 'static>(_f: F, o: <F as Make>::Out) -> Box<dyn Show> {
            take(None, o)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file_with_options! {
    #[test] written_static_reference_to_projection_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type Out; }
        impl<F: Fn(&'static u32) -> R, R> Make for F { type Out = R; }
        pub fn sink<U>(_u: U) {}
        pub fn g<F: Make + 'static>(_f: F) {
            let n: Option<&'static <F as Make>::Out> = None;
            sink(n);
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same with the bound stated, and a written reference with an elided lifetime, are accepted
test_verify_one_file_with_options! {
    #[test] written_static_reference_to_projection_with_stated_bound_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type Out; }
        impl<F: Fn(&'static u32) -> R, R> Make for F { type Out = R; }
        pub fn sink<U>(_u: U) {}
        pub fn g<F: Make + 'static>(_f: F) where <F as Make>::Out: 'static {
            let n: Option<&'static <F as Make>::Out> = None;
            sink(n);
        }
        pub fn h<F: Make>(_f: F, o: <F as Make>::Out) {
            let r: &<F as Make>::Out = &o;
            sink(r);
        }
    } => Ok(())
}

// the projection is in a field of a field of a field of a field of a field: the walk of the fields
// does not stop at a bound that a type of five nested structs passes
test_verify_one_file_with_options! {
    #[test] closure_in_deeply_nested_struct_with_projection_field_coerced_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        pub struct E5<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        pub struct D5<I: Iterator> { pub e: E5<I> }
        pub struct C5<I: Iterator> { pub d: D5<I> }
        pub struct B5<I: Iterator> { pub c: C5<I> }
        pub struct A5<I: Iterator> { pub b: B5<I> }
        impl<I: Iterator> Show for A5<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.b.c.d.e.h { Some(x) => x.show(), None => 0 } }
        }
        fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let q = Some(E.iter().map(cl));
            let t = A5 { b: B5 { c: C5 { d: D5 { e: E5 { it: q, h: Some(&*b) } } } } };
            Box::new(t)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same type in the signature of a verified generic function of another crate: the library
// is rejected, because its coercion of the type does not state a bound for the projection
test_verify_crates! {
    #[test] deeply_nested_struct_with_projection_field_in_verified_callee_of_other_crate_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub struct E5<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
            pub struct D5<I: Iterator> { pub e: E5<I> }
            pub struct C5<I: Iterator> { pub d: D5<I> }
            pub struct B5<I: Iterator> { pub c: C5<I> }
            pub struct A5<I: Iterator> { pub b: B5<I> }
            impl<I: Iterator> Show for A5<I> where I::Item: Show {
                #[verifier::external_body]
                fn show(&self) -> u32 { match &self.b.c.d.e.h { Some(x) => x.show(), None => 0 } }
            }
            pub fn leak<'a, I: Iterator + 'a>(x: A5<I>) -> Box<dyn Show + 'a> where I::Item: Show {
                Box::new(x)
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the deep type without a closure that has a free region is accepted
test_verify_one_file_with_options! {
    #[test] deeply_nested_struct_with_projection_field_without_closure_coerced_to_dyn_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for u32 { fn show(&self) -> u32 { *self } }
        pub struct E5<I: Iterator> { pub it: Option<I>, pub h: Option<I::Item> }
        pub struct D5<I: Iterator> { pub e: E5<I> }
        pub struct C5<I: Iterator> { pub d: D5<I> }
        pub struct B5<I: Iterator> { pub c: C5<I> }
        pub struct A5<I: Iterator> { pub b: B5<I> }
        impl<I: Iterator> Show for A5<I> where I::Item: Show {
            #[verifier::external_body]
            fn show(&self) -> u32 { match &self.b.c.d.e.h { Some(x) => x.show(), None => 0 } }
        }
        fn go() -> Box<dyn Show> {
            let t = A5 { b: B5 { c: C5 { d: D5 { e: E5 { it: Some(vec![1u32].into_iter()), h: Some(7u32) } } } } };
            Box::new(t)
        }
    } => Ok(())
}

// the projection is in the header of an impl that the verified callee's bound selects for the
// closure type, and the method of the impl is `external_body` in a crate that Verus verifies
test_verify_crates! {
    #[test] verified_callee_of_other_crate_selects_unchecked_impl_method_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub trait Call<X> { type Out; }
            impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
            pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
            impl<F: Call<&'static u32> + 'static> Maker<<F as Call<&'static u32>>::Out> for F
                where <F as Call<&'static u32>>::Out: Show
            {
                #[verifier::external_body]
                fn make(self, x: <F as Call<&'static u32>>::Out) -> Box<dyn Show> { Box::new(x) }
            }
            pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            pub fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let cl = |v: &'static u32| -> &u32 { v };
                use_maker(cl, &*b)
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same callee with a closure that has no free region is accepted
test_verify_crates! {
    #[test] verified_callee_of_other_crate_with_closure_without_hidden_region_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for u32 { fn show(&self) -> u32 { *self } }
            pub trait Call<X> { type Out; }
            impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
            pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
            impl<F: Call<&'static u32> + 'static> Maker<<F as Call<&'static u32>>::Out> for F
                where <F as Call<&'static u32>>::Out: Show
            {
                #[verifier::external_body]
                fn make(self, x: <F as Call<&'static u32>>::Out) -> Box<dyn Show> { Box::new(x) }
            }
            pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            fn go() -> u32 {
                let cl = |v: &u32| -> u32 { *v };
                let bx = use_maker(cl, 5u32);
                bx.show()
            }
        },
    ] => Ok(())
}

// the callees of vstd are not treated like callees of the crate: a `for` loop over an iterator
// with a closure that has a free region (the loop helpers of vstd take the iterator) is accepted
test_verify_one_file_with_options! {
    #[test] vstd_for_loop_over_map_with_closure_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        fn go(v: &Vec<u32>) -> (r: u32) {
            let mut s = 0u32;
            for x in it: v.iter().map(|x: &u32| *x)
                invariant s == 0,
            {
                let _ = x;
            }
            s
        }
    } => Ok(())
}

// A function item type holds the generic arguments of the item. A function item that a body forms
// as a value (also passed to a std callee, or called through a value) is a use of the item, so
// a closure type with a free region in its arguments is checked as in a call of the item.
test_verify_one_file! {
    #[test] function_item_value_with_hidden_closure_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
        impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
            #[verifier::external_body]
            fn make(self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
        }
        pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
        pub fn use_pair<M: Maker<X>, X>(p: (M, X)) -> Box<dyn Show> { p.0.make(p.1) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let it = E.iter().map(cl);
            let r = &*b;
            let f = use_maker::<_, _>; f(it, r)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file! {
    #[test] function_item_passed_to_std_callee_with_hidden_closure_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
        impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
            #[verifier::external_body]
            fn make(self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
        }
        pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
        pub fn use_pair<M: Maker<X>, X>(p: (M, X)) -> Box<dyn Show> { p.0.make(p.1) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let it = E.iter().map(cl);
            let r = &*b;
            let o = Some((it, r)).map(use_pair); match o { Some(b) => b, None => { let z: Box<dyn Show> = Box::new(&E[0]); z } }
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file! {
    #[test] function_item_value_without_hidden_region_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
        impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
            #[verifier::external_body]
            fn make(self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
        }
        pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
        pub fn use_pair<M: Maker<X>, X>(p: (M, X)) -> Box<dyn Show> { p.0.make(p.1) }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let f = use_maker::<_, _>; f(E.iter(), &E[0])
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] plain_function_item_passed_to_std_callee_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
        impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
            #[verifier::external_body]
            fn make(self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
        }
        pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
        pub fn use_pair<M: Maker<X>, X>(p: (M, X)) -> Box<dyn Show> { p.0.make(p.1) }
        pub fn plain(x: u32) -> u32 { x }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> u32 {
            let o = Some(5u32).map(plain); let _ = o; let g = use_maker::<_, _>; let z = g(E.iter(), &E[0]); z.show()
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] coercion_to_dyn_selects_impl_with_hidden_closure_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Maker<X> { fn make(&self, x: X) -> Box<dyn Show>; }
        impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
            #[verifier::external_body]
            fn make(&self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            let it = E.iter().map(cl);
            let r = &*b;
            let bx: Box<dyn Maker<&u32>> = Box::new(it);
            bx.make(r)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_one_file! {
    #[test] coercion_to_dyn_of_type_without_hidden_closure_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        pub trait Maker<X> { fn make(&self, x: X) -> Box<dyn Show>; }
        impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
            #[verifier::external_body]
            fn make(&self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
        }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        fn go() -> Box<dyn Show> {
            let bx: Box<dyn Maker<&u32>> = Box::new(E.iter());
            bx.make(&E[0])
        }
    } => Ok(())
}

test_verify_crates! {
    #[test] function_item_value_of_verified_crate_with_hidden_closure_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
            impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
                #[verifier::external_body]
                fn make(self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
            }
            pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
            pub fn use_pair<M: Maker<X>, X>(p: (M, X)) -> Box<dyn Show> { p.0.make(p.1) }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
            pub fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let cl = |v: &'static u32| -> &u32 { v };
                let it = E.iter().map(cl);
                let r = &*b;
                let f = use_maker::<_, _>; f(it, r)
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_crates! {
    #[test] function_item_of_verified_crate_passed_to_std_callee_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub trait Maker<X> { fn make(self, x: X) -> Box<dyn Show>; }
            impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
                #[verifier::external_body]
                fn make(self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
            }
            pub fn use_maker<M: Maker<X>, X>(m: M, x: X) -> Box<dyn Show> { m.make(x) }
            pub fn use_pair<M: Maker<X>, X>(p: (M, X)) -> Box<dyn Show> { p.0.make(p.1) }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
            pub fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let cl = |v: &'static u32| -> &u32 { v };
                let it = E.iter().map(cl);
                let r = &*b;
                let o = Some((it, r)).map(use_pair); match o { Some(b) => b, None => { let z: Box<dyn Show> = Box::new(&E[0]); z } }
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_crates! {
    #[test] coercion_to_dyn_selects_impl_of_verified_crate_with_hidden_closure_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub trait Maker<X> { fn make(&self, x: X) -> Box<dyn Show>; }
            impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
                #[verifier::external_body]
                fn make(&self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
            pub fn go() -> Box<dyn Show> {
                let b = Box::new(7u32);
                let cl = |v: &'static u32| -> &u32 { v };
                let it = E.iter().map(cl);
                let r = &*b;
                let bx: Box<dyn Maker<&u32>> = Box::new(it);
                bx.make(r)
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

test_verify_crates! {
    #[test] coercion_to_dyn_selects_impl_of_verified_crate_without_hidden_closure_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl Show for &u32 { fn show(&self) -> u32 { **self } }
            pub trait Maker<X> { fn make(&self, x: X) -> Box<dyn Show>; }
            impl<I: Iterator + 'static> Maker<I::Item> for I where I::Item: Show {
                #[verifier::external_body]
                fn make(&self, x: I::Item) -> Box<dyn Show> { Box::new(x) }
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
            fn go() -> Box<dyn Show> {
                let bx: Box<dyn Maker<&u32>> = Box::new(E.iter());
                bx.make(&E[0])
            }
        },
    ] => Ok(())
}

// Rule 2 only counts a projecting field whose projection can hold a region that the outlives
// components of the type leave out: the closure is in the arguments of the projection, and its
// normalized type holds a region or a closure, function item or coroutine type. A struct that
// `Peekable` or `FlatMap` resemble, with an item type without a reference, is correct code.

// `Peekable`-like struct whose item type has no reference, over a closure with a region in its signature
test_verify_one_file! {
    #[test] projecting_field_item_without_region_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        exec static F: [u64; 1] ensures F@.len() == 1 { [3] }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        fn go() {
            let p = Peek { it: F.iter().map(|x: &u64| *x), peeked: None };
            let _r: &dyn Show = &p;
        }
    } => Ok(())
}

// the same struct inside another struct
test_verify_one_file! {
    #[test] projecting_field_nested_item_without_region_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        exec static F: [u64; 1] ensures F@.len() == 1 { [3] }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        pub struct Outer<I: Iterator> { pub inner: Peek<I> }
        fn go() {
            let p = Outer { inner: Peek { it: F.iter().map(|x: &u64| *x), peeked: None } };
            let _r: &dyn Show = &p;
        }
    } => Ok(())
}

// `FlatMap`-like struct: the region of the inner iterator is a type argument of the struct itself
test_verify_one_file! {
    #[test] projecting_field_flat_map_inner_region_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        fn go<'a>(v: &'a Vec<Vec<u64>>) {
            let cl = |inner: &'a Vec<u64>| inner.iter();
            let p: Flat<core::slice::Iter<'a, Vec<u64>>, core::slice::Iter<'a, u64>, _> = Flat { it: v.iter(), f: cl, front: None };
            let _r: &dyn Show = &p;
        }
    } => Ok(())
}

// a method call with `&mut self` on the same struct
test_verify_one_file! {
    #[test] projecting_field_flat_map_inner_region_method_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        impl<I: Iterator, U: IntoIterator, F> Flat<I, U, F> { pub fn touch(&mut self) -> bool { self.front.is_none() } }
        fn go<'a>(v: &'a Vec<Vec<u64>>) -> bool {
            let cl = |inner: &'a Vec<u64>| inner.iter();
            let mut p: Flat<core::slice::Iter<'a, Vec<u64>>, core::slice::Iter<'a, u64>, _> = Flat { it: v.iter(), f: cl, front: None };
            p.touch()
        }
    } => Ok(())
}

// `Peekable`-like struct whose item is a reference that the closure returns
test_verify_one_file! {
    #[test] projecting_field_item_reference_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        fn go() {
            let cl = |v: &'static u32| -> &u32 { v };
            let p = Peek { it: E.iter().map(cl), peeked: None };
            let _r: &dyn Show = &p;
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same struct inside another struct
test_verify_one_file! {
    #[test] projecting_field_nested_item_reference_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        pub struct Outer<I: Iterator> { pub inner: Peek<I> }
        fn go() {
            let cl = |v: &'static u32| -> &u32 { v };
            let p = Outer { inner: Peek { it: E.iter().map(cl), peeked: None } };
            let _r: &dyn Show = &p;
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// `FlatMap`-like struct whose closure returns an adapter that holds a closure with a region in its signature
test_verify_one_file! {
    #[test] projecting_field_inner_iterator_holds_closure_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        #[verifier::reject_recursive_types(U)]
        #[verifier::reject_recursive_types(I)]
        #[verifier::reject_recursive_types(F)]
        pub struct Flat<I: Iterator, U: IntoIterator, F: FnMut(I::Item) -> U> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        fn go() {
            let inner = |x: &'static u32| -> &u32 { x };
            let cl = |v: &'static u32| { E.iter().map(inner) };
            let p = Flat { it: E.iter(), f: cl, front: None };
            let _r: &dyn Show = &p;
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a field whose type normalizes to a closure type
test_verify_one_file! {
    #[test] projecting_field_normalizes_to_closure_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        pub struct Cmk<C>(pub Option<C>);
        impl<C> Mk for Cmk<C> { type Out = C; }
        fn go() {
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Hold { m: Some(Cmk(Some(cl))), h: None };
            let _r: &dyn Show = &t;
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// a field whose projection has the closure only in the argument of an inner projection
test_verify_one_file! {
    #[test] projecting_field_closure_in_inner_projection_84366 verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) -> u32; }
        impl<T> Show for T { fn show(&self) -> u32 { 0 } }
        pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        pub struct Flat<I: Iterator, U: IntoIterator, F> { pub it: I, pub f: F, pub front: Option<U::IntoIter> }
        pub trait Mk { type Out; }
        pub struct Hold<M: Mk> { pub m: Option<M>, pub h: Option<M::Out> }

        pub trait Mk2 { type Out2; }
        pub struct Ret<C>(pub Option<C>);
        impl<R, C: FnOnce(&'static u32) -> R> Mk for Ret<C> { type Out = R; }
        impl<'a> Mk2 for &'a u32 { type Out2 = &'a u32; }
        pub struct Hold2<M: Mk> where M::Out: Mk2 { pub m: Option<M>, pub h: Option<<M::Out as Mk2>::Out2> }
        fn go() {
            let cl = |v: &'static u32| -> &u32 { v };
            let t = Hold2 { m: Some(Ret(Some(cl))), h: None };
            let _r: &dyn Show = &t;
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the struct in another crate, the closure and the coercion in this one
test_verify_crates! {
    #[test] projecting_field_item_reference_two_crates_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl<T> Show for T { fn show(&self) -> u32 { 0 } }
            pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            exec static E: [u32; 1] ensures E@.len() == 1 { [3] }
            fn go() {
                let cl = |v: &'static u32| -> &u32 { v };
                let p = Peek { it: E.iter().map(cl), peeked: None };
                let _r: &dyn Show = &p;
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// the same with an item type without a reference
test_verify_crates! {
    #[test] projecting_field_item_without_region_two_crates_84366 [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Show { fn show(&self) -> u32; }
            impl<T> Show for T { fn show(&self) -> u32 { 0 } }
            pub struct Peek<I: Iterator> { pub it: I, pub peeked: Option<Option<I::Item>> }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::*;
            exec static F: [u64; 1] ensures F@.len() == 1 { [3] }
            fn go() {
                let p = Peek { it: F.iter().map(|x: &u64| *x), peeked: None };
                let _r: &dyn Show = &p;
            }
        },
    ] => Ok(())
}

// The reachability check: an instance of a verified generic function is verified code, also when
// code that Verus does not verify made the closure that is its argument
test_verify_one_file_with_options! {
    #[test] closure_of_unverified_code_passed_on_by_verified_generic_function_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        fn pass<'a, F>(f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            boxit::<'a, F>(f, o)
        }
        #[verifier::external]
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            pass::<'static, _>(cl, &*b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// Code that Verus does not verify and that calls code that it does not verify is outside the check
test_verify_one_file_with_options! {
    #[test] closure_of_unverified_code_passed_to_unchecked_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external]
        pub fn go() -> Box<dyn Show> {
            let b = Box::new(7u32);
            let cl = |v: &'static u32| -> &u32 { v };
            boxit::<'static, _>(cl, &*b)
        }
    } => Ok(())
}

// A closure with a hidden region that only verified code receives
test_verify_one_file_with_options! {
    #[test] closure_with_hidden_region_for_verified_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub struct S { pub f: u32 }
        fn first<'a, F: Fn(&'a S) -> &'a u32>(s: &'a S, f: F) -> (r: u32) requires f.requires((s,)) { *f(s) }
        pub fn go() -> u32 { let s = S { f: 5 }; first(&s, |x| &x.f) }
    } => Ok(())
}

// The check of generic bodies: a verified generic function can be instantiated by a crate that
// Verus does not build, and the reachability check does not see that instance, so the body is
// checked without instances
// A generic function that hands a closure with a hidden region to an unchecked callee
test_verify_one_file_with_options! {
    #[test] closure_in_generic_function_passed_to_unchecked_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        pub fn go<T>(b: &u32) -> Box<dyn Show> {
            let cl = |v: &'static u32| -> &u32 { v };
            boxit::<'static, _>(cl, b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// Through a chain of verified generic helpers (their summaries say which parameter reaches the unchecked callee)
test_verify_one_file_with_options! {
    #[test] closure_in_generic_function_passed_through_verified_helpers_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        fn p1<'a, F>(f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            boxit::<'a, F>(f, o)
        }
        fn p2<'a, F>(f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            p1::<'a, F>(f, o)
        }
        pub fn go<T>(b: &u32) -> Box<dyn Show> {
            let cl = |v: &'static u32| -> &u32 { v };
            p2::<'static, _>(cl, b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A callee that depends on a type parameter (a method of a trait on `T`)
test_verify_one_file_with_options! {
    #[test] closure_in_generic_function_passed_to_trait_method_of_parameter_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        pub trait Eat {
            fn eat<'a, F>(&self, f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
                where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show;
        }
        pub fn go<T: Eat>(t: &T, b: &u32) -> Box<dyn Show> {
            let cl = |v: &'static u32| -> &u32 { v };
            t.eat::<'static, _>(cl, b)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A coercion to a `dyn` type whose impl is unchecked
test_verify_one_file_with_options! {
    #[test] closure_in_generic_function_coerced_to_dyn_with_unchecked_impl_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        pub trait Run { fn run(&self) -> u32; }
        pub struct W<F>(pub F);
        impl<F> Run for W<F> { #[verifier::external_body] fn run(&self) -> u32 { 0 } }
        pub fn go<T>() -> Box<dyn Run> {
            let cl = |v: &'static u32| -> &u32 { v };
            Box::new(W(cl))
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A closure whose signature mentions a type parameter has a region in its signature in an instance that instantiates the parameter with a reference
test_verify_one_file_with_options! {
    #[test] closure_with_parameter_in_signature_passed_to_unchecked_callee_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        pub fn go<T>(x: T) { sink(|v: T| v); }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// The hidden type of an opaque type is revealed
test_verify_one_file_with_options! {
    #[test] closure_in_generic_function_behind_opaque_type_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        fn mk<T>() -> impl Fn(T) -> T { |v: T| v }
        pub fn go<T>() { sink(mk::<T>()) }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#84366")
}

// A closure that cannot have a hidden region, and a type parameter itself, passed to an unchecked callee
test_verify_one_file_with_options! {
    #[test] closure_without_hidden_region_in_generic_function_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        pub fn go<T>(x: T) { let cl = |v: u32| -> u32 { v }; sink(cl); sink(x) }
    } => Ok(())
}

// A verified helper that does not pass the closure on
test_verify_one_file_with_options! {
    #[test] closure_with_parameter_in_signature_passed_to_verified_helper_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        fn apply<F: Fn(T), T>(_f: F, _x: T) {}
        pub fn go<T>(x: T) { let cl = |_v: T| {}; apply(cl, x) }
    } => Ok(())
}

// A coercion to a `dyn` type whose impl is verified and does not pass the closure on
test_verify_one_file_with_options! {
    #[test] closure_in_generic_function_coerced_to_dyn_with_verified_impl_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        pub trait Show { fn show(&self) -> u32; }
        impl Show for &u32 { fn show(&self) -> u32 { **self } }
        #[verifier::external_body]
        fn boxit<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> Box<dyn Show + 'a>
            where F: Call<&'static u32>, F: 'a, <F as Call<&'static u32>>::Out: Show
        {
            Box::new(o)
        }
        #[verifier::external_body]
        fn sink<F>(_f: F) {}
        pub trait Run { fn run(&self); }
        pub struct W<F>(pub F);
        impl<F> Run for W<F> { fn run(&self) {} }
        pub fn go<T>() -> Box<dyn Run> { Box::new(W(|v: T| v)) }
    } => Ok(())
}

// Impl selection that needs more steps than Verus follows fails closed
test_verify_one_file_with_options! {
    #[test] selection_of_impls_too_deep_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait D {}
        impl<const N: usize> D for [u8; N] {}
        pub trait C {}
        impl C for u32 where [u8; 0]: D, [u8; 1]: D, [u8; 2]: D, [u8; 3]: D, [u8; 4]: D, [u8; 5]: D, [u8; 6]: D, [u8; 7]: D, [u8; 8]: D, [u8; 9]: D, [u8; 10]: D, [u8; 11]: D, [u8; 12]: D, [u8; 13]: D, [u8; 14]: D, [u8; 15]: D, [u8; 16]: D, [u8; 17]: D, [u8; 18]: D, [u8; 19]: D, [u8; 20]: D, [u8; 21]: D, [u8; 22]: D, [u8; 23]: D, [u8; 24]: D, [u8; 25]: D, [u8; 26]: D, [u8; 27]: D, [u8; 28]: D, [u8; 29]: D, [u8; 30]: D, [u8; 31]: D, [u8; 32]: D, [u8; 33]: D, [u8; 34]: D, [u8; 35]: D, [u8; 36]: D, [u8; 37]: D, [u8; 38]: D, [u8; 39]: D, [u8; 40]: D, [u8; 41]: D, [u8; 42]: D, [u8; 43]: D, [u8; 44]: D, [u8; 45]: D, [u8; 46]: D, [u8; 47]: D, [u8; 48]: D, [u8; 49]: D, [u8; 50]: D, [u8; 51]: D, [u8; 52]: D, [u8; 53]: D, [u8; 54]: D, [u8; 55]: D, [u8; 56]: D, [u8; 57]: D, [u8; 58]: D, [u8; 59]: D, [u8; 60]: D, [u8; 61]: D, [u8; 62]: D, [u8; 63]: D, [u8; 64]: D, [u8; 65]: D, [u8; 66]: D, [u8; 67]: D, [u8; 68]: D, [u8; 69]: D, [u8; 70]: D, [u8; 71]: D, [u8; 72]: D, [u8; 73]: D, [u8; 74]: D, [u8; 75]: D, [u8; 76]: D, [u8; 77]: D, [u8; 78]: D, [u8; 79]: D, [u8; 80]: D, [u8; 81]: D, [u8; 82]: D, [u8; 83]: D, [u8; 84]: D, [u8; 85]: D, [u8; 86]: D, [u8; 87]: D, [u8; 88]: D, [u8; 89]: D, [u8; 90]: D, [u8; 91]: D, [u8; 92]: D, [u8; 93]: D, [u8; 94]: D, [u8; 95]: D, [u8; 96]: D, [u8; 97]: D, [u8; 98]: D, [u8; 99]: D, [u8; 100]: D, [u8; 101]: D, [u8; 102]: D, [u8; 103]: D, [u8; 104]: D, [u8; 105]: D, [u8; 106]: D, [u8; 107]: D, [u8; 108]: D, [u8; 109]: D, [u8; 110]: D, [u8; 111]: D, [u8; 112]: D, [u8; 113]: D, [u8; 114]: D, [u8; 115]: D, [u8; 116]: D, [u8; 117]: D, [u8; 118]: D, [u8; 119]: D, [u8; 120]: D, [u8; 121]: D, [u8; 122]: D, [u8; 123]: D, [u8; 124]: D, [u8; 125]: D, [u8; 126]: D, [u8; 127]: D, [u8; 128]: D, [u8; 129]: D, [u8; 130]: D, [u8; 131]: D, [u8; 132]: D, [u8; 133]: D, [u8; 134]: D, [u8; 135]: D, [u8; 136]: D, [u8; 137]: D, [u8; 138]: D, [u8; 139]: D, [u8; 140]: D, [u8; 141]: D, [u8; 142]: D, [u8; 143]: D, [u8; 144]: D, [u8; 145]: D, [u8; 146]: D, [u8; 147]: D, [u8; 148]: D, [u8; 149]: D, [u8; 150]: D, [u8; 151]: D, [u8; 152]: D, [u8; 153]: D, [u8; 154]: D, [u8; 155]: D, [u8; 156]: D, [u8; 157]: D, [u8; 158]: D, [u8; 159]: D, [u8; 160]: D, [u8; 161]: D, [u8; 162]: D, [u8; 163]: D, [u8; 164]: D, [u8; 165]: D, [u8; 166]: D, [u8; 167]: D, [u8; 168]: D, [u8; 169]: D, [u8; 170]: D, [u8; 171]: D, [u8; 172]: D, [u8; 173]: D, [u8; 174]: D, [u8; 175]: D, [u8; 176]: D, [u8; 177]: D, [u8; 178]: D, [u8; 179]: D, [u8; 180]: D, [u8; 181]: D, [u8; 182]: D, [u8; 183]: D, [u8; 184]: D, [u8; 185]: D, [u8; 186]: D, [u8; 187]: D, [u8; 188]: D, [u8; 189]: D, [u8; 190]: D, [u8; 191]: D, [u8; 192]: D, [u8; 193]: D, [u8; 194]: D, [u8; 195]: D, [u8; 196]: D, [u8; 197]: D, [u8; 198]: D, [u8; 199]: D, [u8; 200]: D, [u8; 201]: D, [u8; 202]: D, [u8; 203]: D, [u8; 204]: D, [u8; 205]: D, [u8; 206]: D, [u8; 207]: D, [u8; 208]: D, [u8; 209]: D, [u8; 210]: D, [u8; 211]: D, [u8; 212]: D, [u8; 213]: D, [u8; 214]: D, [u8; 215]: D, [u8; 216]: D, [u8; 217]: D, [u8; 218]: D, [u8; 219]: D, [u8; 220]: D, [u8; 221]: D, [u8; 222]: D, [u8; 223]: D, [u8; 224]: D, [u8; 225]: D, [u8; 226]: D, [u8; 227]: D, [u8; 228]: D, [u8; 229]: D, [u8; 230]: D, [u8; 231]: D, [u8; 232]: D, [u8; 233]: D, [u8; 234]: D, [u8; 235]: D, [u8; 236]: D, [u8; 237]: D, [u8; 238]: D, [u8; 239]: D, [u8; 240]: D, [u8; 241]: D, [u8; 242]: D, [u8; 243]: D, [u8; 244]: D, [u8; 245]: D, [u8; 246]: D, [u8; 247]: D, [u8; 248]: D, [u8; 249]: D, [u8; 250]: D, [u8; 251]: D, [u8; 252]: D, [u8; 253]: D, [u8; 254]: D, [u8; 255]: D, [u8; 256]: D, [u8; 257]: D, [u8; 258]: D, [u8; 259]: D, [u8; 260]: D, [u8; 261]: D, [u8; 262]: D, [u8; 263]: D, [u8; 264]: D, [u8; 265]: D, [u8; 266]: D, [u8; 267]: D, [u8; 268]: D, [u8; 269]: D, [u8; 270]: D, [u8; 271]: D, [u8; 272]: D, [u8; 273]: D, [u8; 274]: D, [u8; 275]: D, [u8; 276]: D, [u8; 277]: D, [u8; 278]: D, [u8; 279]: D, [u8; 280]: D, [u8; 281]: D, [u8; 282]: D, [u8; 283]: D, [u8; 284]: D, [u8; 285]: D, [u8; 286]: D, [u8; 287]: D, [u8; 288]: D, [u8; 289]: D, [u8; 290]: D, [u8; 291]: D, [u8; 292]: D, [u8; 293]: D, [u8; 294]: D, [u8; 295]: D, [u8; 296]: D, [u8; 297]: D, [u8; 298]: D, [u8; 299]: D, [u8; 300]: D, [u8; 301]: D, [u8; 302]: D, [u8; 303]: D, [u8; 304]: D, [u8; 305]: D, [u8; 306]: D, [u8; 307]: D, [u8; 308]: D, [u8; 309]: D, [u8; 310]: D, [u8; 311]: D, [u8; 312]: D, [u8; 313]: D, [u8; 314]: D, [u8; 315]: D, [u8; 316]: D, [u8; 317]: D, [u8; 318]: D, [u8; 319]: D, [u8; 320]: D, [u8; 321]: D, [u8; 322]: D, [u8; 323]: D, [u8; 324]: D, [u8; 325]: D, [u8; 326]: D, [u8; 327]: D, [u8; 328]: D, [u8; 329]: D, [u8; 330]: D, [u8; 331]: D, [u8; 332]: D, [u8; 333]: D, [u8; 334]: D, [u8; 335]: D, [u8; 336]: D, [u8; 337]: D, [u8; 338]: D, [u8; 339]: D, [u8; 340]: D, [u8; 341]: D, [u8; 342]: D, [u8; 343]: D, [u8; 344]: D, [u8; 345]: D, [u8; 346]: D, [u8; 347]: D, [u8; 348]: D, [u8; 349]: D, [u8; 350]: D, [u8; 351]: D, [u8; 352]: D, [u8; 353]: D, [u8; 354]: D, [u8; 355]: D, [u8; 356]: D, [u8; 357]: D, [u8; 358]: D, [u8; 359]: D, [u8; 360]: D, [u8; 361]: D, [u8; 362]: D, [u8; 363]: D, [u8; 364]: D, [u8; 365]: D, [u8; 366]: D, [u8; 367]: D, [u8; 368]: D, [u8; 369]: D, [u8; 370]: D, [u8; 371]: D, [u8; 372]: D, [u8; 373]: D, [u8; 374]: D, [u8; 375]: D, [u8; 376]: D, [u8; 377]: D, [u8; 378]: D, [u8; 379]: D, [u8; 380]: D, [u8; 381]: D, [u8; 382]: D, [u8; 383]: D, [u8; 384]: D, [u8; 385]: D, [u8; 386]: D, [u8; 387]: D, [u8; 388]: D, [u8; 389]: D, [u8; 390]: D, [u8; 391]: D, [u8; 392]: D, [u8; 393]: D, [u8; 394]: D, [u8; 395]: D, [u8; 396]: D, [u8; 397]: D, [u8; 398]: D, [u8; 399]: D, [u8; 400]: D, [u8; 401]: D, [u8; 402]: D, [u8; 403]: D, [u8; 404]: D, [u8; 405]: D, [u8; 406]: D, [u8; 407]: D, [u8; 408]: D, [u8; 409]: D, [u8; 410]: D, [u8; 411]: D, [u8; 412]: D, [u8; 413]: D, [u8; 414]: D, [u8; 415]: D, [u8; 416]: D, [u8; 417]: D, [u8; 418]: D, [u8; 419]: D, [u8; 420]: D, [u8; 421]: D, [u8; 422]: D, [u8; 423]: D, [u8; 424]: D, [u8; 425]: D, [u8; 426]: D, [u8; 427]: D, [u8; 428]: D, [u8; 429]: D, [u8; 430]: D, [u8; 431]: D, [u8; 432]: D, [u8; 433]: D, [u8; 434]: D, [u8; 435]: D, [u8; 436]: D, [u8; 437]: D, [u8; 438]: D, [u8; 439]: D, [u8; 440]: D, [u8; 441]: D, [u8; 442]: D, [u8; 443]: D, [u8; 444]: D, [u8; 445]: D, [u8; 446]: D, [u8; 447]: D, [u8; 448]: D, [u8; 449]: D, [u8; 450]: D, [u8; 451]: D, [u8; 452]: D, [u8; 453]: D, [u8; 454]: D, [u8; 455]: D, [u8; 456]: D, [u8; 457]: D, [u8; 458]: D, [u8; 459]: D, [u8; 460]: D, [u8; 461]: D, [u8; 462]: D, [u8; 463]: D, [u8; 464]: D, [u8; 465]: D, [u8; 466]: D, [u8; 467]: D, [u8; 468]: D, [u8; 469]: D, [u8; 470]: D, [u8; 471]: D, [u8; 472]: D, [u8; 473]: D, [u8; 474]: D, [u8; 475]: D, [u8; 476]: D, [u8; 477]: D, [u8; 478]: D, [u8; 479]: D, [u8; 480]: D, [u8; 481]: D, [u8; 482]: D, [u8; 483]: D, [u8; 484]: D, [u8; 485]: D, [u8; 486]: D, [u8; 487]: D, [u8; 488]: D, [u8; 489]: D, [u8; 490]: D, [u8; 491]: D, [u8; 492]: D, [u8; 493]: D, [u8; 494]: D, [u8; 495]: D, [u8; 496]: D, [u8; 497]: D, [u8; 498]: D, [u8; 499]: D, [u8; 500]: D, [u8; 501]: D, [u8; 502]: D, [u8; 503]: D, [u8; 504]: D, [u8; 505]: D, [u8; 506]: D, [u8; 507]: D, [u8; 508]: D, [u8; 509]: D, [u8; 510]: D, [u8; 511]: D, [u8; 512]: D, [u8; 513]: D, [u8; 514]: D, [u8; 515]: D, [u8; 516]: D, [u8; 517]: D, [u8; 518]: D, [u8; 519]: D, [u8; 520]: D, [u8; 521]: D, [u8; 522]: D, [u8; 523]: D, [u8; 524]: D, [u8; 525]: D, [u8; 526]: D, [u8; 527]: D, [u8; 528]: D, [u8; 529]: D, [u8; 530]: D, [u8; 531]: D, [u8; 532]: D, [u8; 533]: D, [u8; 534]: D, [u8; 535]: D, [u8; 536]: D, [u8; 537]: D, [u8; 538]: D, [u8; 539]: D, [u8; 540]: D, [u8; 541]: D, [u8; 542]: D, [u8; 543]: D, [u8; 544]: D, [u8; 545]: D, [u8; 546]: D, [u8; 547]: D, [u8; 548]: D, [u8; 549]: D, [u8; 550]: D, [u8; 551]: D, [u8; 552]: D, [u8; 553]: D, [u8; 554]: D, [u8; 555]: D, [u8; 556]: D, [u8; 557]: D, [u8; 558]: D, [u8; 559]: D, [u8; 560]: D, [u8; 561]: D, [u8; 562]: D, [u8; 563]: D, [u8; 564]: D, [u8; 565]: D, [u8; 566]: D, [u8; 567]: D, [u8; 568]: D, [u8; 569]: D, [u8; 570]: D, [u8; 571]: D, [u8; 572]: D, [u8; 573]: D, [u8; 574]: D, [u8; 575]: D, [u8; 576]: D, [u8; 577]: D, [u8; 578]: D, [u8; 579]: D, [u8; 580]: D, [u8; 581]: D, [u8; 582]: D, [u8; 583]: D, [u8; 584]: D, [u8; 585]: D, [u8; 586]: D, [u8; 587]: D, [u8; 588]: D, [u8; 589]: D, [u8; 590]: D, [u8; 591]: D, [u8; 592]: D, [u8; 593]: D, [u8; 594]: D, [u8; 595]: D, [u8; 596]: D, [u8; 597]: D, [u8; 598]: D, [u8; 599]: D, [u8; 600]: D, [u8; 601]: D, [u8; 602]: D, [u8; 603]: D, [u8; 604]: D, [u8; 605]: D, [u8; 606]: D, [u8; 607]: D, [u8; 608]: D, [u8; 609]: D, [u8; 610]: D, [u8; 611]: D, [u8; 612]: D, [u8; 613]: D, [u8; 614]: D, [u8; 615]: D, [u8; 616]: D, [u8; 617]: D, [u8; 618]: D, [u8; 619]: D, [u8; 620]: D, [u8; 621]: D, [u8; 622]: D, [u8; 623]: D, [u8; 624]: D, [u8; 625]: D, [u8; 626]: D, [u8; 627]: D, [u8; 628]: D, [u8; 629]: D, [u8; 630]: D, [u8; 631]: D, [u8; 632]: D, [u8; 633]: D, [u8; 634]: D, [u8; 635]: D, [u8; 636]: D, [u8; 637]: D, [u8; 638]: D, [u8; 639]: D, [u8; 640]: D, [u8; 641]: D, [u8; 642]: D, [u8; 643]: D, [u8; 644]: D, [u8; 645]: D, [u8; 646]: D, [u8; 647]: D, [u8; 648]: D, [u8; 649]: D, [u8; 650]: D, [u8; 651]: D, [u8; 652]: D, [u8; 653]: D, [u8; 654]: D, [u8; 655]: D, [u8; 656]: D, [u8; 657]: D, [u8; 658]: D, [u8; 659]: D, [u8; 660]: D, [u8; 661]: D, [u8; 662]: D, [u8; 663]: D, [u8; 664]: D, [u8; 665]: D, [u8; 666]: D, [u8; 667]: D, [u8; 668]: D, [u8; 669]: D, [u8; 670]: D, [u8; 671]: D, [u8; 672]: D, [u8; 673]: D, [u8; 674]: D, [u8; 675]: D, [u8; 676]: D, [u8; 677]: D, [u8; 678]: D, [u8; 679]: D, [u8; 680]: D, [u8; 681]: D, [u8; 682]: D, [u8; 683]: D, [u8; 684]: D, [u8; 685]: D, [u8; 686]: D, [u8; 687]: D, [u8; 688]: D, [u8; 689]: D, [u8; 690]: D, [u8; 691]: D, [u8; 692]: D, [u8; 693]: D, [u8; 694]: D, [u8; 695]: D, [u8; 696]: D, [u8; 697]: D, [u8; 698]: D, [u8; 699]: D, [u8; 700]: D, [u8; 701]: D, [u8; 702]: D, [u8; 703]: D, [u8; 704]: D, [u8; 705]: D, [u8; 706]: D, [u8; 707]: D, [u8; 708]: D, [u8; 709]: D, [u8; 710]: D, [u8; 711]: D, [u8; 712]: D, [u8; 713]: D, [u8; 714]: D, [u8; 715]: D, [u8; 716]: D, [u8; 717]: D, [u8; 718]: D, [u8; 719]: D, [u8; 720]: D, [u8; 721]: D, [u8; 722]: D, [u8; 723]: D, [u8; 724]: D, [u8; 725]: D, [u8; 726]: D, [u8; 727]: D, [u8; 728]: D, [u8; 729]: D, [u8; 730]: D, [u8; 731]: D, [u8; 732]: D, [u8; 733]: D, [u8; 734]: D, [u8; 735]: D, [u8; 736]: D, [u8; 737]: D, [u8; 738]: D, [u8; 739]: D, [u8; 740]: D, [u8; 741]: D, [u8; 742]: D, [u8; 743]: D, [u8; 744]: D, [u8; 745]: D, [u8; 746]: D, [u8; 747]: D, [u8; 748]: D, [u8; 749]: D, [u8; 750]: D, [u8; 751]: D, [u8; 752]: D, [u8; 753]: D, [u8; 754]: D, [u8; 755]: D, [u8; 756]: D, [u8; 757]: D, [u8; 758]: D, [u8; 759]: D, [u8; 760]: D, [u8; 761]: D, [u8; 762]: D, [u8; 763]: D, [u8; 764]: D, [u8; 765]: D, [u8; 766]: D, [u8; 767]: D, [u8; 768]: D, [u8; 769]: D, [u8; 770]: D, [u8; 771]: D, [u8; 772]: D, [u8; 773]: D, [u8; 774]: D, [u8; 775]: D, [u8; 776]: D, [u8; 777]: D, [u8; 778]: D, [u8; 779]: D, [u8; 780]: D, [u8; 781]: D, [u8; 782]: D, [u8; 783]: D, [u8; 784]: D, [u8; 785]: D, [u8; 786]: D, [u8; 787]: D, [u8; 788]: D, [u8; 789]: D, [u8; 790]: D, [u8; 791]: D, [u8; 792]: D, [u8; 793]: D, [u8; 794]: D, [u8; 795]: D, [u8; 796]: D, [u8; 797]: D, [u8; 798]: D, [u8; 799]: D, [u8; 800]: D, [u8; 801]: D, [u8; 802]: D, [u8; 803]: D, [u8; 804]: D, [u8; 805]: D, [u8; 806]: D, [u8; 807]: D, [u8; 808]: D, [u8; 809]: D, [u8; 810]: D, [u8; 811]: D, [u8; 812]: D, [u8; 813]: D, [u8; 814]: D, [u8; 815]: D, [u8; 816]: D, [u8; 817]: D, [u8; 818]: D, [u8; 819]: D, [u8; 820]: D, [u8; 821]: D, [u8; 822]: D, [u8; 823]: D, [u8; 824]: D, [u8; 825]: D, [u8; 826]: D, [u8; 827]: D, [u8; 828]: D, [u8; 829]: D, [u8; 830]: D, [u8; 831]: D, [u8; 832]: D, [u8; 833]: D, [u8; 834]: D, [u8; 835]: D, [u8; 836]: D, [u8; 837]: D, [u8; 838]: D, [u8; 839]: D, [u8; 840]: D, [u8; 841]: D, [u8; 842]: D, [u8; 843]: D, [u8; 844]: D, [u8; 845]: D, [u8; 846]: D, [u8; 847]: D, [u8; 848]: D, [u8; 849]: D, [u8; 850]: D, [u8; 851]: D, [u8; 852]: D, [u8; 853]: D, [u8; 854]: D, [u8; 855]: D, [u8; 856]: D, [u8; 857]: D, [u8; 858]: D, [u8; 859]: D, [u8; 860]: D, [u8; 861]: D, [u8; 862]: D, [u8; 863]: D, [u8; 864]: D, [u8; 865]: D, [u8; 866]: D, [u8; 867]: D, [u8; 868]: D, [u8; 869]: D, [u8; 870]: D, [u8; 871]: D, [u8; 872]: D, [u8; 873]: D, [u8; 874]: D, [u8; 875]: D, [u8; 876]: D, [u8; 877]: D, [u8; 878]: D, [u8; 879]: D, [u8; 880]: D, [u8; 881]: D, [u8; 882]: D, [u8; 883]: D, [u8; 884]: D, [u8; 885]: D, [u8; 886]: D, [u8; 887]: D, [u8; 888]: D, [u8; 889]: D, [u8; 890]: D, [u8; 891]: D, [u8; 892]: D, [u8; 893]: D, [u8; 894]: D, [u8; 895]: D, [u8; 896]: D, [u8; 897]: D, [u8; 898]: D, [u8; 899]: D, [u8; 900]: D, [u8; 901]: D, [u8; 902]: D, [u8; 903]: D, [u8; 904]: D, [u8; 905]: D, [u8; 906]: D, [u8; 907]: D, [u8; 908]: D, [u8; 909]: D, [u8; 910]: D, [u8; 911]: D, [u8; 912]: D, [u8; 913]: D, [u8; 914]: D, [u8; 915]: D, [u8; 916]: D, [u8; 917]: D, [u8; 918]: D, [u8; 919]: D, [u8; 920]: D, [u8; 921]: D, [u8; 922]: D, [u8; 923]: D, [u8; 924]: D, [u8; 925]: D, [u8; 926]: D, [u8; 927]: D, [u8; 928]: D, [u8; 929]: D, [u8; 930]: D, [u8; 931]: D, [u8; 932]: D, [u8; 933]: D, [u8; 934]: D, [u8; 935]: D, [u8; 936]: D, [u8; 937]: D, [u8; 938]: D, [u8; 939]: D, [u8; 940]: D, [u8; 941]: D, [u8; 942]: D, [u8; 943]: D, [u8; 944]: D, [u8; 945]: D, [u8; 946]: D, [u8; 947]: D, [u8; 948]: D, [u8; 949]: D, [u8; 950]: D, [u8; 951]: D, [u8; 952]: D, [u8; 953]: D, [u8; 954]: D, [u8; 955]: D, [u8; 956]: D, [u8; 957]: D, [u8; 958]: D, [u8; 959]: D, [u8; 960]: D, [u8; 961]: D, [u8; 962]: D, [u8; 963]: D, [u8; 964]: D, [u8; 965]: D, [u8; 966]: D, [u8; 967]: D, [u8; 968]: D, [u8; 969]: D, [u8; 970]: D, [u8; 971]: D, [u8; 972]: D, [u8; 973]: D, [u8; 974]: D, [u8; 975]: D, [u8; 976]: D, [u8; 977]: D, [u8; 978]: D, [u8; 979]: D, [u8; 980]: D, [u8; 981]: D, [u8; 982]: D, [u8; 983]: D, [u8; 984]: D, [u8; 985]: D, [u8; 986]: D, [u8; 987]: D, [u8; 988]: D, [u8; 989]: D, [u8; 990]: D, [u8; 991]: D, [u8; 992]: D, [u8; 993]: D, [u8; 994]: D, [u8; 995]: D, [u8; 996]: D, [u8; 997]: D, [u8; 998]: D, [u8; 999]: D, [u8; 1000]: D, [u8; 1001]: D, [u8; 1002]: D, [u8; 1003]: D, [u8; 1004]: D, [u8; 1005]: D, [u8; 1006]: D, [u8; 1007]: D, [u8; 1008]: D, [u8; 1009]: D, [u8; 1010]: D, [u8; 1011]: D, [u8; 1012]: D, [u8; 1013]: D, [u8; 1014]: D, [u8; 1015]: D, [u8; 1016]: D, [u8; 1017]: D, [u8; 1018]: D, [u8; 1019]: D, [u8; 1020]: D, [u8; 1021]: D, [u8; 1022]: D, [u8; 1023]: D, [u8; 1024]: D, [u8; 1025]: D, [u8; 1026]: D, [u8; 1027]: D, [u8; 1028]: D, [u8; 1029]: D {}
        fn need<X: C>(_x: X) {}
        pub fn go() { need(1u32) }
    } => Err(err) => assert_vir_error_msg(err, "the selection is too deep")
}

// A bound that a body needs for a projection of a type parameter, and that rustc proves from the
// components of the parameter, is left to the instantiations of a function that no other crate
// can run (rust-lang/rust#84366)
test_verify_one_file_with_options! {
    #[test] opaque_result_of_projection_for_private_function_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type P; fn make(&mut self) -> Self::P; }
        pub trait Ptr { fn put(&self); }
        impl Ptr for u32 { fn put(&self) {} }
        impl<F: FnMut() -> R, R> Make for F {
            type P = R;
            #[verifier::external_body]
            fn make(&mut self) -> R { self() }
        }
        fn gen_opaque<T: Make>(t: &mut T) -> impl Ptr where T::P: Ptr { t.make() }
        // a verified generic caller of a private function leaves the obligation to its callers
        fn via<U: Make>(u: &mut U) -> impl Ptr where U::P: Ptr { gen_opaque(u) }
        pub fn go() {
            let mut c = || 5u32;
            let p = gen_opaque(&mut c);
            p.put();
            let mut d = || 6u32;
            let q = via(&mut d);
            q.put();
        }
    } => Ok(())
}

// A function that other crates can run cannot leave the bound to its callers
test_verify_one_file_with_options! {
    #[test] opaque_result_of_projection_for_public_function_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type P; fn make(&mut self) -> Self::P; }
        pub trait Ptr { fn put(&self); }
        pub fn gen_opaque<T: Make>(t: &mut T) -> impl Ptr where T::P: Ptr { t.make() }
    } => Err(err) => assert_vir_error_msg(err, "can run this function")
}

// An instantiation with a closure that has a hidden region is rejected where it is made
test_verify_one_file_with_options! {
    #[test] opaque_result_of_projection_instantiated_with_hidden_region_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type P; fn make(&mut self) -> Self::P; }
        pub trait Ptr { fn put(&self); }
        impl Ptr for &u32 { fn put(&self) {} }
        impl<F: FnMut() -> R, R> Make for F {
            type P = R;
            #[verifier::external_body]
            fn make(&mut self) -> R { self() }
        }
        fn gen_opaque<T: Make>(t: &mut T) -> impl Ptr where T::P: Ptr { t.make() }
        pub fn go() {
            let x = 5u32;
            let mut c = || &x;
            let p = gen_opaque(&mut c);
            p.put();
        }
    } => Err(err) => assert_any_vir_error_msg(err, "leaves to its instantiations")
}

// The same through a generic caller that is instantiated with the closure
test_verify_one_file_with_options! {
    #[test] opaque_result_of_projection_instantiated_through_generic_caller_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type P; fn make(&mut self) -> Self::P; }
        pub trait Ptr { fn put(&self); }
        impl Ptr for &u32 { fn put(&self) {} }
        impl<F: FnMut() -> R, R> Make for F {
            type P = R;
            #[verifier::external_body]
            fn make(&mut self) -> R { self() }
        }
        fn gen_opaque<T: Make>(t: &mut T) -> impl Ptr where T::P: Ptr { t.make() }
        fn via<U: Make>(u: &mut U) -> impl Ptr where U::P: Ptr { gen_opaque(u) }
        pub fn go() {
            let x = 5u32;
            let mut c = || &x;
            let p = via(&mut c);
            p.put();
        }
    } => Err(err) => assert_any_vir_error_msg(err, "leaves to its instantiations")
}

// A public generic caller of such a function would pass an unseen type on
test_verify_one_file_with_options! {
    #[test] opaque_result_of_projection_passed_on_by_public_function_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type P; fn make(&mut self) -> Self::P; }
        pub trait Ptr { fn put(&self); }
        fn gen_opaque<T: Make>(t: &mut T) -> impl Ptr where T::P: Ptr { t.make() }
        pub fn via<U: Make>(u: &mut U) where U::P: Ptr { let p = gen_opaque(u); p.put(); }
    } => Err(err) => assert_vir_error_msg(err, "must be private")
}

// A bound of a callee's clause on a projection (`k02_call_bound`)
test_verify_one_file_with_options! {
    #[test] callee_clause_on_projection_for_private_function_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Call<X> { type Out; }
        impl<F: Fn(X) -> R, X, R> Call<X> for F { type Out = R; }
        fn ident<'a, T: 'a>(t: T) -> T { t }
        fn use_it<'a, F>(_f: F, o: <F as Call<&'static u32>>::Out) -> <F as Call<&'static u32>>::Out
            where F: Call<&'static u32>, F: 'a
        { ident::<'a, _>(o) }
        pub fn go() -> u32 { let r = use_it(|v: &u32| *v, 3u32); r }
    } => Ok(())
}

// A public generic function that Verus does not verify cannot pass its parameter on to such a function
test_verify_one_file_with_options! {
    #[test] opaque_result_of_projection_passed_on_by_unverified_public_function_84366 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        pub trait Make { type P; fn make(&mut self) -> Self::P; }
        pub trait Ptr { fn put(&self); }
        fn gen_opaque<T: Make>(t: &mut T) -> impl Ptr where T::P: Ptr { t.make() }
        #[verifier::external_body]
        pub fn via<U: Make>(u: &mut U) where U::P: Ptr { let p = gen_opaque(u); p.put(); }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not verify and which a crate")
}

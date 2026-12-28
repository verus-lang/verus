#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] dyn_self_quantifier_ensures verus_code! {
        trait T {
            spec fn f(&self) -> int;
            proof fn all_same(tracked &self)
                ensures forall|b: &Self| #[trigger] b.f() == self.f();
        }
        proof fn test(tracked d: &dyn T) { d.all_same(); }
    } => Err(err) => assert_vir_error_msg(err, "uses Self outside of the receiver")
}

test_verify_one_file! {
    #[test] dyn_self_quantifier_requires verus_code! {
        trait T {
            spec fn f(&self) -> int;
            proof fn bogus(tracked &self)
                requires exists|b: &Self| #[trigger] b.f() == 2;
        }
        proof fn test(tracked d: &dyn T) { d.bogus(); }
    } => Err(err) => assert_vir_error_msg(err, "uses Self outside of the receiver")
}

test_verify_one_file! {
    #[test] dyn_self_quantifier_helper verus_code! {
        spec fn equal<A: ?Sized>(a: &A, b: &A) -> bool { a == b }
        spec fn all_same<A: ?Sized>(a: &A) -> bool {
            forall|b: &A| #[trigger] equal(b, a)
        }
        trait T {
            proof fn all_same(tracked &self) ensures all_same(self);
        }
        proof fn test(tracked d: &dyn T) { d.all_same(); }
    } => Err(err) => assert_vir_error_msg(err, "uses Self outside of the receiver")
}

test_verify_one_file! {
    #[test] dyn_self_quantifier_nested verus_code! {
        use vstd::prelude::*;
        trait T {
            proof fn property(tracked &self)
                ensures forall|s: Seq<&Self>| #[trigger] s.len() >= 0;
        }
        proof fn test(tracked d: &dyn T) { d.property(); }
    } => Err(err) => assert_vir_error_msg(err, "uses Self outside of the receiver")
}

test_verify_one_file! {
    #[test] dyn_self_quantifier_mask verus_code! {
        use vstd::prelude::*;
        trait T {
            spec fn f(&self) -> int;
            proof fn work(tracked &self)
                opens_invariants if exists|b: &Self| #[trigger] b.f() == 2 {
                    ISet::<int>::empty()
                } else {
                    ISet::<int>::full()
                };
        }
        proof fn test(tracked d: &dyn T) { d.work(); }
    } => Err(err) => assert_vir_error_msg(err, "uses Self outside of the receiver")
}

test_verify_one_file! {
    #[test] dyn_self_quantifier_unwind verus_code! {
        trait T {
            spec fn f(&self) -> int;
            fn work(&self)
                opens_invariants none
                no_unwind when exists|b: &Self| #[trigger] b.f() == 2;
        }
        fn test(d: &dyn T) { d.work(); }
    } => Err(err) => assert_vir_error_msg(err, "uses Self outside of the receiver")
}

test_verify_one_file! {
    #[test] test_dyn verus_code! {
        use std::rc::Rc;
        use std::sync::Arc;
        use vstd::prelude::*;
        trait T {
            spec fn b(&self) -> u8 { 5 }
            fn f(&self) -> (r: u8) ensures r <= self.b();
        }
        impl T for u8 {
            spec fn b(&self) -> u8 { *self }
            fn f(&self) -> (r: u8) { *self / 2 }
        }
        impl T for u16 {
            spec fn b(&self) -> u8 { (*self / 256) as u8 }
            fn f(&self) -> (r: u8) { (*self / 512) as u8 }
        }
        impl T for u32 {
            fn f(&self) -> (r: u8) { 4 }
        }
        fn test_coerce_ref() {
            let u: u8 = 7;
            let d: &dyn T = &u; // ToDyn coercion
            let r = d.f();
            assert(d.b() == 7);
            assert(r <= 10);
        }

        fn test_coerce_box() {
            let x: u32 = 9;
            let d: Box<dyn T> = Box::new(x); // ToDyn coercion
            let r = d.f();
            assert(d.b() == 5);
            assert(r <= 10);

            let y: u16 = 8;
            let d: Box<dyn T> = Box::new(y); // ToDyn coercion
            let r = d.f();
            assert(d.b() == 5); // FAILS
        }

        fn test_coerce_rc() {
            let x: u32 = 9;
            let d: Rc<dyn T> = Rc::new(x); // ToDyn coercion
            let r = d.f();
            assert(d.b() == 5);
            assert(r <= 10);

            let y: u16 = 8;
            let d: Rc<dyn T> = Rc::new(y); // ToDyn coercion
            let r = d.f();
            assert(d.b() == 5); // FAILS
        }

        fn test_coerce_arc() {
            let x: u32 = 9;
            let d: Arc<dyn T> = Arc::new(x); // ToDyn coercion
            let r = d.f();
            assert(d.b() == 5);
            assert(r <= 10);

            let y: u16 = 8;
            let d: Arc<dyn T> = Arc::new(y); // ToDyn coercion
            let r = d.f();
            assert(d.b() == 5); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] test_dyn_ext verus_code! {
        #[verifier::external]
        trait T {
            fn f(&self) -> u8;
        }

        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(TSpec via TSpecImpl)]
        trait ExT {
            type ExternalTraitSpecificationFor: T;

            spec fn b(&self) -> u8;
            fn f(&self) -> (r: u8) ensures r <= self.b();
        }

        impl T for u8 {
            fn f(&self) -> (r: u8) { *self / 2 }
        }

        impl TSpecImpl for u8 {
            spec fn b(&self) -> u8 { *self }
        }

        fn test() {
            let u: u8 = 7;
            let d: &dyn T = &u; // ToDyn coercion
            assert(d.b() == 7);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dyn_ext_self_sized_added verus_code! {
        use vstd::layout::size_of;

        #[verifier::external]
        trait T {
            fn f(&self) -> usize;
        }

        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(TSpec via TSpecImpl)]
        trait ExT {
            type ExternalTraitSpecificationFor: T;

            spec fn b(&self) -> usize;
            // T::f has no `Self: Sized`, so Rust calls it through `dyn T`, with Self = dyn T
            fn f(&self) -> (r: usize)
                where Self: Sized
                ensures r == self.b(), r == size_of::<Self>();
        }

        struct A(u8);
        struct B(u16);
        global layout A is size == 1, align == 1;
        global layout B is size == 2, align == 2;

        impl T for A {
            fn f(&self) -> (r: usize) { 1 }
        }
        impl TSpecImpl for A {
            spec fn b(&self) -> usize { 1 }
        }
        impl T for B {
            fn f(&self) -> (r: usize) { 2 }
        }
        impl TSpecImpl for B {
            spec fn b(&self) -> usize { 2 }
        }

        fn test() {
            let a = A(0);
            let b = B(0);
            let da: &dyn T = &a;
            let db: &dyn T = &b;
            let x = da.f(); // x == 1 == size_of::<dyn T>()
            let y = db.f(); // y == 2 == size_of::<dyn T>()
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "has a `Self: Sized` bound that the external trait's method lacks")
}

test_verify_one_file_with_options! {
    #[test] test_dyn_ext_self_sized_added_by_value ["no-auto-import-verus_builtin"] =>
    FEATURE_PRELUDE.to_string() + code_str! {
        #![feature(unsized_fn_params)]
        use vstd::layout::size_of;
        use vstd::prelude::*;

        verus! {
        #[verifier::external]
        trait T {
            fn f(self) -> usize;
        }

        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(TSpec via TSpecImpl)]
        trait ExT {
            type ExternalTraitSpecificationFor: T;

            spec fn b(&self) -> usize;
            // under unsized_fn_params, Rust calls T::f by value with Self = dyn T
            fn f(self) -> (r: usize)
                where Self: Sized
                ensures r == self.b(), r == size_of::<Self>();
        }

        struct A(u8);
        struct B(u16);
        global layout A is size == 1, align == 1;
        global layout B is size == 2, align == 2;

        impl T for A {
            fn f(self) -> (r: usize) { 1 }
        }
        impl TSpecImpl for A {
            spec fn b(&self) -> usize { 1 }
        }
        impl T for B {
            fn f(self) -> (r: usize) { 2 }
        }
        impl TSpecImpl for B {
            spec fn b(&self) -> usize { 2 }
        }

        fn test() {
            let da: Box<dyn T> = Box::new(A(0));
            let db: Box<dyn T> = Box::new(B(0));
            let x = (*da).f(); // x == 1 == size_of::<dyn T>()
            let y = (*db).f(); // y == 2 == size_of::<dyn T>()
            assert(false);
        }
        } // verus!
    } => Err(err) => assert_vir_error_msg(err, "has a `Self: Sized` bound that the external trait's method lacks")
}

test_verify_one_file! {
    #[test] test_dyn_ext_self_sized_matching verus_code! {
        use vstd::layout::size_of;

        #[verifier::external]
        trait T {
            fn f(&self) -> usize;
            fn g(&self) -> usize where Self: Sized;
            fn h(self) -> usize where Self: Sized;
            fn c(&self) -> usize where Self: Copy;
        }

        // Rust never calls g, h or c with Self = dyn T, as each requires Self: Sized
        // (c through Copy's supertraits), so they may state it and use Self in their specifications
        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(TSpec via TSpecImpl)]
        trait ExT {
            type ExternalTraitSpecificationFor: T;

            spec fn b(&self) -> usize;
            fn f(&self) -> (r: usize) ensures r == self.b();
            fn g(&self) -> (r: usize) where Self: Sized ensures r == size_of::<Self>();
            fn h(self) -> (r: usize) where Self: Sized ensures r == size_of::<Self>();
            fn c(&self) -> (r: usize) where Self: Copy + Sized ensures r == size_of::<Self>();
        }

        #[derive(Clone, Copy)]
        struct A(u8);
        global layout A is size == 1, align == 1;

        impl T for A {
            fn f(&self) -> (r: usize) { 1 }
            fn g(&self) -> (r: usize) { 1 }
            fn h(self) -> (r: usize) { 1 }
            fn c(&self) -> (r: usize) { 1 }
        }
        impl TSpecImpl for A {
            spec fn b(&self) -> usize { 1 }
        }

        fn test() {
            let a = A(0);
            let d: &dyn T = &a;
            let x = d.f();
            let (g, c, h) = (a.g(), a.c(), a.h());
            assert(x == 1 && g == 1 && c == 1 && h == 1);
        }

        fn test_fails() {
            let a = A(0);
            let d: &dyn T = &a;
            let x = d.f();
            assert(x == 2); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_ext_self_sized_not_dyn_compatible code! {
        // Not dyn-compatible (min_value has no receiver), so Rust has no `dyn Bounded` type
        pub trait Bounded {
            fn min_value() -> Self;
        }

        verus! {
        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(BoundedSpec via BoundedSpecImpl)]
        pub trait ExBounded {
            type ExternalTraitSpecificationFor: Bounded;

            spec fn spec_min() -> Self where Self: Sized;

            // The specification needs `Self: Sized` to type-check
            fn min_value() -> (r: Self)
                where Self: Sized
                ensures r == Self::spec_min();
        }

        impl Bounded for u8 {
            fn min_value() -> (r: u8) { 0 }
        }

        impl BoundedSpecImpl for u8 {
            open spec fn spec_min() -> u8 { 0 }
        }

        fn test() {
            let x = <u8 as Bounded>::min_value();
            assert(x == 0);
            assert(x == 1); // FAILS
        }
        } // verus!
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] test_dyn_ext_by_value_unsized_self ["no-auto-import-verus_builtin"] =>
    FEATURE_PRELUDE.to_string() + code_str! {
        #![feature(unsized_fn_params)]
        use vstd::prelude::*;

        verus! {
        #[verifier::external]
        trait T {
            fn f(self) -> u8;
        }

        // Without `Self: Sized`, the specification is checked for dyn T
        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(TSpec via TSpecImpl)]
        trait ExT {
            type ExternalTraitSpecificationFor: T;

            spec fn b(&self) -> u8;
            fn f(self) -> (r: u8) ensures r == self.b();
        }

        struct A;
        struct B;

        impl T for A {
            fn f(self) -> (r: u8) { 1 }
        }
        impl TSpecImpl for A {
            spec fn b(&self) -> u8 { 1 }
        }
        impl T for B {
            fn f(self) -> (r: u8) { 2 }
        }
        impl TSpecImpl for B {
            spec fn b(&self) -> u8 { 2 }
        }

        fn test() {
            let da: Box<dyn T> = Box::new(A);
            let db: Box<dyn T> = Box::new(B);
            let x = (*da).f();
            let y = (*db).f();
            assert(x == 1 && y == 2);
        }

        fn test_fails() {
            let da: Box<dyn T> = Box::new(A);
            let x = (*da).f();
            assert(x == 2); // FAILS
        }
        } // verus!
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] test_dyn_ext_by_value_self_outside_receiver ["no-auto-import-verus_builtin"] =>
    FEATURE_PRELUDE.to_string() + code_str! {
        #![feature(unsized_fn_params)]
        use vstd::prelude::*;

        verus! {
        #[verifier::external]
        trait T {
            fn f(self) -> u8;
        }

        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(TSpec via TSpecImpl)]
        trait ExT {
            type ExternalTraitSpecificationFor: T;

            spec fn k() -> u8;
            fn f(self) -> (r: u8) ensures r == Self::k();
        }

        struct A;
        struct B;

        impl T for A {
            fn f(self) -> (r: u8) { 1 }
        }
        impl TSpecImpl for A {
            spec fn k() -> u8 { 1 }
        }
        impl T for B {
            fn f(self) -> (r: u8) { 2 }
        }
        impl TSpecImpl for B {
            spec fn k() -> u8 { 2 }
        }

        fn test(da: Box<dyn T>, db: Box<dyn T>) {
            let x = (*da).f();
            let y = (*db).f();
            assert(x == y);
        }
        } // verus!
    } => Err(err) => assert_vir_error_msg(err, "uses Self outside of the receiver")
}

test_verify_one_file! {
    #[test] explicit_dyn_coercion_lowered_to_identity verus_code! {
        trait T {
            fn f(&self);
        }

        impl T for u8 {
            fn f(&self) {}
        }

        fn test(value: &u8) {
            let value: &dyn T = value as _;
            value.f();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dyn_generic verus_code! {
        use vstd::prelude::*;

        trait T0 {
        }

        trait T4 {
            fn f(&self);
        }

        fn g0<A: T0 + ?Sized>() {
        }

        fn g1<A: T0 + ?Sized>(a: &A) {
        }

        fn test(x0: &dyn T0, x4: &dyn T4) {
            g0::<dyn T0>();
            g1(x0);
            x4.f();
        }

        fn test2<A0: T0, A4: T4>(a0: &A0, a4: &A4, b4: A4) {
            let x: &dyn T4 = &b4;
            let x: Box<dyn T4> = Box::new(b4);
            test(a0, a4);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited1 verus_code! {
        use vstd::prelude::*;
        trait T {
            proof fn bogus(&self)
                ensures
                    false;
        }
        proof fn test() {
            let d: &dyn T = arbitrary();
            d.bogus();
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "not Verus dyn-compatible")
}

test_verify_one_file! {
    #[test] dyn_compatability_error_when_dyn_only_appears_in_struct verus_code! {
        use vstd::prelude::*;
        trait T {
            proof fn bogus(&self)
                ensures
                    false;
        }
        struct X<'a> {
            x: &'a dyn T,
        }
    } => Err(err) => assert_vir_error_msg(err, "not Verus dyn-compatible")
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited1b verus_code! {
        trait T {
            spec fn f(&self) -> nat;
            proof fn about_f(&self) ensures self.f() < 10;
        }

        broadcast proof fn promote_f<A: T>(a: &A)
            ensures
                #[trigger] a.f() < 10,
        {
            a.about_f();
        }

        proof fn test(s: &dyn T) {
            assert(s.f() < 10);
        }
    } => Err(err) => assert_vir_error_msg(err, "not Verus dyn-compatible")
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited2 verus_code! {
        use vstd::prelude::*;
        trait T {
            proof fn bogus(tracked &self)
                ensures
                    false;
        }
        proof fn test() {
            let d: &dyn T = arbitrary();
            d.bogus();
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited2b verus_code! {
        trait T {
            spec fn f(&self) -> nat;
            proof fn about_f(tracked &self) ensures self.f() < 10;
        }

        broadcast proof fn promote_f<A: T>(a: &A)
            ensures
                #[trigger] a.f() < 10,
        {
            a.about_f();
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited3 verus_code! {
        use vstd::prelude::*;
        trait T {
            proof fn bogus(tracked &self)
                ensures
                    false;
        }
        proof fn test() {
            let tracked d: &dyn T = arbitrary();
            d.bogus();
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited3b verus_code! {
        trait T {
            spec fn f(&self) -> nat;
            proof fn about_f(tracked &self) ensures self.f() < 10;
        }

        broadcast proof fn promote_f<A: T>(tracked a: &A)
            ensures
                #[trigger] a.f() < 10,
        {
            a.about_f();
        }
    } => Err(err) => assert_vir_error_msg(err, "broadcast function must have spec parameters")
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited4 verus_code! {
        use vstd::prelude::*;
        trait T {
            spec fn bogus(&self)
                ensures
                    false;
        }
        proof fn test() {
            let d: &dyn T = arbitrary();
            d.bogus();
            assert(false);
        }
        // Note: when we allow spec ensures, this should become a "not Verus dyn-compatible" error
    } => Err(err) => assert_vir_error_msg(err, "spec functions cannot have `requires`/`ensures`")
}

test_verify_one_file! {
    #[test] dyn_proof_must_be_inhabited_sized verus_code! {
        use vstd::prelude::*;
        enum Opt<A: ?Sized> {
            None,
            Some(Box<A>),
        }

        spec fn f<A: ?Sized>(a: &Opt<A>) -> bool { true }

        trait False {
            proof fn ensure_false() where Self: Sized ensures false;
        }

        broadcast proof fn promote_false<A: False>(a: Opt<A>)
            ensures
                #[trigger] f::<A>(&a),
                false,
        {
            A::ensure_false();
        }

        proof fn incorrect<A: False + ?Sized>()
            ensures
                false,
        {
            broadcast use promote_false;
            assert(f::<A>(&Opt::None));
            assert(false); // FAILS
        }

        proof fn bad()
            ensures
                false,
        {
            incorrect::<dyn False>();
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] dyn_rust_blanket_unsoundness verus_code! {
        // https://github.com/rust-lang/rust/issues/57893
        trait T {}
        impl<A: ?Sized> T for A {}
        fn test(x: &dyn T) {}
    } => Err(err) => assert_vir_error_msg(err, "it has an unsized blanket impl")
}

test_verify_one_file! {
    #[test] dyn_rust_blanket_unsoundness2 verus_code! {
        // https://github.com/rust-lang/rust/issues/57893
        trait TraitA { type Item: ?Sized; }
        trait TraitB<T> { }
        impl<X: TraitA> TraitB<X> for X::Item { }
        impl TraitA for () { type Item = dyn TraitB<()>; }
    } => Err(err) => assert_vir_error_msg(err, "conflicting implementations of trait")
}

test_verify_one_file! {
    #[test] dyn_rust_blanket_unsoundness3 verus_code! {
        // https://github.com/rust-lang/rust/issues/57893
        trait TraitA { type Item: ?Sized; }
        trait TraitBase<T> { }
        trait TraitB<T>: TraitBase<T> { }
        impl<X: TraitA> TraitB<X> for X::Item where Self: TraitBase<X> { }
        impl TraitA for () { type Item = dyn TraitB<()>; }
    } => Err(err) => assert_vir_error_msg(err, "conflicting implementations of trait")
}

test_verify_one_file! {
    #[test] dyn_rust_blanket_unsoundness4 verus_code! {
        // https://github.com/rust-lang/rust/issues/57893
        trait T1 {}
        trait T2: T1 {}
        fn use_dyn(value: &dyn T2) {}
    } => Ok(())
}

test_verify_one_file! {
    #[test] dyn_in_struct verus_code! {
        use vstd::prelude::*;
        trait T { fn f(&self) {} }
        impl T for u8 {}
        struct S(Box<dyn T>);
        fn test() {
            let u: u8 = 3;
            let s = S(Box::new(u));
            s.0.f();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] dyn_coercion_cycle_proof verus_code! {
        trait T {
            proof fn f(tracked &self) ensures false;
        }
        impl T for u8 {
            proof fn f(tracked &self) {
                let tracked d: &dyn T = self;
                d.f();
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference")
}

test_verify_one_file! {
    #[test] dyn_coercion_cycle_blanket_impl verus_code! {
        trait T {
            spec fn f(&self) -> int;
        }
        trait U {
            spec fn g(&self) -> int;
        }
        impl<A: T> U for A {
            spec fn g(&self) -> int { self.f() }
        }
        impl T for u8 {
            spec fn f(&self) -> int {
                let d: &dyn U = self;
                d.g() + 1
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference")
}

test_verify_one_file! {
    #[test] dyn_cycle1 verus_code! {
        trait T {
            spec fn f(&self, d: &dyn T) -> int;
        }
        impl T for u8 {
            spec fn f(&self, d: &dyn T) -> int {
                d.f(d) + 1
            }
        }
        proof fn test() {
            let u: u8 = 3;
            let d: &dyn T = &u;
            assert(d.f(d) == d.f(d) + 1);
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference")
}

test_verify_one_file! {
    #[test] dyn_cycle2 verus_code! {
        trait T {
            proof fn f(tracked &self, tracked d: &dyn T)
                ensures
                    false;
        }
        impl T for u8 {
            proof fn f(tracked &self, tracked d: &dyn T) {
                d.f(d)
            }
        }
        proof fn test() {
            let tracked u: u8 = 3;
            let tracked d: &dyn T = &u;
            d.f(d);
            assert(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference")
}

test_verify_one_file! {
    #[test] dyn_cycle3 verus_code! {
        use vstd::std_specs::alloc::*;
        trait T {
            spec fn f(&self, d: &S) -> int;
        }
        struct S(Box<dyn T>);
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference")
}

test_verify_one_file! {
    #[test] dyn_cycle4 verus_code! {
        use vstd::prelude::*;
        trait T {
            spec fn f(&self) -> S;
        }
        struct S(Box<dyn T>);

        proof fn p(s: &S)
            ensures
                false,
            decreases s
        {
            p(&(s.0).f())
        }

        proof fn test()
            ensures
                false,
        {
            p(&arbitrary());
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference")
}

test_verify_one_file! {
    #[test] dyn_cycle5 verus_code! {
        use vstd::prelude::*;
        trait T<A> {
            spec fn f(&self) -> A;
        }
        struct S(Box<dyn T<S>>);

        proof fn p(s: &S)
            ensures
                false,
            decreases s
        {
            p(&(s.0).f())
        }

        proof fn test()
            ensures
                false,
        {
            p(&arbitrary());
        }
    } => Err(err) => assert_vir_error_msg(err, "non-positive position")
}

test_verify_one_file! {
    #[test] dyn_unsupported2 verus_code! {
        trait T {}
        fn test(d: &dyn Fn() -> ()) {
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support dyn with more than one trait")
}

test_verify_one_file! {
    #[test] test_dyn2 verus_code! {
        use vstd::prelude::*;
        trait T {
            spec fn f(&self) -> int;
        }
        impl T for u32 {
            spec fn f(&self) -> int { 3 }
        }
        impl T for Box<u32> {
            spec fn f(&self) -> int { 4 }
        }
        fn test_coerce() {
            let x: Box<u32> = Box::new(9);
            let d: Box<dyn T> = Box::new(x); // ToDyn coercion
            assert(d.f() == 4);
            assert(d.f() == 3); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_dyn_owned_precond verus_code! {
        use vstd::prelude::*;
        verus! {
            pub trait T {
                spec fn t(&self) -> int;
            }
            struct Ty {}
            impl T for Ty {
                open spec fn t(&self) -> int { 0 }
            }
            fn borrowed<'a>(x: &'a Box<dyn T>)
                requires
                x.t() == 0,
            {}
            fn owned(x: Box<dyn T>)
                requires
                x.t() == 0,
            {}
            fn repro() {
                let x: Box<dyn T> = Box::new(Ty {});
                assert(x.t() == 0);
                borrowed(&x);
                // Exercises failure case of #2629: rustc emits a no-op unsize
                // adjustment, which must not generate a spurious ToDyn, as that
                // breaks carrying the precondition through:
                owned(x);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dyn_mut_coercion verus_code! {
        trait Cell {
            spec fn get(&self) -> u64;
            fn set(&mut self, v: u64)
                ensures final(self).get() == v;
        }

        struct S { a: u64, hidden: u64 }

        impl Cell for S {
            spec fn get(&self) -> u64 { self.a }
            fn set(&mut self, v: u64) { self.a = v; }
        }

        fn set_dyn(c: &mut dyn Cell, v: u64)
            ensures final(c).get() == v,
        {
            c.set(v);
        }

        fn call_arg() {
            let mut s = S { a: 1, hidden: 7 };
            set_dyn(&mut s, 2);
            assert(s.a == 2);
        }

        fn binding_and_cast() {
            let mut s = S { a: 1, hidden: 7 };
            let d: &mut dyn Cell = &mut s;
            d.set(2);
            assert(s.a == 2);
            let e = &mut s as &mut dyn Cell;
            e.set(3);
            assert(s.a == 3);
        }

        fn as_dyn(s: &mut S) -> (d: &mut dyn Cell)
            ensures final(d).get() == final(s).a,
        {
            s
        }

        fn returned() {
            let mut s = S { a: 1, hidden: 7 };
            as_dyn(&mut s).set(5);
            assert(s.a == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dyn_mut_coercion_type_invariant verus_code! {
        use vstd::prelude::*;
        trait Cell {
            spec fn get(&self) -> u64;
            fn set(&mut self, v: u64)
                ensures final(self).get() == v,
                no_unwind;
        }

        impl Cell for u64 {
            spec fn get(&self) -> u64 { *self }
            fn set(&mut self, v: u64) { *self = v; }
        }

        fn set_dyn(c: &mut dyn Cell, v: u64)
            ensures final(c).get() == v,
            no_unwind
        {
            c.set(v);
        }

        struct Bounded { x: u64 }

        impl Bounded {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x <= 10 }
        }

        fn preserves(b: &mut Bounded) {
            set_dyn(&mut b.x, 5);
        }

        fn breaks(b: &mut Bounded) {
            set_dyn(&mut b.x, 11); // FAILS
        }
    } => Err(err) => assert_fails_type_invariant_error(err, 1)
}

test_verify_one_file! {
    #[test] dyn_spec_fn_method_generics verus_code! {
        trait T {
            spec fn f<C>(&self, c: C) -> int where Self: Sized;
        }

        struct S;

        impl T for S {
            spec fn f<C>(&self, c: C) -> int { 5 }
        }

        fn test(x: &dyn T) {}
    } => Ok(())
}

test_verify_one_file! {
    #[test] dyn_array_has_type verus_code! {
        use vstd::prelude::*;
        trait T {
            spec fn f(&self) -> u8;
        }
        impl T for u8 {
            spec fn f(&self) -> u8 { *self }
        }
        fn test(a: &u8, b: &u8) {
            let arr: [&dyn T; 2] = [a, b];
            assert(arr@.len() == 2);
            let s: &[&dyn T] = &[a, b];
            assert(s@.len() == 2);
            assert(s@[1].f() == *b);
            assert(s@[0].f() == *b); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] dyn_cycle_supertrait verus_code! {
        use vstd::prelude::*;
        trait U {
            spec fn f(&self, s: S) -> bool;
        }
        trait T: U {}
        struct S(Box<dyn T>);
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference")
}

// Upstream crate for the cross-crate dyn-compatibility tests below.
// T is sealed, so A1 and A2 (unit structs) are its only possible implementors.
const DYN_UPSTREAM_A: &str = verus_code_str! {
    use vstd::prelude::*;

    pub mod private { pub trait Sealed {} impl Sealed for super::A1 {} impl Sealed for super::A2 {} }

    #[verifier::external]
    pub trait T: private::Sealed {
        fn f(&self);
        fn all_same(&self) { }
    }

    #[verifier::external_trait_specification]
    #[verifier::external_trait_extension(TSpec via TSpecImpl)]
    pub trait ExT: private::Sealed {
        type ExternalTraitSpecificationFor: T;
        spec fn score(&self) -> int;
        fn f(&self);
    }

    pub struct A1;
    pub struct A2;
    impl T for A1 { fn f(&self) {} }
    impl T for A2 { fn f(&self) {} }
    impl TSpecImpl for A1 { open spec fn score(&self) -> int { 1 } }
    impl TSpecImpl for A2 { open spec fn score(&self) -> int { 2 } }

    pub open spec fn same<A: ?Sized>(a: &A, b: &A) -> bool { a == b }

    pub fn get1() -> (r: Box<dyn T>) ensures r.score() == 1 { Box::new(A1) }
    pub fn get2() -> (r: Box<dyn T>) ensures r.score() == 2 { Box::new(A2) }

    pub trait Lemma {
        fn lemma<X: T + ?Sized>(x1: &X, x2: &X) ensures same(x1, x2);
    }

    // Valid in this crate: T's specs here allow no Lemma impl (dyn T has two distinct values)
    pub fn exploit<L: Lemma>() ensures false {
        let d1: Box<dyn T> = Box::new(A1);
        let d2: Box<dyn T> = Box::new(A2);
        L::lemma::<dyn T>(&*d1, &*d2);
        assert(d1.score() == d2.score());
    }
};

test_verify_crates! {
    #[test] dyn_cross_crate_compatible_ext_spec_ok [
        "a" => DYN_UPSTREAM_A.to_string(),
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::{T, TSpec};

            // This additional specification keeps T verus-dyn-compatible
            #[verifier::external_trait_specification]
            pub trait ExTMore: a::private::Sealed {
                type ExternalTraitSpecificationFor: T;
                fn all_same(&self) ensures true;
            }

            fn test() {
                let d1 = a::get1();
                d1.all_same();
                let x: &dyn T = &*d1;
                assert(x.score() == 1);
            }
            fn test_fail() {
                let d1 = a::get1();
                assert(d1.score() == 2); // FAILS
            }
        },
    ] => Err(err) => assert_one_fails(err)
}

test_verify_crates! {
    #[test] dyn_cross_crate_incompatible_ext_spec_direct [
        "a" => DYN_UPSTREAM_A.to_string(),
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::{T, TSpec, same};

            // Valid for every sized implementor of T, but not for dyn T
            #[verifier::external_trait_specification]
            pub trait ExTMore: a::private::Sealed {
                type ExternalTraitSpecificationFor: T;
                fn all_same(&self)
                    ensures forall|b: &Self| #[trigger] same(b, self);
            }

            fn test() {
                let d1 = a::get1();
                let d2 = a::get2();
                d1.all_same();
                assert(same(&*d2, &*d1));
                assert(false);
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "crate `b` makes trait `a::T` not Verus dyn-compatible (specification of function a::T::all_same uses Self outside of the receiver), but crate `a` already treats `a::T` as Verus dyn-compatible")
}

test_verify_crates! {
    #[test] dyn_cross_crate_incompatible_ext_spec_no_dyn_downstream [
        "a" => DYN_UPSTREAM_A.to_string(),
        "b" => verus_code! {
            use vstd::prelude::*;
            use a::{T, Lemma, same};

            // Valid for every sized implementor of T, but not for dyn T
            #[verifier::external_trait_specification]
            pub trait ExTMore: a::private::Sealed {
                type ExternalTraitSpecificationFor: T;
                fn all_same(&self)
                    ensures forall|b: &Self| #[trigger] same(b, self);
            }

            // No dyn appears anywhere in this crate
            pub struct L;
            impl Lemma for L {
                fn lemma<X: T + ?Sized>(x1: &X, x2: &X) {
                    x2.all_same();
                    assert(same(x1, x2));
                }
            }

            fn test() {
                a::exploit::<L>();
                assert(false);
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "crate `b` makes trait `a::T` not Verus dyn-compatible (specification of function a::T::all_same uses Self outside of the receiver), but crate `a` already treats `a::T` as Verus dyn-compatible")
}

test_verify_crates! {
    #[test] dyn_cross_crate_incompatible_ext_spec_imported_sibling [
        // T is sealed, so A1 and A2 (unit structs) are its only possible implementors.
        "t" => verus_code! {
            pub mod private { pub trait Sealed {} impl Sealed for super::A1 {} impl Sealed for super::A2 {} }
            #[verifier::external]
            pub trait T: private::Sealed {
                fn f(&self);
                fn all_same(&self) { }
            }
            pub struct A1;
            pub struct A2;
            #[verifier::external]
            impl T for A1 { fn f(&self) {} }
            #[verifier::external]
            impl T for A2 { fn f(&self) {} }
        },
        // a uses dyn T, so it requires T to be verus-dyn-compatible
        "a" ["t"] => verus_code! {
            use vstd::prelude::*;
            use t::T;

            #[verifier::external_trait_specification]
            pub trait ExT: t::private::Sealed {
                type ExternalTraitSpecificationFor: T;
                fn f(&self);
            }

            pub fn get1() -> Box<dyn T> { Box::new(t::A1) }
        },
        // b independently adds a specification that is not verus-dyn-compatible
        "b" ["t"] => verus_code! {
            use vstd::prelude::*;
            use t::T;

            pub open spec fn same<A: ?Sized>(a: &A, b: &A) -> bool { a == b }

            #[verifier::external_trait_specification]
            pub trait ExTMore: t::private::Sealed {
                type ExternalTraitSpecificationFor: T;
                fn all_same(&self)
                    ensures forall|b: &Self| #[trigger] same(b, self);
            }
        },
        "c" ["t", "a", "b"] => verus_code! {
            fn test() {}
        },
    ] => Err(err) => assert_vir_error_msg(err, "crate `b` makes trait `t::T` not Verus dyn-compatible (specification of function t::T::all_same uses Self outside of the receiver), but crate `a` already treats `t::T` as Verus dyn-compatible")
}

test_verify_one_file! {
    #[test] dyn_auto_traits verus_code! {
        use vstd::prelude::*;
        trait Animal {
            spec fn spec_legs(&self) -> u64;
            fn legs(&self) -> (r: u64) ensures r == self.spec_legs();
        }
        struct Dog;
        impl Animal for Dog {
            spec fn spec_legs(&self) -> u64 { 4 }
            fn legs(&self) -> (r: u64) ensures r == self.spec_legs() { 4 }
        }
        // auto-trait bounds carry no verification content and are accepted
        fn count(a: &(dyn Animal + Send + Sync)) -> (r: u64)
            ensures r == a.spec_legs()
        {
            a.legs()
        }
        // dropping the auto trait is an identity coercion: facts survive it
        fn count_plain(a: &(dyn Animal + Send)) -> (r: u64)
            ensures r == a.spec_legs()
        {
            let b: &dyn Animal = a;
            b.legs()
        }
        fn total(zoo: &Vec<Box<dyn Animal + Send + Sync>>) -> (r: u64)
            requires zoo.len() == 2,
            ensures r == zoo[0].spec_legs() + zoo[1].spec_legs(),
        {
            let a = zoo[0].legs();
            let b = zoo[1].legs();
            assume(a + b <= u64::MAX);
            a + b
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] dyn_auto_traits_fails verus_code! {
        use vstd::prelude::*;
        trait Animal {
            spec fn spec_legs(&self) -> u64;
            fn legs(&self) -> (r: u64) ensures r == self.spec_legs();
        }
        fn wrong(a: &(dyn Animal + Send)) -> (r: u64)
            ensures r == a.spec_legs() + 1 // FAILS
        {
            a.legs()
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] dyn_auto_traits_coercions verus_code! {
        use vstd::prelude::*;
        trait Animal {
            spec fn spec_legs(&self) -> u64;
            fn legs(&self) -> (r: u64) ensures r == self.spec_legs();
        }
        struct Dog;
        impl Animal for Dog {
            spec fn spec_legs(&self) -> u64 { 4 }
            fn legs(&self) -> (r: u64) ensures r == self.spec_legs() { 4 }
        }
        fn count(a: &(dyn Animal + Send + Sync)) -> (r: u64)
            ensures r == a.spec_legs()
        {
            a.legs()
        }
        // the order of the auto traits does not matter
        fn count_reordered(a: &(dyn Animal + Sync + Send)) -> (r: u64)
            ensures r == a.spec_legs()
        {
            count(a)
        }
        // facts about a concrete value survive the coercion to dyn T + Send
        fn make() -> (r: Box<dyn Animal + Send>)
            ensures r.spec_legs() == 4
        {
            Box::new(Dog)
        }
        // and the coercions that drop auto traits
        fn drop_auto() {
            let a: Box<dyn Animal + Send + Sync> = Box::new(Dog);
            assert(a.spec_legs() == 4);
            let b: Box<dyn Animal + Send> = a;
            assert(b.spec_legs() == 4);
            let c: Box<dyn Animal> = b;
            assert(c.spec_legs() == 4);
            let l = c.legs();
            assert(l == 4);
        }
        // dyn T + Send meets Send bounds and T bounds
        fn needs_send<X: Send + ?Sized>(x: &X) {}
        fn generic<X: Animal + ?Sized>(x: &X) -> (r: u64)
            ensures r == x.spec_legs()
        {
            x.legs()
        }
        fn use_bounds(a: &(dyn Animal + Send)) -> (r: u64)
            ensures r == a.spec_legs()
        {
            needs_send(a);
            generic(a)
        }
        // generic traits
        trait Scale<A> {
            spec fn scale(&self, a: A) -> int;
            fn exec_scale(&self, a: A) -> (r: u64) ensures r == self.scale(a);
        }
        struct S;
        impl Scale<u16> for S {
            spec fn scale(&self, a: u16) -> int { a as int }
            fn exec_scale(&self, a: u16) -> (r: u64) { a as u64 }
        }
        fn scale(x: &(dyn Scale<u16> + Send), a: u16) -> (r: u64)
            ensures r == x.scale(a)
        {
            let y: &dyn Scale<u16> = x;
            y.exec_scale(a)
        }
        fn scale_concrete() {
            let x: Box<dyn Scale<u16> + Sync> = Box::new(S);
            assert(x.scale(7u16) == 7);
            let s = S;
            let r = scale(&s, 5);
            assert(r == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] dyn_auto_traits_coercions_fails verus_code! {
        use vstd::prelude::*;
        trait Animal {
            spec fn spec_legs(&self) -> u64;
        }
        struct Dog;
        impl Animal for Dog {
            spec fn spec_legs(&self) -> u64 { 4 }
        }
        fn test() {
            let a: Box<dyn Animal + Send> = Box::new(Dog);
            let b: Box<dyn Animal> = a;
            assert(b.spec_legs() == 5); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

// `dyn T` and `dyn T + Send` are different types, which may have different impls
// (example from https://github.com/verus-lang/verus/pull/3534)
const DYN_AUTO_TRAIT_IMPLS: &str = verus_code_str! {
    trait T {}

    trait U {
        spec fn f() -> int;
    }

    impl U for dyn T {
        spec fn f() -> int { 3 }
    }

    impl U for dyn T + Send {
        spec fn f() -> int { 4 }
    }

    impl U for dyn T + Send + Sync {
        spec fn f() -> int { 5 }
    }

    impl U for &dyn T {
        spec fn f() -> int { 6 }
    }

    impl U for &(dyn T + Send) {
        spec fn f() -> int { 7 }
    }

    proof fn test()
        ensures false // FAILS
    {
        assert(<dyn T as U>::f() == 3);
        assert(<dyn T + Send as U>::f() == 4);
        assert(<dyn T + Sync + Send as U>::f() == 5);
        assert(<&dyn T as U>::f() == 6);
        assert(<&(dyn T + Send) as U>::f() == 7);
    }
};

test_verify_one_file! {
    #[test] dyn_auto_traits_distinct_impls DYN_AUTO_TRAIT_IMPLS.to_string() => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] dyn_auto_traits_distinct_impls_no_conflict_check ["--no-trait-conflicts"] => DYN_AUTO_TRAIT_IMPLS.to_string() => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] dyn_auto_traits_spec_fn_agreement verus_code! {
        // spec methods of T agree on dyn T and dyn T + Send, but impls of other traits need not
        trait T {
            spec fn g(&self) -> int;
        }
        trait U {
            spec fn f(&self) -> int;
        }
        impl U for dyn T {
            spec fn f(&self) -> int { 3 }
        }
        impl U for dyn T + Send {
            spec fn f(&self) -> int { 4 }
        }
        fn test(x: &(dyn T + Send))
            ensures false // FAILS
        {
            let y: &dyn T = x;
            assert(x.g() == y.g());
            assert(U::f(x) == 4);
            assert(U::f(y) == 3);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] dyn_auto_traits_unsupported verus_code! {
        fn test(x: &(dyn Send + Sync)) {}
    } => Err(err) => assert_vir_error_msg(err, "dyn without a principal trait")
}

test_verify_one_file! {
    // A dyn-compatible trait needs `Self: Sized` on a spec fn without a receiver.
    // dyn T cannot call such a function, and no dyn value remembers which implementation
    // it came from, so dyn T must not relate the function to any implementation
    // (relating it to all of them would equate their values, here 0 == 1)
    #[test] dyn_spec_fn_without_receiver verus_code! {
        trait T {
            spec fn tag() -> int where Self: Sized;
            spec fn get(&self) -> int;
        }

        impl T for u8 {
            spec fn tag() -> int { 0 }
            spec fn get(&self) -> int { 10 }
        }

        impl T for u16 {
            spec fn tag() -> int { 1 }
            spec fn get(&self) -> int { 11 }
        }

        fn test(u: u8) {
            let d: &dyn T = &u;
            assert(d.get() == 10);
        }

        proof fn tags_differ()
            ensures
                false, // FAILS
        {
            assert(<u8 as T>::tag() == 0);
            assert(<u16 as T>::tag() == 1);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // As above, with an inherited default body and a generic trait
    #[test] dyn_spec_fn_without_receiver_default verus_code! {
        trait T<A> {
            spec fn tag() -> int where Self: Sized { 0 }
            fn f(&self);
        }

        impl T<u8> for u8 {
            fn f(&self) {}
        }

        impl T<u8> for u16 {
            spec fn tag() -> int { 1 }
            fn f(&self) {}
        }

        fn test(d: &dyn T<u8>) {
            d.f();
        }

        proof fn tags_differ()
            ensures
                false, // FAILS
        {
            assert(<u8 as T<u8>>::tag() == 0);
            assert(<u16 as T<u8>>::tag() == 1);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // A spec fn of an external_trait_extension needs no `Self: Sized`, so it can be called
    // on dyn T even without a receiver; it then relates to no implementation either
    #[test] dyn_spec_fn_without_receiver_ext verus_code! {
        #[verifier::external]
        trait T {
            fn f(&self) -> u8;
        }

        #[verifier::external_trait_specification]
        #[verifier::external_trait_extension(TSpec via TSpecImpl)]
        trait ExT {
            type ExternalTraitSpecificationFor: T;

            spec fn tag() -> int;
            spec fn b(&self) -> u8;
            fn f(&self) -> (r: u8) ensures r <= self.b();
        }

        impl T for u8 {
            fn f(&self) -> (r: u8) { *self / 2 }
        }

        impl TSpecImpl for u8 {
            spec fn tag() -> int { 0 }
            spec fn b(&self) -> u8 { *self }
        }

        impl T for u16 {
            fn f(&self) -> (r: u8) { 0 }
        }

        impl TSpecImpl for u16 {
            spec fn tag() -> int { 1 }
            spec fn b(&self) -> u8 { 0 }
        }

        fn test() {
            let u: u8 = 7;
            let d: &dyn T = &u;
            assert(d.b() == 7);
            let r = d.f();
            assert(r <= 7);
        }

        proof fn tags_differ()
            ensures
                false, // FAILS
        {
            assert(<u8 as TSpec>::tag() == 0);
            assert(<u16 as TSpec>::tag() == 1);
        }

        proof fn dyn_tag()
            ensures
                <dyn T as TSpec>::tag() == 0, // FAILS
        {
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    // Spec fns with a receiver still dispatch through dyn,
    // also when they call a spec fn without a receiver
    #[test] dyn_spec_fn_without_receiver_dispatch verus_code! {
        trait T {
            spec fn tag() -> int where Self: Sized { 2 }
            spec fn get(&self) -> int;
        }

        impl T for u8 {
            spec fn tag() -> int { 0 }
            spec fn get(&self) -> int { Self::tag() + 10 }
        }

        impl T for u16 {
            spec fn get(&self) -> int { Self::tag() + 10 }
        }

        proof fn tags() {
            assert(<u8 as T>::tag() == 0);
            assert(<u16 as T>::tag() == 2);
        }

        fn test(u: u8, v: u16) {
            let d: &dyn T = &u;
            assert(d.get() == 10);
            let e: &dyn T = &v;
            assert(e.get() == 12);
        }
    } => Ok(())
}

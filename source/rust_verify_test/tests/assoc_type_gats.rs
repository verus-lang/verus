#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] gat_decl_impl_projection verus_code! {
        trait T {
            type X<A>;
            spec fn mk<A>(a: A) -> Self::X<A>;
        }
        struct S;
        impl T for S {
            type X<A> = (A, u8);
            spec fn mk<A>(a: A) -> (A, u8) {
                (a, 7)
            }
        }
        spec fn mk_generic<B: T, A>(a: A) -> B::X<A> {
            B::mk(a)
        }
        proof fn test1(x: <S as T>::X<bool>) {
            assert(x.1 < 256);
        }
        proof fn test2() {
            let x: (bool, u8) = mk_generic::<S, bool>(true);
            assert(x == (true, 7u8));
        }
        proof fn test3() {
            let x: (bool, u8) = mk_generic::<S, bool>(true);
            assert(x.1 == 8); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_generic_projection verus_code! {
        trait T {
            type X<A>;
            spec fn get<A>(&self, a: A) -> Self::X<A>;
            spec fn put<A>(&self, x: Self::X<A>) -> A;
        }
        spec fn round_trip<B: T>(b: B, x: B::X<u8>) -> u8 {
            b.put(x)
        }
        proof fn test<B: T>(b: B) {
            let x: B::X<u8> = b.get(3u8);
            let y: u8 = round_trip(b, x);
            assert(y < 256);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_args_distinct_fail verus_code! {
        trait Tag {
            spec fn tag() -> int;
        }
        trait T {
            type X<A>: Tag;
        }
        proof fn test<B: T>() {
            assert(<B::X<u8> as Tag>::tag() == <B::X<bool> as Tag>::tag()); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_param_bound verus_code! {
        trait P {}
        trait D {}
        impl P for u8 {}
        struct W<A>(A);
        impl<A: P> D for W<A> {}
        trait Tag {
            spec fn tag() -> int;
        }
        struct Wrap<A>(A);
        impl<A: D> Tag for Wrap<A> {
            spec fn tag() -> int { 5 }
        }
        trait T {
            type X<A: P>: D;
        }
        struct S;
        impl T for S {
            type X<A: P> = W<A>;
        }
        proof fn test<B: T>() {
            assert(<Wrap<B::X<u8>> as Tag>::tag() == 5);
        }
        proof fn test_impl() {
            assert(<Wrap<<S as T>::X<u8>> as Tag>::tag() == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_param_where_clause verus_code! {
        trait P {}
        trait Q {}
        trait D {}
        impl P for u8 {}
        impl Q for u8 {}
        struct W<A>(A);
        impl<A: P + Q> D for W<A> {}
        trait Tag {
            spec fn tag() -> int;
        }
        struct Wrap<A>(A);
        impl<A: D> Tag for Wrap<A> {
            spec fn tag() -> int { 5 }
        }
        trait T {
            type X<A: P>: D where A: Q;
        }
        struct S;
        impl T for S {
            type X<A: P> = W<A> where A: Q;
        }
        proof fn test<B: T>() {
            assert(<Wrap<B::X<u8>> as Tag>::tag() == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_item_bound verus_code! {
        trait D {
            spec fn d(&self) -> int;
            proof fn d_pos(&self)
                ensures self.d() > 0;
        }
        trait T {
            type X<A>: D;
        }
        proof fn test<B: T>(x: B::X<u8>, y: B::X<bool>) {
            x.d_pos();
            y.d_pos();
            assert(x.d() + y.d() > 1);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_item_bound_needs_param_bound verus_code! {
        trait P {}
        trait D {}
        trait Tag {
            spec fn tag() -> int;
        }
        struct Wrap<A>(A);
        impl<A: D> Tag for Wrap<A> {
            spec fn tag() -> int { 5 }
        }
        trait T {
            type X<A: P>: D;
        }
        proof fn test<B: T, C: P>() {
            assert(<Wrap<B::X<C>> as Tag>::tag() == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_item_bound_mentions_param verus_code! {
        trait D<A> {
            spec fn d(&self) -> A;
        }
        trait T {
            type X<A>: D<A>;
        }
        proof fn test<B: T>(x: B::X<u8>) {
            let a: u8 = x.d();
            assert(a < 256);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_nested_projection verus_code! {
        trait U {
            type Y;
        }
        trait T {
            type X<A>: U;
        }
        struct S;
        struct V<A>(A);
        impl<A> U for V<A> {
            type Y = A;
        }
        impl T for S {
            type X<A> = V<A>;
        }
        spec fn nest<B: T>(x: B::X<B::X<u8>>) -> B::X<B::X<u8>> {
            x
        }
        spec fn inner<B: T>(y: <B::X<u8> as U>::Y) -> <B::X<u8> as U>::Y {
            y
        }
        proof fn test(x: V<V<u8>>, y: u8) {
            assert(nest::<S>(x) == x);
            assert(inner::<S>(y) == y);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_trait_method_sig verus_code! {
        use vstd::prelude::*;
        trait T {
            type X<A>;
            spec fn view<A>(x: &Self::X<A>) -> A;
            fn wrap<A>(&self, a: A) -> (r: Self::X<A>)
                ensures Self::view(&r) == a;
        }
        struct S;
        impl T for S {
            type X<A> = Option<A>;
            spec fn view<A>(x: &Option<A>) -> A {
                x.unwrap()
            }
            fn wrap<A>(&self, a: A) -> (r: Option<A>) {
                Some(a)
            }
        }
        fn test<B: T>(b: &B) {
            let r = b.wrap(3u8);
            assert(B::view(&r) == 3);
        }
        fn test_s(s: &S) {
            let r = s.wrap(true);
            assert(r.unwrap() == true);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_trait_method_ensures_fail verus_code! {
        use vstd::prelude::*;
        trait T {
            type X<A>;
            spec fn view<A>(x: &Self::X<A>) -> A;
            fn wrap<A>(&self, a: A) -> (r: Self::X<A>)
                ensures Self::view(&r) == a; // FAILS
        }
        struct S;
        impl T for S {
            type X<A> = Option<A>;
            spec fn view<A>(x: &Option<A>) -> A {
                x.unwrap()
            }
            fn wrap<A>(&self, a: A) -> (r: Option<A>) {
                None
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_spec_fn verus_code! {
        use vstd::prelude::*;
        trait T {
            type X<A>;
            spec fn len<A>(x: Self::X<A>) -> nat;
        }
        struct S;
        impl T for S {
            type X<A> = Seq<A>;
            spec fn len<A>(x: Seq<A>) -> nat {
                x.len()
            }
        }
        uninterp spec fn f<B: T>(x: B::X<int>) -> int;
        spec fn g<B: T>(x: B::X<int>) -> nat {
            B::len(x)
        }
        proof fn test(s: Seq<int>) {
            assert(f::<S>(s) == f::<S>(s));
            assert(g::<S>(s) == s.len());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_two_impls_different_values verus_code! {
        trait Tag {
            spec fn tag() -> int;
        }
        impl Tag for u8 {
            spec fn tag() -> int { 1 }
        }
        impl Tag for u16 {
            spec fn tag() -> int { 2 }
        }
        trait T {
            type X<A>: Tag;
        }
        struct S1;
        struct S2;
        impl T for S1 {
            type X<A> = u8;
        }
        impl T for S2 {
            type X<A> = u16;
        }
        spec fn tag_of<B: T, A>() -> int {
            <B::X<A> as Tag>::tag()
        }
        proof fn test() {
            assert(tag_of::<S1, bool>() == 1);
            assert(tag_of::<S2, bool>() == 2);
        }
        proof fn test_fail() {
            assert(tag_of::<S1, bool>() == tag_of::<S2, bool>()); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_impl_value_depends_on_arg verus_code! {
        trait Tag {
            spec fn tag() -> int;
        }
        impl Tag for u8 {
            spec fn tag() -> int { 1 }
        }
        impl Tag for bool {
            spec fn tag() -> int { 2 }
        }
        trait T {
            type X<A: Tag>: Tag;
        }
        struct S;
        impl T for S {
            type X<A: Tag> = A;
        }
        spec fn tag_of<B: T, A: Tag>() -> int {
            <B::X<A> as Tag>::tag()
        }
        proof fn test() {
            assert(tag_of::<S, u8>() == 1);
            assert(tag_of::<S, bool>() == 2);
        }
        proof fn test_fail() {
            assert(tag_of::<S, u8>() == tag_of::<S, bool>()); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_impl_value_bound_proof_fail verus_code! {
        trait D {
            spec fn d(&self) -> int;
            proof fn d_pos(&self)
                ensures self.d() > 0; // FAILS
        }
        struct W<A>(A);
        impl<A> D for W<A> {
            spec fn d(&self) -> int { 0 }
            proof fn d_pos(&self) {
            }
        }
        trait T {
            type X<A>: D;
        }
        struct S;
        impl T for S {
            type X<A> = W<A>;
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_impl_value_violates_bound verus_code! {
        trait D {}
        trait T {
            type X<A>: D;
        }
        struct S;
        impl T for S {
            type X<A> = A;
        }
    } => Err(err) => assert_rust_error_msg(err, "is not satisfied")
}

test_verify_one_file! {
    #[test] gat_impl_value_bound_cycle verus_code! {
        trait D {
            spec fn d() -> int;
        }
        trait T {
            type X<A>: D;
        }
        struct S;
        struct W<A>(A);
        impl<A> D for W<A> {
            spec fn d() -> int {
                f::<S>()
            }
        }
        impl T for S {
            type X<A> = W<A>;
        }
        spec fn f<B: T>() -> int {
            <B::X<u8> as D>::d()
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_impl_missing_where_clause verus_code! {
        trait P {}
        trait T {
            type X<A> where A: P;
        }
        struct S;
        impl T for S {
            type X<A> = (A, A);
        }
    } => Err(err) => assert_rust_error_msg(err, "is not satisfied")
}

test_verify_one_file! {
    #[test] gat_unsized_param verus_code! {
        use vstd::prelude::*;
        trait T {
            type X<A: ?Sized>;
        }
        struct S;
        impl T for S {
            type X<A: ?Sized> = Box<A>;
        }
        proof fn test(x: <S as T>::X<[u8]>, y: <S as T>::X<u8>) {
            assert(*y < 256);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_lifetime_and_type verus_code! {
        trait T {
            type X<'a, A: 'a> where Self: 'a;
            fn get<'a, A>(&'a self, a: &'a A) -> (r: Self::X<'a, A>);
        }
        struct S;
        impl T for S {
            type X<'a, A: 'a> = &'a A where Self: 'a;
            fn get<'a, A>(&'a self, a: &'a A) -> (r: &'a A)
                ensures r == a,
            {
                a
            }
        }
        fn test(s: &S) {
            let a = 5u8;
            let r = s.get(&a);
            assert(*r == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_lifetime_only verus_code! {
        trait T {
            type X<'a> where Self: 'a;
            fn get<'a>(&'a self) -> Self::X<'a>;
        }
        struct S(u8);
        impl T for S {
            type X<'a> = &'a u8 where Self: 'a;
            fn get<'a>(&'a self) -> (r: &'a u8)
                ensures *r == self.0,
            {
                &self.0
            }
        }
        fn test(s: &S) {
            let r = s.get();
            assert(*r == s.0);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_const_decl_impl_projection verus_code! {
        use vstd::prelude::*;
        trait T {
            type X<const N: usize>;
            spec fn len<const N: usize>(x: Self::X<N>) -> nat;
        }
        struct S;
        impl T for S {
            type X<const N: usize> = [u8; N];
            spec fn len<const N: usize>(x: [u8; N]) -> nat {
                x@.len()
            }
        }
        spec fn len_generic<B: T, const N: usize>(x: B::X<N>) -> nat {
            B::len(x)
        }
        proof fn test(x: <S as T>::X<3>) {
            assert(x@.len() == 3);
            assert(len_generic::<S, 3>(x) == 3);
        }
        proof fn test_fail(x: <S as T>::X<3>) {
            assert(len_generic::<S, 3>(x) == 4); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_const_item_bound verus_code! {
        trait D {
            spec fn d(&self) -> int;
            proof fn d_pos(&self)
                ensures self.d() > 0;
        }
        struct W<const N: usize>(u8);
        impl<const N: usize> D for W<N> {
            spec fn d(&self) -> int { N as int + 1 }
            proof fn d_pos(&self) {}
        }
        trait T {
            type X<const N: usize>: D;
        }
        struct S;
        impl T for S {
            type X<const N: usize> = W<N>;
        }
        struct Q<B: T> {
            f: B::X<3>,
        }
        spec fn get_d<Y: D>(y: Y) -> int {
            y.d()
        }
        proof fn test<B: T, const N: usize>(x: B::X<N>, q: Q<B>) {
            x.d_pos();
            q.f.d_pos();
            assert(get_d(x) + get_d(q.f) > 1);
        }
        proof fn test_impl(x: <S as T>::X<3>) {
            assert(get_d(x) == 4);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_const_impl_value_violates_bound verus_code! {
        trait D {}
        struct W<const N: usize>(u8);
        impl D for W<3> {}
        trait T {
            type X<const N: usize>: D;
        }
        struct S;
        impl T for S {
            type X<const N: usize> = W<N>;
        }
    } => Err(err) => assert_rust_error_msg(err, "is not satisfied")
}

test_verify_one_file! {
    #[test] gat_const_and_type_param verus_code! {
        trait P {}
        impl P for u8 {}
        trait Tag {
            spec fn tag() -> int;
        }
        struct W<const N: usize, U>(U);
        impl<const N: usize, U: P> Tag for W<N, U> {
            spec fn tag() -> int { N as int }
        }
        trait T {
            type X<const N: usize, U: P>: Tag;
        }
        struct S;
        impl T for S {
            type X<const N: usize, U: P> = W<N, U>;
        }
        spec fn tag_of<B: T, const N: usize, U: P>() -> int {
            <B::X<N, U> as Tag>::tag()
        }
        proof fn test(x: <S as T>::X<3, u8>) {
            assert(tag_of::<S, 3, u8>() == 3);
            assert(x.0 < 256);
        }
        proof fn test_fail() {
            assert(tag_of::<S, 3, u8>() == tag_of::<S, 4, u8>()); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_equality_bound_type_arg verus_code! {
        trait T {
            type X<A>;
        }
        struct S;
        impl T for S {
            type X<A> = u16;
        }
        trait Tag {
            spec fn tag() -> int;
        }
        struct W<B>(B);
        impl<B: T<X<u8> = u16>> Tag for W<B> {
            spec fn tag() -> int { 5 }
        }
        spec fn get<B: T<X<u8> = u16>>(x: B::X<u8>) -> u16 {
            x
        }
        proof fn test<B: T<X<u8> = u16>>(x: B::X<u8>) {
            assert(get::<B>(x) < 65536);
            assert(<W<B> as Tag>::tag() == 5);
            assert(<W<S> as Tag>::tag() == 5);
        }
        proof fn test_fail<B: T<X<u8> = u16>>() {
            assert(<W<B> as Tag>::tag() == 6); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_equality_bound_const_arg verus_code! {
        use vstd::prelude::*;
        trait T {
            type X<const N: usize>;
        }
        struct S;
        impl T for S {
            type X<const N: usize> = [u8; N];
        }
        trait Tag {
            spec fn tag() -> int;
        }
        struct W<B>(B);
        impl<B: T<X<3> = [u8; 3]>> Tag for W<B> {
            spec fn tag() -> int { 5 }
        }
        spec fn len<B: T<X<3> = [u8; 3]>>(x: B::X<3>) -> nat {
            x@.len()
        }
        proof fn test(x: <S as T>::X<3>) {
            assert(len::<S>(x) == 3);
            assert(<W<S> as Tag>::tag() == 5);
        }
        proof fn test_fail(x: <S as T>::X<3>) {
            assert(len::<S>(x) == 4); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_equality_bound_trait_and_assoc_args verus_code! {
        // The bounds below have trait args [B, u8] and associated type args [bool, 3, u16]
        trait T<P> {
            type X<A, const N: usize, C>;
        }
        struct S;
        impl T<u8> for S {
            type X<A, const N: usize, C> = (A, C);
        }
        trait U<Q> {
            spec fn u() -> int;
        }
        // A is fixed by the bound, so the impl's axioms substitute the projection for A
        impl<A, B: T<u8, X<bool, 3, u16> = A>> U<B> for u16 {
            spec fn u() -> int { 7 }
        }
        // A is fixed only inside (bool, A), so the impl's axioms trigger on (bool, A)
        impl<A, B: T<u8, X<bool, 3, u16> = (bool, A)>> U<B> for u32 {
            spec fn u() -> int { 8 }
        }
        spec fn get<B: T<u8, X<bool, 3, u16> = (bool, u16)>>(x: B::X<bool, 3, u16>) -> u16 {
            x.1
        }
        // x keeps a (bool, u16) term in scope for the u32 impl's trigger
        proof fn test(x: (bool, u16)) {
            assert(get::<S>((true, 4u16)) == 4);
            assert(<u16 as U<S>>::u() == 7);
            assert(<u32 as U<S>>::u() == 8);
        }
        proof fn test_fail() {
            assert(<u16 as U<S>>::u() == 8); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_equality_bound_nested_projection verus_code! {
        trait T {
            type X<A>;
        }
        trait U {
            type Y<A>;
        }
        struct S;
        impl T for S {
            type X<A> = (A, bool);
        }
        struct R;
        impl U for R {
            type Y<A> = u16;
        }
        trait Tag {
            spec fn tag() -> int;
        }
        struct W<B, C>(B, C);
        impl<B: T, C: U<Y<B::X<u8>> = u16>> Tag for W<B, C> {
            spec fn tag() -> int { 5 }
        }
        spec fn get<B: T, C: U<Y<B::X<u8>> = u16>>(y: C::Y<B::X<u8>>) -> u16 {
            y
        }
        proof fn test<B: T, C: U<Y<B::X<u8>> = u16>>() {
            assert(get::<S, R>(3u16) == 3);
            assert(<W<B, C> as Tag>::tag() == 5);
            assert(<W<S, R> as Tag>::tag() == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_equality_bound_args_distinct_fail verus_code! {
        trait Tag {
            spec fn tag() -> int;
        }
        impl Tag for u16 {
            spec fn tag() -> int { 16 }
        }
        trait T {
            type X<A>: Tag;
        }
        proof fn test<B: T<X<u8> = u16>>() {
            assert(<B::X<u8> as Tag>::tag() == 16);
            assert(<B::X<bool> as Tag>::tag() == 16); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_equality_bound_mismatch verus_code! {
        trait T {
            type X<A>;
        }
        struct S;
        impl T for S {
            type X<A> = (A, u8);
        }
        fn f<B: T<X<u16> = (u16, u16)>>() {}
        fn test() {
            f::<S>();
        }
    } => Err(err) => assert_rust_error_msg(err, "type mismatch resolving")
}

test_verify_one_file! {
    #[test] gat_equality_bound_with_ordinary_equality verus_code! {
        trait T {
            type X<A>;
            type Y;
        }
        struct S;
        impl T for S {
            type X<A> = (A, u16);
            type Y = u8;
        }
        trait Tag {
            spec fn tag() -> int;
        }
        struct W<B>(B);
        impl<B: T<Y = u8, X<bool> = (bool, u16)>> Tag for W<B> {
            spec fn tag() -> int { 5 }
        }
        spec fn get<B: T<Y = u8, X<bool> = (bool, u16)>>(y: B::Y, x: B::X<bool>) -> int {
            y + x.1
        }
        proof fn test() {
            assert(get::<S>(1u8, (true, 2u16)) == 3);
            assert(<W<S> as Tag>::tag() == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_equality_bound_opaque_type verus_code! {
        trait T {
            type X<A>;
        }
        struct S;
        impl T for S {
            type X<A> = u16;
        }
        trait Tag {
            spec fn tag() -> int;
        }
        struct W<B>(B);
        impl<B: T<X<u8> = u16>> Tag for W<B> {
            spec fn tag() -> int { 5 }
        }
        spec fn tag_of<B: Tag>(b: B) -> int {
            B::tag()
        }
        fn mk() -> impl T<X<u8> = u16> {
            S
        }
        fn test() {
            let w = W(mk());
            assert(tag_of(w) == 5);
        }
        fn test_fail() {
            let w = W(mk());
            assert(tag_of(w) == 6); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_equality_bound_on_datatype_and_supertrait verus_code! {
        trait T<P> {
            type X<A, const N: usize, C>;
        }
        struct D<B: T<u8, X<bool, 3, u16> = u16>>(B);
        trait V: T<u8, X<bool, 3, u16> = u16> {
            spec fn v() -> int;
        }
        struct S;
        impl T<u8> for S {
            type X<A, const N: usize, C> = u16;
        }
        impl V for S {
            spec fn v() -> int { 3 }
        }
        spec fn get_v<B: V>() -> int {
            B::v()
        }
        proof fn test(d: D<S>) {
            assert(get_v::<S>() == 3);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_equality_bound_in_item_bound verus_code! {
        trait U {
            type Y<A>;
        }
        trait T {
            type X<A>: U<Y<A> = A>;
        }
        struct V;
        impl U for V {
            type Y<A> = A;
        }
        struct S;
        impl T for S {
            type X<A> = V;
        }
        trait Tag {
            spec fn tag() -> int;
        }
        struct W<C>(C);
        impl<C: U<Y<u8> = u8>> Tag for W<C> {
            spec fn tag() -> int { 5 }
        }
        // Only the item bound of T::X shows that <B::X<u8> as U>::Y<u8> == u8
        proof fn test<B: T>() {
            assert(<W<B::X<u8>> as Tag>::tag() == 5);
        }
        proof fn test_fail<B: T>() {
            assert(<W<B::X<u8>> as Tag>::tag() == 6); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_equality_bound_datatype_param_through_arg verus_code! {
        trait T {
            type X<A>;
        }
        struct M<B: T<X<C> = u8>, C> {
            b: B,
            c: C,
        }
    } => Err(err) => assert_vir_error_msg(err, "must be declared `#[verifier::reject_recursive_types]` to be used in a non-positive position")
}

test_verify_one_file! {
    #[test] gat_equality_bound_datatype_param_ok verus_code! {
        trait T {
            type X<A>;
        }
        #[verifier::reject_recursive_types(C)]
        struct M<B: T<X<C> = u8>, C> {
            b: B,
            c: C,
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_equality_bound_recursive_datatype_through_arg verus_code! {
        trait T {
            type X<A>;
        }
        struct L<B: T<X<Box<L<B>>> = u8>> {
            b: B,
        }
    } => Err(err) => assert_vir_error_msg(err, "recursively uses type")
}

test_verify_one_file! {
    #[test] gat_external_trait_specification_type_unsupported verus_code! {
        #[verifier::external]
        trait T {
            type X<A>;
        }
        #[verifier::external_trait_specification]
        trait ExT {
            type ExternalTraitSpecificationFor: T;
            type X<A>;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support generic associated types in `external_trait_specification`")
}

test_verify_one_file! {
    #[test] gat_external_trait_specification_const_unsupported verus_code! {
        #[verifier::external]
        trait T {
            type X<const N: usize>;
        }
        #[verifier::external_trait_specification]
        trait ExT {
            type ExternalTraitSpecificationFor: T;
            type X<const N: usize>;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support generic associated types in `external_trait_specification`")
}

test_verify_one_file! {
    #[test] gat_external_trait_specification_lifetime_unsupported verus_code! {
        #[verifier::external]
        trait T {
            type X<'a>;
        }
        #[verifier::external_trait_specification]
        trait ExT {
            type ExternalTraitSpecificationFor: T;
            type X<'a>;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support generic associated types in `external_trait_specification`")
}

test_verify_one_file! {
    #[test] gat_impl_of_unverified_trait_no_ice code! {
        use vstd::prelude::*;
        pub trait T {
            type X<A>;
        }
        verus! {
            pub struct S;
            impl T for S {
                type X<A> = Vec<A>;
            }
            fn f(x: <S as T>::X<u8>) -> (r: usize)
                ensures r == x.len(),
            {
                x.len()
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_recursive_datatype_through_arg verus_code! {
        trait T {
            type X<A>;
        }
        struct S;
        impl T for S {
            type X<A> = spec_fn(A) -> bool;
        }
        struct L<B: T> {
            f: B::X<L<B>>,
        }
    } => Err(err) => assert_vir_error_msg(err, "in a non-positive position")
}

test_verify_one_file! {
    #[test] gat_recursive_datatype_ok verus_code! {
        use vstd::prelude::*;
        trait T {
            type X<A>;
        }
        struct L<B: T> {
            f: B::X<u8>,
            next: Option<Box<L<B>>>,
        }
        #[verifier::reject_recursive_types(C)]
        struct M<B: T, C> {
            f: B::X<C>,
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_datatype_param_through_arg verus_code! {
        trait T {
            type X<A>;
        }
        struct M<B: T, C> {
            f: B::X<C>,
        }
    } => Err(err) => assert_vir_error_msg(err, "must be declared `#[verifier::reject_recursive_types]` to be used in a non-positive position")
}

test_verify_one_file! {
    #[test] gat_own_bound_selects_recursive_impl verus_code! {
        // B::F<u64> needs impl Mirror for u64, whose Assoc mentions L
        trait Mirror {
            type Assoc;
        }
        trait G {
            type F<A: Mirror>;
        }
        impl G for u8 {
            type F<A: Mirror> = spec_fn(A::Assoc) -> bool;
        }
        impl Mirror for u64 {
            type Assoc = L<u8>;
        }
        struct L<B: G> {
            f: B::F<u64>,
        }
        spec fn diag(x: L<u8>) -> bool {
            !((x.f)(x))
        }
        proof fn russell_paradox()
            ensures false,
        {
            let b: L<u8> = L { f: |x: L<u8>| diag(x) };
            assert(diag(b) == !((b.f)(b)));
            assert((b.f)(b) == diag(b));
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_own_where_clause_selects_recursive_impl verus_code! {
        trait Mirror {
            type Assoc;
        }
        trait G {
            type F<A> where A: Mirror;
        }
        impl G for u8 {
            type F<A> = spec_fn(A::Assoc) -> bool where A: Mirror;
        }
        impl Mirror for u64 {
            type Assoc = L<u8>;
        }
        struct L<B: G> {
            f: B::F<u64>,
        }
        spec fn diag(x: L<u8>) -> bool {
            !((x.f)(x))
        }
        proof fn russell_paradox()
            ensures false,
        {
            let b: L<u8> = L { f: |x: L<u8>| diag(x) };
            assert(diag(b) == !((b.f)(b)));
            assert((b.f)(b) == diag(b));
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_const_own_where_clause_selects_recursive_impl verus_code! {
        trait Mirror {
            type Assoc;
        }
        struct K<const N: usize>;
        trait G {
            type F<const N: usize> where K<N>: Mirror;
        }
        impl G for u8 {
            type F<const N: usize> = spec_fn(<K<N> as Mirror>::Assoc) -> bool where K<N>: Mirror;
        }
        impl Mirror for K<3> {
            type Assoc = L<u8>;
        }
        struct L<B: G> {
            f: B::F<3>,
        }
        spec fn diag(x: L<u8>) -> bool {
            !((x.f)(x))
        }
        proof fn russell_paradox()
            ensures false,
        {
            let b: L<u8> = L { f: |x: L<u8>| diag(x) };
            assert(diag(b) == !((b.f)(b)));
            assert((b.f)(b) == diag(b));
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_own_bound_selects_recursive_impl_in_spec_fn verus_code! {
        // f uses impl Mirror for u64 through B::F<u64>, and Mirror for u64 calls f
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        trait G {
            type F<A: Mirror>: D;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        spec fn f<B: G>() -> int {
            <B::F<u64> as D>::d()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                f::<u8>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(f::<u8>() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == f::<u8>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_own_bound_generic_arg_recursive_impl verus_code! {
        // B::F<C> selects no impl, but L<u8, u64> needs impl Mirror for u64 for C: Mirror
        trait Mirror {
            type Assoc;
        }
        trait G {
            type F<A: Mirror>;
        }
        impl G for u8 {
            type F<A: Mirror> = spec_fn(A::Assoc) -> bool;
        }
        impl Mirror for u64 {
            type Assoc = L<u8, u64>;
        }
        #[verifier::reject_recursive_types(C)]
        struct L<B: G, C: Mirror> {
            f: B::F<C>,
        }
        spec fn diag(x: L<u8, u64>) -> bool {
            !((x.f)(x))
        }
        proof fn russell_paradox()
            ensures false,
        {
            let b: L<u8, u64> = L { f: |x: L<u8, u64>| diag(x) };
            assert(diag(b) == !((b.f)(b)));
            assert((b.f)(b) == diag(b));
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_own_bound_generic_arg_ok verus_code! {
        // M's B::F<C> selects no impl, so impl Mirror for u64 may mention M
        trait Mirror {
            type Assoc;
        }
        trait G {
            type F<A: Mirror>;
        }
        impl G for u8 {
            type F<A: Mirror> = spec_fn(A::Assoc) -> bool;
        }
        impl Mirror for u16 {
            type Assoc = u8;
        }
        impl Mirror for u64 {
            type Assoc = M<u8, u16>;
        }
        #[verifier::reject_recursive_types(C)]
        struct M<B: G, C: Mirror> {
            f: B::F<C>,
        }
        proof fn test(m: M<u8, u16>, x: <u64 as Mirror>::Assoc) {
            let f: spec_fn(u8) -> bool = m.f;
            let y: M<u8, u16> = x;
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_own_bound_selects_impl_ok verus_code! {
        trait Mirror {
            type Assoc;
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        trait G {
            type F<A: Mirror>: D;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        impl Mirror for u64 {
            type Assoc = u16;
            spec fn m() -> int {
                7
            }
        }
        struct M<B: G> {
            f: B::F<u64>,
        }
        spec fn f<B: G>() -> int {
            <B::F<u64> as D>::d()
        }
        proof fn test(m: M<u8>) {
            let w: W<u64> = m.f;
            assert(f::<u8>() == 7);
        }
        proof fn test_fail() {
            assert(f::<u8>() == 8); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_own_bound_in_trait_item_bound_selects_recursive_impl verus_code! {
        // T's item bound B::F<u64> needs impl Mirror for u64, which uses impl T<u8> for S
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait D2<X> {
            spec fn d2() -> int;
        }
        struct R;
        impl<X: D> D2<X> for R {
            spec fn d2() -> int {
                X::d()
            }
        }
        trait T<B: G> {
            type Q: D2<B::F<u64>>;
        }
        struct S;
        impl<B: G> T<B> for S {
            type Q = R;
        }
        spec fn h<X: T<u8>>() -> int {
            <X::Q as D2<<u8 as G>::F<u64>>>::d2()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                h::<S>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h::<S>() == <R as D2<W<u64>>>::d2());
            assert(<R as D2<W<u64>>>::d2() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == h::<S>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_own_bound_in_trait_item_bound_ok verus_code! {
        // impl Mirror for u64 does not use T, so T's dependency on it adds no cycle
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait D2<X> {
            spec fn d2() -> int;
        }
        struct R;
        impl<X: D> D2<X> for R {
            spec fn d2() -> int {
                X::d()
            }
        }
        trait T<B: G> {
            type Q: D2<B::F<u64>>;
        }
        struct S;
        impl<B: G> T<B> for S {
            type Q = R;
        }
        spec fn h<X: T<u8>>() -> int {
            <X::Q as D2<<u8 as G>::F<u64>>>::d2()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                5
            }
        }
        proof fn test()
            ensures h::<S>() == 5,
        {
            assert(h::<S>() == <R as D2<W<u64>>>::d2());
            assert(<R as D2<W<u64>>>::d2() == <W<u64> as D>::d());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_own_bound_in_assoc_type_value_selects_recursive_impl verus_code! {
        // Q = B::F<u64> needs impl Mirror for u64, which uses impl T for S<u8>
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait T {
            type Q: D;
        }
        struct S<B>(B);
        impl<B: G> T for S<B> {
            type Q = B::F<u64>;
        }
        spec fn h<X: T>() -> int {
            <X::Q as D>::d()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                h::<S<u8>>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h::<S<u8>>() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == h::<S<u8>>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_own_bound_in_impl_trait_arg_selects_recursive_impl verus_code! {
        // `impl Child<B::F<u64>> for Carrier<B>` selects `impl Mirror for u64`;
        // that impl calls through `Child<W<u64>> for Carrier<u8>`.
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait Parent<X> {
            spec fn value() -> int;
        }
        struct Carrier<B>(B);
        impl<B, X: D> Parent<X> for Carrier<B> {
            spec fn value() -> int {
                X::d()
            }
        }
        trait Child<X>: Parent<X> {}
        impl<B: G> Child<B::F<u64>> for Carrier<B> {}
        spec fn h<X: Child<W<u64>>>() -> int {
            <X as Parent<W<u64>>>::value()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                h::<Carrier<u8>>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h::<Carrier<u8>>() == <Carrier<u8> as Parent<W<u64>>>::value());
            assert(<Carrier<u8> as Parent<W<u64>>>::value() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == h::<Carrier<u8>>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_equality_bound_in_impl_where_clause_selects_recursive_impl verus_code! {
        // B: G<F<u64> = X> needs impl Mirror for u64, which uses impl T for S<u8>.
        // No type names B::F<u64>, since the equality replaces it with X.
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait T {
            type Q: D;
        }
        struct S<B>(B);
        impl<B: G<F<u64> = X>, X: D> T for S<B> {
            type Q = X;
        }
        spec fn h<Y: T>() -> int {
            <Y::Q as D>::d()
        }
        spec fn h2<B: G>() -> int {
            h::<S<B>>()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                h2::<u8>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h2::<u8>() == h::<S<u8>>());
            assert(h::<S<u8>>() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == h2::<u8>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_equality_bound_in_impl_where_clause_ok verus_code! {
        // impl Mirror for u64 does not use T, so the impl's dependency on it adds no cycle
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait T {
            type Q: D;
        }
        struct S<B>(B);
        impl<B: G<F<u64> = X>, X: D> T for S<B> {
            type Q = X;
        }
        spec fn h<Y: T>() -> int {
            <Y::Q as D>::d()
        }
        spec fn h2<B: G>() -> int {
            h::<S<B>>()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                5
            }
        }
        proof fn test()
            ensures h2::<u8>() == 5,
        {
            assert(h2::<u8>() == h::<S<u8>>());
            assert(h::<S<u8>>() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_equality_bound_trait_param_analog_recursive_impl verus_code! {
        // Non-GAT analog of gat_equality_bound_in_impl_where_clause_selects_recursive_impl,
        // with A: Mirror as a trait parameter bound
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G<A: Mirror> {
            type F: D;
        }
        impl G<u64> for u8 {
            type F = W<u64>;
        }
        trait T {
            type Q: D;
        }
        struct S<B>(B);
        impl<B: G<u64, F = X>, X: D> T for S<B> {
            type Q = X;
        }
        spec fn h<Y: T>() -> int {
            <Y::Q as D>::d()
        }
        spec fn h2<B: G<u64>>() -> int {
            h::<S<B>>()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                h2::<u8>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h2::<u8>() == h::<S<u8>>());
            assert(h::<S<u8>>() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == h2::<u8>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_equality_bound_in_assoc_type_item_bound_selects_recursive_impl verus_code! {
        // T::Q's item bound G<F<u64> = Self::R> needs impl Mirror for u64,
        // which uses impl T for S<u8>
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait T {
            type Q: G<F<u64> = Self::R>;
            type R: D;
        }
        struct S<B>(B);
        impl<B: G<F<u64> = X>, X: D> T for S<B> {
            type Q = B;
            type R = X;
        }
        spec fn h<Y: T>() -> int {
            <Y::R as D>::d()
        }
        spec fn h2<B: G>() -> int {
            h::<S<B>>()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                h2::<u8>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h2::<u8>() == h::<S<u8>>());
            assert(h::<S<u8>>() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == h2::<u8>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_equality_bound_in_selected_impl_selects_recursive_impl verus_code! {
        // Wr<S<B>>: T selects S<B>: K, whose equality bound needs impl Mirror for u64
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        trait G {
            type F<A: Mirror>: D;
        }
        impl G for u8 {
            type F<A: Mirror> = W<A>;
        }
        trait K {
            type Out: D;
        }
        struct S<B>(B);
        impl<B: G<F<u64> = X>, X: D> K for S<B> {
            type Out = X;
        }
        trait T {
            type Q: D;
        }
        struct Wr<Z>(Z);
        impl<Z: K> T for Wr<Z> {
            type Q = Z::Out;
        }
        spec fn h<Y: T>() -> int {
            <Y::Q as D>::d()
        }
        spec fn h2<B: G>() -> int {
            h::<Wr<S<B>>>()
        }
        impl Mirror for u64 {
            spec fn m() -> int {
                h2::<u8>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h2::<u8>() == h::<Wr<S<u8>>>());
            assert(h::<Wr<S<u8>>>() == <W<u64> as D>::d());
            assert(<W<u64> as D>::d() == u64::m());
            assert(u64::m() == h2::<u8>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_equality_bound_const_arg_selects_recursive_impl verus_code! {
        // B: G<F<3> = X> needs impl Mirror for K<3>, which uses impl T for S<u8>
        trait Mirror {
            spec fn m() -> int;
        }
        trait D {
            spec fn d() -> int;
        }
        struct W<A>(A);
        impl<A: Mirror> D for W<A> {
            spec fn d() -> int {
                A::m()
            }
        }
        struct K<const N: usize>;
        trait G {
            type F<const N: usize>: D where K<N>: Mirror;
        }
        impl G for u8 {
            type F<const N: usize> = W<K<N>> where K<N>: Mirror;
        }
        trait T {
            type Q: D;
        }
        struct S<B>(B);
        impl<B: G<F<3> = X>, X: D> T for S<B> {
            type Q = X;
        }
        spec fn h<Y: T>() -> int {
            <Y::Q as D>::d()
        }
        spec fn h2<B: G>() -> int {
            h::<S<B>>()
        }
        impl Mirror for K<3> {
            spec fn m() -> int {
                h2::<u8>() + 1
            }
        }
        proof fn loop_false()
            ensures false,
        {
            assert(h2::<u8>() == h::<S<u8>>());
            assert(h::<S<u8>>() == <W<K<3>> as D>::d());
            assert(<W<K<3>> as D>::d() == K::<3>::m());
            assert(K::<3>::m() == h2::<u8>() + 1);
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_equality_bound_in_impl_where_clause_selects_recursive_datatype verus_code! {
        // L<S<u8>>.f is X = <u8 as G>::F<u64> = spec_fn(L<S<u8>>) -> bool,
        // through impl Mirror for u64, which only the equality bound selects
        trait Mirror {
            type Assoc;
        }
        trait G {
            type F<A: Mirror>;
        }
        impl G for u8 {
            type F<A: Mirror> = spec_fn(A::Assoc) -> bool;
        }
        trait T {
            type Q;
        }
        struct S<B>(B);
        impl<B: G<F<u64> = X>, X> T for S<B> {
            type Q = X;
        }
        struct L<B: T> {
            f: B::Q,
        }
        impl Mirror for u64 {
            type Assoc = L<S<u8>>;
        }
        spec fn diag(x: L<S<u8>>) -> bool {
            !((x.f)(x))
        }
        proof fn russell_paradox()
            ensures false,
        {
            let b: L<S<u8>> = L { f: |x: L<S<u8>>| diag(x) };
            assert(diag(b) == !((b.f)(b)));
            assert((b.f)(b) == diag(b));
        }
    } => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_one_file! {
    #[test] gat_param_recursion_attribute verus_code! {
        trait T {
            type X<#[verifier::reject_recursive_types] A>;
        }
    } => Err(err) => assert_vir_error_msg(err, "the `accept_recursive_types`/`reject_recursive_types` attributes are not expected for this kind of item")
}

test_verify_one_file! {
    #[test] gat_prune_unused verus_code! {
        trait D {}
        trait T {
            type X<A>: D;
            type Y;
        }
        struct S;
        struct W<A>(A);
        impl<A> D for W<A> {}
        impl T for S {
            type X<A> = W<A>;
            type Y = u8;
        }
        proof fn test(y: <S as T>::Y) {
            assert(y < 256);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_prune_reached_via_bound verus_code! {
        trait D {
            spec fn d(&self) -> int;
            proof fn d_pos(&self)
                ensures self.d() > 0;
        }
        trait T {
            type X<A>: D;
        }
        spec fn get_d<B: D>(b: B) -> int {
            b.d()
        }
        proof fn test<B: T>(x: B::X<u8>) {
            x.d_pos();
            assert(get_d(x) > 0);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_future_bound_where_clause verus_code! {
        use vstd::prelude::*;
        trait RA {}
        impl RA for u8 {}
        trait T {
            type Fut<A>: core::future::Future<Output = u8> where A: RA;
            fn t<A: RA>(&self, a: A) -> Self::Fut<A>;
        }
        struct S;
        #[verifier::external_body]
        struct Ready;
        #[verifier::external]
        impl core::future::Future for Ready {
            type Output = u8;
            fn poll(
                self: core::pin::Pin<&mut Self>,
                _cx: &mut core::task::Context<'_>,
            ) -> core::task::Poll<u8> {
                core::task::Poll::Ready(3)
            }
        }
        impl T for S {
            type Fut<A> = Ready where A: RA;
            #[verifier::external_body]
            fn t<A: RA>(&self, a: A) -> Ready {
                Ready
            }
        }
        fn test<B: T>(b: &B) {
            let _f = b.t(1u8);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] gat_dyn_self_sized verus_code! {
        use vstd::prelude::*;
        trait D {
            spec fn d(&self) -> int;
        }
        impl D for u8 {
            spec fn d(&self) -> int { *self as int }
        }
        struct W<A>(A);
        impl<A: D> D for W<A> {
            spec fn d(&self) -> int { self.0.d() + 1 }
        }
        trait T {
            type X<A: D>: D where Self: Sized;
            type Y<A> where Self: Copy;
            spec fn b(&self) -> int;
            fn f(&self) -> (r: u8)
                ensures r as int == self.b();
        }
        #[derive(Clone, Copy)]
        struct S;
        impl T for S {
            type X<A: D> = W<A>;
            type Y<A> = A;
            spec fn b(&self) -> int { 3 }
            fn f(&self) -> (r: u8) { 3 }
        }
        spec fn get_d<B: T>(x: B::X<u8>) -> int {
            x.d()
        }
        fn test(s: &S) {
            let d: &dyn T = s;
            let r = d.f();
            assert(r == 3);
            assert(get_d::<S>(W(5u8)) == 6);
        }
        fn test_fail(d: &dyn T) {
            let r = d.f();
            assert(r == 3); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] gat_dyn_without_self_sized verus_code! {
        trait T {
            type X<A>;
            fn f(&self);
        }
        struct S;
        impl T for S {
            type X<A> = A;
            fn f(&self) {}
        }
        fn test(s: &S) {
            let d: &dyn T = s;
            d.f();
        }
    } => Err(err) => assert_rust_error_msg(err, "is not dyn compatible")
}

test_verify_crates! {
    #[test] gat_cross_crate [
        "a" => verus_code! {
            pub trait D {
                spec fn d(&self) -> int;
                proof fn d_pos(&self)
                    ensures self.d() > 0;
            }
            pub trait T {
                type X<A>: D;
                spec fn mk<A>(a: A) -> Self::X<A>;
            }
            pub struct W<A>(pub A);
            impl<A> D for W<A> {
                open spec fn d(&self) -> int { 1 }
                proof fn d_pos(&self) {}
            }
            pub struct S;
            impl T for S {
                type X<A> = W<A>;
                open spec fn mk<A>(a: A) -> W<A> { W(a) }
            }
        },
        "b" => verus_code! {
            use a::*;
            pub struct S2;
            impl T for S2 {
                type X<A> = W<(A, A)>;
                open spec fn mk<A>(a: A) -> W<(A, A)> { W((a, a)) }
            }
            proof fn test<B: T>(x: B::X<u8>) {
                x.d_pos();
                assert(x.d() > 0);
            }
            proof fn test_impls() {
                assert(S::mk(3u8).0 == 3);
                assert(S2::mk(3u8).0 == (3u8, 3u8));
            }
            proof fn test_fail() {
                assert(S2::mk(3u8).0.0 == 4); // FAILS
            }
        },
    ] => Err(err) => assert_one_fails(err)
}

test_verify_crates! {
    #[test] gat_equality_bound_cross_crate [
        "a" => verus_code! {
            pub trait T<P> {
                type X<A, const N: usize>;
            }
            pub struct S;
            impl T<u8> for S {
                type X<A, const N: usize> = (A, u16);
            }
            pub trait Tag {
                spec fn tag() -> int;
            }
            pub struct W<B>(pub B);
            impl<B: T<u8, X<bool, 3> = (bool, u16)>> Tag for W<B> {
                open spec fn tag() -> int { 5 }
            }
            pub open spec fn get<B: T<u8, X<bool, 3> = (bool, u16)>>(x: B::X<bool, 3>) -> u16 {
                x.1
            }
        },
        "b" => verus_code! {
            use a::*;
            proof fn test<B: T<u8, X<bool, 3> = (bool, u16)>>() {
                assert(get::<S>((true, 4u16)) == 4);
                assert(<W<B> as Tag>::tag() == 5);
                assert(<W<S> as Tag>::tag() == 5);
            }
            proof fn test_fail() {
                assert(<W<S> as Tag>::tag() == 6); // FAILS
            }
        },
    ] => Err(err) => assert_one_fails(err)
}

test_verify_crates! {
    #[test] gat_own_bound_selects_recursive_impl_cross_crate [
        "a" => verus_code! {
            pub trait Mirror {
                type Assoc;
            }
            pub trait G {
                type F<A: Mirror>;
            }
            impl G for u8 {
                type F<A: Mirror> = spec_fn(A::Assoc) -> bool;
            }
        },
        "b" => verus_code! {
            use a::*;
            pub struct K;
            impl Mirror for K {
                type Assoc = L<u8>;
            }
            pub struct L<B: G> {
                pub f: B::F<K>,
            }
            spec fn diag(x: L<u8>) -> bool {
                !((x.f)(x))
            }
            proof fn russell_paradox()
                ensures false,
            {
                let b: L<u8> = L { f: |x: L<u8>| diag(x) };
                assert(diag(b) == !((b.f)(b)));
                assert((b.f)(b) == diag(b));
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_crates! {
    #[test] gat_own_bound_selects_recursive_blanket_impl_cross_crate [
        "a" => verus_code! {
            pub trait Holder {
                type H;
            }
            pub trait Mirror {
                type Assoc;
            }
            pub struct Wrap<X>(pub X);
            impl<X: Holder> Mirror for Wrap<X> {
                type Assoc = X::H;
            }
            pub trait G {
                type F<A: Mirror>;
            }
            impl G for u8 {
                type F<A: Mirror> = spec_fn(A::Assoc) -> bool;
            }
        },
        "b" => verus_code! {
            use a::*;
            // B::F<Wrap<K>> needs a's impl Mirror for Wrap<X>, which needs impl Holder for K
            pub struct K;
            impl Holder for K {
                type H = L<u8>;
            }
            pub struct L<B: G> {
                pub f: B::F<Wrap<K>>,
            }
            spec fn diag(x: L<u8>) -> bool {
                !((x.f)(x))
            }
            proof fn russell_paradox()
                ensures false,
            {
                let b: L<u8> = L { f: |x: L<u8>| diag(x) };
                assert(diag(b) == !((b.f)(b)));
                assert((b.f)(b) == diag(b));
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

test_verify_crates! {
    #[test] gat_equality_bound_selects_recursive_blanket_impl_cross_crate [
        "a" => verus_code! {
            pub trait Mirror {
                spec fn m() -> int;
            }
            pub trait D {
                spec fn d() -> int;
            }
            pub struct W<A>(pub A);
            impl<A: Mirror> D for W<A> {
                open spec fn d() -> int {
                    A::m()
                }
            }
            pub trait G {
                type F<A: Mirror>: D;
            }
            impl G for u8 {
                type F<A: Mirror> = W<A>;
            }
            pub trait Holder {
                spec fn hv() -> int;
            }
            pub struct Wrap<A>(pub A);
            impl<A: Holder> Mirror for Wrap<A> {
                open spec fn m() -> int {
                    A::hv()
                }
            }
            pub trait T {
                type Q: D;
            }
            pub open spec fn h<Y: T>() -> int {
                <Y::Q as D>::d()
            }
        },
        "b" => verus_code! {
            use a::*;
            // B: G<F<Wrap<L>> = X> needs a's impl Mirror for Wrap<A>, which needs impl Holder for L
            pub struct L;
            pub struct S<B>(B);
            impl<B: G<F<Wrap<L>> = X>, X: D> T for S<B> {
                type Q = X;
            }
            pub open spec fn h2<B: G>() -> int {
                h::<S<B>>()
            }
            impl Holder for L {
                open spec fn hv() -> int {
                    h2::<u8>() + 1
                }
            }
            proof fn loop_false()
                ensures false,
            {
                assert(h2::<u8>() == h::<S<u8>>());
                assert(h::<S<u8>>() == <W<Wrap<L>> as D>::d());
                assert(<W<Wrap<L>> as D>::d() == Wrap::<L>::m());
                assert(Wrap::<L>::m() == L::hv());
                assert(L::hv() == h2::<u8>() + 1);
            }
        },
    ] => Err(err) => assert_vir_error_msg(err, "found a cyclic self-reference in a definition")
}

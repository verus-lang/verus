#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] rc_arc verus_code! {
        use std::rc::Rc;
        use std::sync::Arc;
        use vstd::*;
        use vstd::prelude::*;

        fn foo() {
            let x = Rc::new(5);
            assert(*x == 5) by {}

            let x1 = x.clone();
            assert(*x1 == 5) by {}

            let y = Arc::new(5);
            assert(*y == 5) by {}

            let y1 = y.clone();
            assert(*y1 == 5) by {}
        }

        pub struct NotClone { pub n: u64 }

        // Rc and Arc inherit the default clone_from; with clone specified as identity,
        // the destination ends up equal to the source. One receiver per path:
        // a direct call for Rc, call_ensures reflection for Arc.
        fn rc_clone_from(dest: &mut Rc<NotClone>, source: &Rc<NotClone>)
            ensures *final(dest) == *source,
        {
            dest.clone_from(source);
        }

        proof fn arc_clone_from_contract(dest: &mut Arc<NotClone>, source: &Arc<NotClone>)
            requires call_ensures(Arc::<NotClone>::clone_from, (dest, source), ()),
            ensures *final(dest) == *source,
        {}

        // Direct clone calls are still the identity, without unwinding.
        fn clone_no_unwind(x: &Arc<u64>, y: &Rc<u64>) -> (r: (Arc<u64>, Rc<u64>))
            ensures r.0 == x, r.1 == y,
            no_unwind
        {
            (x.clone(), y.clone())
        }

        // Container clone specs relate elements with `cloned`, which uses the Rc and
        // Arc clone specs.
        fn clone_containers(o: Option<Rc<u64>>, v: Vec<Arc<u64>>) {
            let o2 = o.clone();
            assert(o2 == o);
            let v2 = v.clone();
            assert(v2@ =~= v@);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] smart_ptr_cmp verus_code! {
        use std::rc::Rc;
        use std::sync::Arc;
        use core::cmp::Ordering;
        use vstd::prelude::*;
        use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq, obeys_cmp_deep_eq};
        use vstd::laws_eq::{obeys_eq, obeys_concrete_eq, obeys_view_eq, obeys_deep_eq};
        use vstd::std_specs::cmp::PartialEqSpec;

        proof fn laws_concrete()
            ensures
                obeys_cmp::<Rc<Box<(u8, u64)>>>(),
                obeys_eq::<Arc<bool>>(),
        {}

        proof fn laws_cmp_generic<T: Ord>()
            requires
                obeys_cmp::<T>(),
            ensures
                obeys_cmp::<Box<T>>(),
                obeys_cmp::<Rc<T>>(),
                obeys_cmp::<Arc<T>>(),
        {}

        proof fn laws_cmp_concrete_eq<T: Ord>()
            requires
                obeys_cmp_concrete_eq::<T>(),
            ensures
                obeys_cmp_concrete_eq::<Rc<T>>(),
        {}

        proof fn laws_cmp_deep_eq<T: Ord + DeepView>()
            requires
                obeys_cmp_deep_eq::<T>(),
            ensures
                obeys_cmp_deep_eq::<Rc<T>>(),
        {}

        proof fn laws_eq<T: PartialEq>()
            requires
                obeys_eq::<T>(),
            ensures
                obeys_eq::<Box<T>>(),
        {}

        proof fn laws_eq_reflexive<T: PartialEq>()
            requires
                obeys_eq::<T>(),
                forall|x: T| #[trigger] x.eq_spec(&x),
            ensures
                obeys_eq::<Rc<T>>(),
                obeys_eq::<Arc<T>>(),
        {}

        proof fn laws_concrete_eq<T: PartialEq>()
            requires
                obeys_concrete_eq::<T>(),
            ensures
                obeys_concrete_eq::<Rc<T>>(),
        {}

        proof fn laws_view_eq<T: PartialEq + View>()
            requires
                obeys_view_eq::<T>(),
            ensures
                obeys_view_eq::<Rc<T>>(),
        {}

        proof fn laws_deep_eq<T: PartialEq + DeepView>()
            requires
                obeys_deep_eq::<T>(),
            ensures
                obeys_deep_eq::<Rc<T>>(),
        {}

        fn compare_rc() {
            let a = Rc::new(3u64);
            let b = Rc::new(4u64);
            let c = a.clone();
            let r = a == c;
            assert(r);
            let r = a != b;
            assert(r);
            let r = a < b;
            assert(r);
            let r = a <= c;
            assert(r);
            let r = a > b;
            assert(!r);
            let r = b >= a;
            assert(r);
            let r = a.partial_cmp(&b);
            assert(r == Some(Ordering::Less));
            let r = b.cmp(&a);
            assert(r == Ordering::Greater);
        }

        fn compare_arc_box() {
            let a = Arc::new(3u64);
            let b = Arc::new(3u64);
            let r = a == b;
            assert(r);
            let c = Box::new(3u64);
            let d = Box::new(4u64);
            let r = c == d;
            assert(!r);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] arc_slice_deref_and_as_ref verus_code! {
        use std::sync::Arc;
        use vstd::prelude::*;

        fn test() {
            let v: Vec<u32> = vec![1, 2, 3];
            let a: Arc<[u32]> = Arc::from(v);

            assert(a@ == seq![1u32, 2, 3]);
            assert(a.len() == 3);
            assert(a[0] == 1);

            let r: &[u32] = a.as_ref();
            assert(r@ == seq![1u32, 2, 3]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] arc_slice_from_slice_clones verus_code! {
        use std::sync::Arc;
        use vstd::prelude::*;

        fn test() {
            let s: [u32; 2] = [10, 20];
            let a: Arc<[u32]> = Arc::from(&s[..]);

            assert(a@.len() == 2);
            assert(a[0] == 10);
            assert(a[1] == 20);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rc_slice_deref_and_as_ref verus_code! {
        use std::rc::Rc;
        use vstd::prelude::*;

        fn test() {
            let v: Vec<u32> = vec![1, 2, 3];
            let a: Rc<[u32]> = Rc::from(v);

            assert(a@ == seq![1u32, 2, 3]);
            assert(a.len() == 3);
            assert(a[0] == 1);

            let r: &[u32] = a.as_ref();
            assert(r@ == seq![1u32, 2, 3]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] rc_slice_from_slice_clones verus_code! {
        use std::rc::Rc;
        use vstd::prelude::*;

        fn test() {
            let s: [u32; 2] = [10, 20];
            let a: Rc<[u32]> = Rc::from(&s[..]);

            assert(a@.len() == 2);
            assert(a[0] == 10);
            assert(a[1] == 20);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] smart_ptr_eq_needs_reflexivity verus_code! {
        use std::rc::Rc;
        use std::sync::Arc;
        use vstd::prelude::*;

        // With `Never: Eq`, std's Rc::eq and Arc::eq return true for a shared allocation
        // (see shared_ptr_eq_skips_irreflexive_eq), so the specs must not say it's false.
        pub struct Never;
        impl PartialEq for Never {
            fn eq(&self, other: &Self) -> (r: bool)
                ensures !r,
            {
                false
            }
        }
        impl Eq for Never {}
        impl vstd::std_specs::cmp::PartialEqSpecImpl for Never {
            open spec fn obeys_eq_spec() -> bool { true }
            open spec fn eq_spec(&self, other: &Never) -> bool { false }
        }

        fn rc_shared_allocation(a: Rc<Never>) {
            let b = a.clone();
            let r = a == b;
            assert(!r); // FAILS
        }

        fn arc_shared_allocation(a: Arc<Never>) {
            let b = a.clone();
            let r = a == b;
            assert(!r); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

#[test]
fn shared_ptr_eq_skips_irreflexive_eq() {
    struct Never;
    impl PartialEq for Never {
        fn eq(&self, _other: &Self) -> bool {
            false
        }
    }
    impl Eq for Never {}
    let a = std::rc::Rc::new(Never);
    assert!(a == a.clone());
    let b = std::sync::Arc::new(Never);
    assert!(b == b.clone());
    // Box always calls T::eq.
    let c = Box::new(Never);
    assert!(!(c == c));
}

test_verify_one_file! {
    #[test] ref_clone verus_code! {
        struct X { }

        fn test2(x: &X) { }

        fn test(x: &X) {
            // Since X is not clone, Rust resolves this to a clone of the reference type &X
            // So this is basically the same as `let y = x;`
            let y = x.clone();
            assert(x == y);
            test2(y);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] try_from_self verus_code! {
        use vstd::prelude::*;

        fn main() {
            let n: i64 = 42;
            let m: i64 = n.try_into().unwrap();
            assert(m == 42);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] external_clone_fail verus_code! {
        // Make sure the support for &X clone doesn't mistakenly trigger in other situations

        struct X { }

        #[verifier(external)]
        impl Clone for X {
            fn clone(&self) -> Self {
                X { }
            }
        }

        fn foo(x: &X) {
            let y = x.clone();
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use function `test_crate::X::clone` which is ignored")
}

test_verify_one_file! {
    #[test] box_new verus_code! {
        use vstd::*;

        fn foo() {
            let x: Box<u32> = Box::new(5);
            assert(*x == 5);
        }
    } => Ok(())
}

// Indexing into vec

test_verify_one_file! {
    #[test] index_vec_out_of_bounds verus_code! {
        use vstd::*;

        fn stuff<T>(v: Vec<T>) {
            let x = &v[0]; // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] index_vec_out_of_bounds2 verus_code! {
        use vstd::*;

        fn stuff<T>(v: &Vec<T>) {
            let x = &v[0]; // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] index_vec_out_of_bounds3 verus_code! {
        use vstd::*;

        fn stuff<T>(v: &Vec<T>) {
            let x = v[0]; // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] index_vec_in_bounds verus_code! {
        use vstd::*;

        fn stuff(v: &Vec<u8>)
            requires v.len() > 0,
        {
            let a = v[0] < v[0];
            assert(a == false);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] index_vec_in_bounds2 verus_code! {
        use vstd::prelude::*;

        fn stuff(v: &mut Vec<u8>)
            requires old(v).len() > 0,
        {
            let a = v[0];
            v[0] = a;
            let mut v2: Vec<u8> = vec![0];
            v2[0] = a;
            assert(a == v.view().index(0));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] index_vec_in_bounds3 verus_code! {
        use vstd::prelude::*;

        fn stuff(v: &mut Vec<u8>)
            requires old(v).len() > 0,
        {
            let a = &v[0];
            assert(*a == v.view().index(0));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] index_vec_move_error verus_code! {
        use vstd::*;

        fn stuff<T>(v: Vec<T>) {
            let x = v[0];
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of index of `std::vec::Vec<T>`")
}

test_verify_one_file! {
    #[test] index_vec_move_error2 verus_code! {
        use vstd::*;

        fn stuff<T>(v: &mut Vec<T>) {
            let x = v[0];
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of index of `std::vec::Vec<T>`")
}

test_verify_one_file! {
    #[test] unsigned_wrapping_mul verus_code! {
        use vstd::*;

        fn test() {
            let i = 255u16.wrapping_mul(253);
            assert(i == 64515);

            let i = 256u16.wrapping_mul(256);
            assert(i == 0);

            let i = 257u16.wrapping_mul(259);
            assert(i == 1027);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] unsigned_saturating_mul verus_code! {
        use vstd::*;

        fn test() {
            let i = 10u64.saturating_mul(20);
            assert(i == 200);

            let i = 0u64.saturating_mul(u64::MAX);
            assert(i == 0);

            let i = u64::MAX.saturating_mul(2);
            assert(i == u64::MAX);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] signed_wrapping_mul verus_code! {
        use vstd::*;

        fn test() {
            let i = (1000 as i64).wrapping_mul(2000);
            assert(i == 2000000);

            let i = (1000 as i64).wrapping_mul(-2000);
            assert(i == -2000000);

            let i = (12345678901 as i64).wrapping_mul(45678912301);
            assert(i == -7911882469911038895);

            let i = (92345678901 as i64).wrapping_mul(175678912301);
            assert(i == 8500384234389190737);

            let i = (12 as i64).wrapping_mul(2305843009213693952);
            assert(i == -9223372036854775808);

            assert(false); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] wrapping_shift verus_code! {
        use vstd::wrapping::{u32_specs, i32_specs, u16_specs, i8_specs};
        proof fn test() by (bit_vector)
            ensures
                u16_specs::wrapping_shr(u16::MAX, 1) == 0x7fffu16,
                u16_specs::wrapping_shr(42u16, 16) == 42u16,
                u16_specs::wrapping_shr(u16_specs::wrapping_shr(42u16, 1), 15) == 0u16,
                u16_specs::wrapping_shr(10u16, 1025) == 5u16,
                i32_specs::wrapping_shr(-1i32, 5) == -1i32,
                i32_specs::wrapping_shl(1i32, 31) == i32::MIN,
                i8_specs::wrapping_shl(i8::MIN, 1) == 0i8,
                i8_specs::wrapping_shl(-1i8, 7) == i8::MIN,
                forall|x: u32, k: u32| #[trigger] u32_specs::wrapping_shl(x, k) == u32_specs::wrapping_shl(x, k % 32),
                forall|x: u32| #[trigger] u32_specs::wrapping_shl(x, 0) == x,
                forall|k: u32| #[trigger] i32_specs::wrapping_shr(-1i32, k) == -1i32,
        {}
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] question_mark_option ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::*;

        fn test() -> (res: Option<u32>)
            ensures res.is_none()
        {
            let x: Option<u8> = None;
            let y = x?;

            assert(false);
            return None;
        }

        fn test2() -> (res: Option<u32>)
        {
            let x: Option<u8> = Some(5);
            let y = x?;

            assert(false); // FAILS
            return None;
        }

        fn test3() -> (res: Option<u32>)
            ensures res.is_some(),
        {
            let x: Option<u8> = None;
            let y = x?; // FAILS

            return Some(13);
        }

        fn test4() -> (res: Option<u32>)
            ensures false,
        {
            let x: Option<u8> = Some(12);
            let y = x?;

            assert(y == 12);

            loop { }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] question_mark_result ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::*;

        fn test() -> (res: Result<u32, bool>)
            ensures res == Err(false),
        {
            let x: Result<u8, bool> = Err(false);
            let y = x?;

            assert(false);
            return Err(true);
        }

        fn test2() -> (res: Result<u32, bool>)
        {
            let x: Result<u8, bool> = Ok(5);
            let y = x?;

            assert(false); // FAILS
            return Err(false);
        }

        fn test3() -> (res: Result<u32, bool>)
            ensures res.is_ok(),
        {
            let x: Result<u8, bool> = Err(false);
            let y = x?; // FAILS

            return Ok(13);
        }

        fn test4() -> (res: Result<u32, bool>)
            ensures false,
        {
            let x: Result<u8, bool> = Ok(12);
            let y = x?;

            assert(y == 12);

            loop { }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] question_mark_result_uses_from_spec verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::convert::FromSpecImpl;

        pub struct ConvertedError {
            pub code: u16,
            pub converted: bool,
        }

        impl From<u8> for ConvertedError {
            fn from(value: u8) -> Self {
                ConvertedError { code: value as u16, converted: true }
            }
        }

        impl FromSpecImpl<u8> for ConvertedError {
            open spec fn obeys_from_spec() -> bool {
                true
            }

            open spec fn from_spec(value: u8) -> Self {
                ConvertedError { code: value as u16, converted: true }
            }
        }

        fn test(value: u8) -> (res: Result<(), ConvertedError>)
            ensures
                res == Err(ConvertedError { code: value as u16, converted: true }),
        {
            let input: Result<(), u8> = Err(value);
            input?;
            Ok(())
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] clone_for_std_types verus_code! {
        use vstd::*;
        use vstd::prelude::*;
        use std::collections::VecDeque;

        fn test_bool(v: bool) {
            let w = v.clone();
            assert(w == v);
        }

        fn test_bool_vec(v: Vec<bool>) {
            let w = v.clone();
            assert(w@ =~= v@);
        }

        fn test_char(v: char) {
            let w = v.clone();
            assert(w == v);
        }

        fn test_char_vec(v: Vec<char>) {
            let w = v.clone();
            assert(w@ =~= v@);
        }

        struct Y { }

        fn test_vec_ref(v: Vec<&Y>) {
            let w = v.clone();
            assert(w@ =~= v@);
        }

        struct X { i: u64 }

        impl Clone for X {
            fn clone(&self) -> Self { X { i: 0 } }
        }

        fn test_vec_fail(v: Vec<X>)
            requires v.len() >= 1,
        {
            let w = v.clone();
            assert(v[0] == w[0]); // FAILS
        }

        fn test_vec_deep_view() {
            let mut v1: Vec<u8> = Vec::new();
            v1.push(3);
            v1.push(4);
            let c1 = v1.clone();
            let ghost g1 = c1@ == v1@;
            assert(g1);
            let mut v2: Vec<Vec<u8>> = Vec::new();
            v2.push(v1.clone());
            v2.push(v1.clone());
            let c2 = v2.clone();
            let ghost g2 = c2.deep_view() == v2.deep_view();
            assert(g2);
            assert(c2@ == v2@); // FAILS
        }

        fn test_vec_deep_view_char() {
            let mut v1: Vec<char> = Vec::new();
            v1.push('a');
            v1.push('b');
            let c1 = v1.clone();
            let ghost g1 = c1@ == v1@;
            assert(g1);
            let mut v2: Vec<Vec<char>> = Vec::new();
            v2.push(v1.clone());
            v2.push(v1.clone());
            let c2 = v2.clone();
            let ghost g2 = c2.deep_view() == v2.deep_view();
            assert(g2);
            assert(c2@ == v2@); // FAILS
        }

        fn test_slice_deep_view(a1: &[Vec<u8>], a2: &[Vec<u8>])
            requires
                a1.len() == 1,
                a2.len() == 1,
                a1[0].len() == 1,
                a2[0].len() == 1,
                a1[0][0] == 10,
                a2[0][0] == 10,
            ensures
                a1.deep_view() == a2.deep_view(),
        {
            assert(a1.deep_view() =~~= a2.deep_view()); // TODO: get rid of this?
        }

        fn test_array_deep_view(a1: &[Vec<u8>; 1], a2: &[Vec<u8>; 1])
            requires
                a1[0].len() == 1,
                a2[0].len() == 1,
                a1[0][0] == 10,
                a2[0][0] == 10,
            ensures
                a1.deep_view() == a2.deep_view(),
        {
            assert(a1.deep_view() =~~= a2.deep_view()); // TODO: get rid of this?
        }

        fn clone_from_primitives() {
            let mut n = 1u64;
            n.clone_from(&7);
            assert(n == 7);
        }

        proof fn clone_from_primitive_contract(dest: &mut u64, source: &u64)
            requires call_ensures(u64::clone_from, (dest, source), ()),
            ensures *final(dest) == *source,
        {}

        fn clone_from_deque(dest: &mut VecDeque<u64>, source: &VecDeque<u64>)
            ensures final(dest)@ == source@,
        {
            dest.clone_from(source);
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] vec_macro verus_code! {
        use vstd::*;
        use vstd::prelude::*;

        fn test() {
            let v = vec![7, 8, 9];
            assert(v.len() == 3);
            assert(v[0] == 7);
            assert(v[1] == 8);
            assert(v[2] == 9);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] clone_from_defaults verus_code! {
        use vstd::prelude::*;

        pub struct Value { pub n: u64 }
        impl Clone for Value {
            fn clone(&self) -> (result: Self)
                ensures result.n == self.n,
            {
                Value { n: self.n }
            }
        }

        fn inherited(dest: &mut Value, source: &Value)
            ensures final(dest).n == source.n,
        {
            Clone::clone_from(dest, source);
        }

        proof fn inherited_contract(dest: &mut Value, source: &Value)
            requires call_ensures(Value::clone_from, (dest, source), ()),
            ensures final(dest).n == source.n,
        {}

        #[derive(Clone)]
        pub struct P {
            pub x: u8,
        }

        fn derived_clone_from(dest: &mut P, source: &P) {
            dest.clone_from(source);
            proof {
                assert(call_ensures(P::clone, (source,), *dest));
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] generic_clone_from_has_no_clone_equivalence verus_code! {
        use vstd::prelude::*;

        fn test<T: Clone>(dest: &mut T, source: &T) {
            dest.clone_from(source);
            assert(cloned::<T>(*source, *dest)); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] clone_from_overrides verus_code! {
        use vstd::prelude::*;

        // With a handwritten Clone, Copy does not stop Vec from calling the
        // clone_from override on reused elements.
        #[derive(Copy)]
        pub struct Value { pub n: u64 }
        impl Clone for Value {
            fn clone(&self) -> (result: Self)
                ensures result.n == self.n,
            {
                Value { n: self.n }
            }

            fn clone_from(&mut self, source: &Self)
                ensures final(self).n == 0,
            {
                self.n = 0;
            }
        }

        fn local_override() {
            let source = Value { n: 7 };
            let mut dest = Value { n: 1 };
            dest.clone_from(&source);
            assert(dest.n == 0);
            assert(dest.n == 7); // FAILS
        }

        proof fn override_contract(dest: &mut Box<Value>, source: &Box<Value>)
            requires call_ensures(Box::<Value>::clone_from, (dest, source), ()),
            ensures (**final(dest)).n == 0,
        {}

        // The (Some, Some) arm routes through the element's clone_from override.
        // (option.rs::clone_from_uses_previous_destination covers the positive side.)
        fn option_override() {
            let source = Some(Value { n: 7 });
            let mut dest = Some(Value { n: 1 });
            dest.clone_from(&source);
            assert(dest.unwrap().n == 7); // FAILS
        }

        fn vec_override() {
            let mut dest = vec![Value { n: 1 }];
            let source = vec![Value { n: 7 }, Value { n: 8 }];
            dest.clone_from(&source);
            assert(dest.len() == 2);
            assert(dest[0].n == 0 || dest[0] == source[0]);
            assert(dest[1].n == 8);
            assert(dest[0].n == 7); // FAILS
        }

        fn box_override(dest: &mut Box<Value>, source: &Box<Value>) {
            dest.clone_from(source);
            assert((**dest).n == 0);
            assert(cloned::<Value>(**source, **dest)); // FAILS
        }
    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file! {
    #[test] box_globals_no_trait_conflict verus_code! {
        use vstd::*;
        use core::alloc::Allocator;

        trait Tr {
            spec fn some_int() -> int;
        }

        spec fn some_int0<A: Allocator>() -> int;

        spec fn some_int<A: Allocator>(b: Box<u8, A>) -> int {
            some_int0::<A>()
        }

        proof fn test<A: Allocator>(b: Box<u8, A>, c: Box<u8>)
            requires *b == *c
        {
            assert(some_int(b) == some_int(c)); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] phantom_data_is_unit verus_code! {
        use core::marker::PhantomData;
        use vstd::prelude::*;

        proof fn stuff(a: PhantomData<u64>, b: PhantomData<u64>) {
            assert(a == b);
            assert(a == PhantomData::<u64>);
        }

        fn stuff2(a: PhantomData<u64>, b: PhantomData<u64>) {
            assert(a == b);
            let z = PhantomData::<u64>;
            assert(a == z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] box_clone verus_code! {
        use vstd::*;

        fn test(a: Box<u8>) {
            let b = a.clone();
            assert(a == b);
        }

        fn test2<T: Clone>(a: Box<T>) {
            let b = a.clone();
            assert(a == b); // FAILS
        }

        fn test3<T: Clone>(a: Box<T>) {
            let b = a.clone();
            assert(call_ensures(T::clone, (&*a,), *b) || a == b);
        }

        fn test3_fails<T: Clone>(a: Box<T>) {
            let b = a.clone();
            assert(call_ensures(T::clone, (&*a,), *b)); // FAILS
        }

        pub struct X { pub i: u64 }

        impl Clone for X {
            fn clone(&self) -> (res: Self)
                ensures res == (X { i: 5 }),
            {
                X { i: 5 }
            }
        }

        fn test4(a: Box<X>) {
            let b = a.clone();
            assert(a == b); // FAILS
        }

        fn test5(a: Box<X>) {
            let b = a.clone();
            assert(*b == X { i: 5 } || b == a);
        }

        fn clone_from_box(dest: &mut Box<u64>, source: &Box<u64>)
            ensures **final(dest) == **source,
        {
            dest.clone_from(source);
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    #[test] derived_unit_clone ["--no-external-by-default"] => verus_code! {
        use vstd::prelude::*;

        #[derive(Clone)]
        #[verifier::allow(autoderive_clone_without_spec)]
        struct Token {
            _priv: (),
        }

        fn demo() {
            let token = Token { _priv: () };
            let _copy = token.clone();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] tuple_clone_not_supported verus_code! {
        use vstd::*;

        fn stuff(a: (u8, u8)) {
            let b = a.clone();
            assert(a == b); // FAILS
        }

        fn clone_from_tuple(dest: &mut (u64, bool), source: &(u64, bool)) {
            dest.clone_from(source);
        }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "compiler-generated `Clone` implementations",
        "compiler-generated `Clone` implementations",
    ])
}

test_verify_one_file_with_options! {
    #[test] derive_copy ["--no-external-by-default"] => verus_code! {
        use vstd::*;

        // When an auto-derived impl is produced, it doesn't get the verus_macro attribute.
        // However, this test case does not use --external-by-default, so verus will
        // process the derived impls anyway.

        #[derive(Clone, Copy)]
        struct X {
            u: u64,
        }

        fn test(x: X) {
            let a = x;
            let b = x;
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] derive_copy_external_by_default verus_code! {
        use vstd::*;

        // When an auto-derived impl is produced, it doesn't get the verus_macro attribute.
        // Since this test case uses --external-by-default, these derived impls do not
        // get processed.

        #[derive(Clone, Copy)]
        struct X {
            u: u64,
        }

        fn test(x: X) {
            let a = x;
            let b = x;
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] external_derive_attr ["--no-external-by-default"] => verus_code! {
        #[derive(Clone, Copy)]
        #[verifier::external_derive]
        struct X {
            u: u64,
        }

        fn test(x: X) {
            let a = x.clone();
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use function `test_crate::X::clone` which is ignored")
}

test_verify_one_file_with_options! {
    #[test] external_derive_attr_list ["--no-external-by-default"] => verus_code! {
        #[derive(Clone, Copy)]
        #[verifier::external_derive(Clone)]
        struct X {
            u: u64,
        }

        fn test(x: X) {
            let a = x.clone();
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use function `test_crate::X::clone` which is ignored")
}

test_verify_one_file_with_options! {
    #[test] external_derive_attr_stacked ["--no-external-by-default"] => verus_code! {
        #[derive(Clone, PartialEq, Copy)]
        #[verifier::external_derive(Clone)]
        #[verifier::external_derive(PartialEq)]
        struct X {
            u: u64,
        }

        fn test(x: X) {
            let a = x.clone();
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use function `test_crate::X::clone` which is ignored")
}

test_verify_one_file! {
    #[test] vec_index_nounwind verus_code! {
        use vstd::*;

        fn test(v: Vec<u64>)
            requires v.len() > 5,
            no_unwind
        {
            let x = v[0];
            let mut v = v;
            v[1] = 4;
            let l = v.len();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] vec_from_elem verus_code! {
        use vstd::prelude::*;

        #[derive(Debug)]
        pub struct X {
            pub u: u64
        }

        impl Clone for X {
            fn clone(&self) -> (s: Self)
                ensures s.u == (if self.u < 1000 { self.u + 1 } else { 1000 })
            {
                X { u: if self.u < 1000 { self.u + 1 } else { 1000 } }
            }
        }

        fn test1() {
            let x = X { u: 0 };
            let v = vec![x; 4];
            assert(v.len() == 4);
            assert(v@[0].u == 0 || v@[0].u == 1);
            assert(v@[1].u == 0 || v@[1].u == 1);
            assert(v@[2].u == 0 || v@[2].u == 1);
            assert(v@[3].u == 0 || v@[3].u == 1);
        }

        fn test2() {
            let x = X { u: 0 };
            let v = vec![x; 4];
            assert(v.len() == 4);
            assert(v@[0].u == 0); // FAILS
        }

        fn test3() {
            let x = X { u: 0 };
            let v = vec![x; 4];
            assert(v.len() == 4);
            assert(v@[0].u == 1); // FAILS
        }

        fn test4() {
            let v = vec![12; 4];
            assert(v.len() == 4);
            assert(v@[0] == 12);
            assert(v@[1] == 12);
            assert(v@[2] == 12);
            assert(v@[3] == 12);
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] manually_drop verus_code! {
        use vstd::prelude::*;
        use std::mem::ManuallyDrop;

        fn test() {
            let x = ManuallyDrop::new(20u64);
            assert(x@ == 20);

            let z: &u64 = &x;
            assert(z == 20);

            let x1 = x.clone();
            assert(x1@ == 20);

            let y = ManuallyDrop::into_inner(x);
            assert(y == 20);
        }

        #[derive(Debug)]
        pub struct X {
            pub u: u64
        }

        impl Clone for X {
            fn clone(&self) -> (s: Self)
                ensures s.u == (if self.u < 1000 { self.u + 1 } else { 1000 })
            {
                X { u: if self.u < 1000 { self.u + 1 } else { 1000 } }
            }
        }

        fn test_clone() {
            let x = ManuallyDrop::new(X { u: 20u64 });
            let y = x.clone();
            assert(y@.u == 20 || y@.u == 21);
        }

        fn test_clone2() {
            let x = ManuallyDrop::new(X { u: 20u64 });
            let y = x.clone();
            assert(y@.u == 20); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] pin_get_mut verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::PPtr;
        use vstd::std_specs::pin::PinAdditionalSpecFns;
        use core::pin::Pin;

        broadcast use vstd::std_specs::pin::group_pin_axioms;

        struct X {
            value: u64,
        }

        fn update(pin: Pin<&mut X>)
            requires
                pin.mut_ref().current.value < 100,
            ensures
                pin.mut_ref().future.value().value == pin.mut_ref().current.value + 1,
        {
            let x = pin.get_mut();
            x.value = x.value + 1;
        }

        fn update_slice(pin: Pin<&mut [u64]>)
            requires
                pin.mut_ref().current@.len() > 0,
                pin.mut_ref().current@[0] < 100,
            ensures
                pin.mut_ref().future.value()@.len() == pin.mut_ref().current@.len(),
                pin.mut_ref().future.value()@[0] == pin.mut_ref().current@[0] + 1,
        {
            let slice = pin.get_mut();
            slice[0] = slice[0] + 1;
        }

        fn replace_pptr<V: core::marker::Unpin>(
            pin: Pin<&mut PPtr<V>>,
            replacement: PPtr<V>,
        )
            ensures
                *pin.mut_ref().future.value() == replacement,
        {
            *pin.get_mut() = replacement;
        }

        fn preserve_pptr<V>(pin: Pin<&mut PPtr<V>>)
            ensures
                pin.mut_ref().future.value() == pin.mut_ref().current,
        {
        }

        fn unchanged(pin: Pin<&mut X>)
            ensures
                pin.mut_ref().future.value() == pin.mut_ref().current,
        {
        }

        fn get_mut_unchanged(pin: Pin<&mut X>)
            ensures
                pin.mut_ref().future.value() == pin.mut_ref().current,
        {
            let _x = pin.get_mut();
        }

        fn changed_is_not_resolved(pin: Pin<&mut X>)
            ensures
                pin.mut_ref().future.value() == pin.mut_ref().current, // FAILS
        {
            let x = pin.get_mut();
            x.value = if x.value == 0 { 1 } else { 0 };
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] pin_nested verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::pin::PinAdditionalSpecFns;
        use core::pin::Pin;

        broadcast use vstd::std_specs::pin::group_pin_axioms;

        struct X {
            value: u64,
        }

        fn nested_unchanged<'a>(pin: Pin<&mut Pin<&'a mut X>>)
            ensures
                pin.mut_ref().future.value() == pin.mut_ref().current,
        {
        }

        fn pin_ref_unchanged<'a>(pin: &mut Pin<&'a mut X>)
            ensures
                final(pin).mut_ref() == old(pin).mut_ref(),
        {
        }

        fn replace_nested<'a>(
            outer: Pin<&mut Pin<&'a mut X>>,
            replacement: Pin<&'a mut X>,
        )
            ensures
                outer.mut_ref().future.value().mut_ref() == replacement.mut_ref(),
        {
            let slot = outer.get_mut();
            *slot = replacement;
        }

        fn replace_pin<'a>(slot: &mut Pin<&'a mut X>, replacement: Pin<&'a mut X>)
            ensures
                final(slot).mut_ref() == replacement.mut_ref(),
        {
            *slot = replacement;
        }

        fn option_unchanged<'a>(option: Option<Pin<&'a mut X>>)
            ensures
                match option {
                    Some(pin) => pin.mut_ref().future.value() == pin.mut_ref().current,
                    None => true,
                },
        {
        }

        struct Node<'a> {
            next: Option<Pin<&'a mut Node<'a>>>,
        }

        fn recursive_target_unchanged<'a>(pin: Pin<&mut Node<'a>>)
            ensures
                pin.mut_ref().future.value() == pin.mut_ref().current,
        {
        }

        fn outer_resolution_does_not_resolve_inner<'a>(pin: Pin<&mut Pin<&'a mut X>>)
            ensures
                pin.mut_ref().current.mut_ref().future.value()
                    == pin.mut_ref().current.mut_ref().current, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] vec_deref_mut verus_code! {
        use vstd::prelude::*;

        fn test_implicit_via_adjustment() {
            let mut a = vec![1, 2];
            let b: &mut [u64] = &mut a;
            b[0] = 10;
            assert(a@ == seq![10, 2]);
        }

        fn test_overloaded_star_operator() {
            let mut a = vec![1, 2];
            let b: &mut [u64] = &mut *a;
            b[0] = 10;
            assert(a@ == seq![10, 2]);
        }

        fn test_overloaded_star_operator2() {
            let mut a = vec![1, 2];
            (*a)[1] = 20;
            assert(a@ == seq![1, 20]);
        }

        fn fails_implicit_via_adjustment() {
            let mut a = vec![1, 2];
            let b: &mut [u64] = &mut a;
            b[0] = 10;
            assert(a@ == seq![10, 2]);
            assert(false); // FAILS
        }

        fn fails_overloaded_star_operator() {
            let mut a = vec![1, 2];
            let b: &mut [u64] = &mut *a;
            b[0] = 10;
            assert(a@ == seq![10, 2]);
            assert(false); // FAILS
        }

        fn fails_overloaded_star_operator2() {
            let mut a = vec![1, 2];
            (*a)[1] = 20;
            assert(a@ == seq![1, 20]);
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] hash_map_entry_api verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::hash::*;
        use std::collections::hash_map::*;
        use std::hash::*;

        fn test1() {
            let mut m = HashMap::<u64, u64>::new();

            // Use entry API to insert to the map

            let entry = m.entry(5);
            assert(entry.key() == 5 && entry.value() == None);

            let value_ref = entry.or_insert(20);
            assert(*value_ref == 20);

            *value_ref = 40;

            assert(m@.dom().contains(5) && m@[5] == 40);

            // Use entry API to remove from the map

            let entry = m.entry(5);
            match entry {
                Entry::Occupied(occupied_entry) => {
                    let (k, v) = occupied_entry.remove_entry();
                    assert(k == 5);
                    assert(v == 40);
                }
                Entry::Vacant(_) => {
                    assert(false);
                }
            }

            assert(!m@.dom().contains(5));

            assert(false); // FAILS
        }

        fn test_occupied_entry() {
            let mut m = HashMap::<u64, u64>::new();
            let entry = m.entry(5);
            let mut occ_entry = entry.insert_entry(20);

            assert(occ_entry.key() == 5);
            assert(occ_entry.value() == 20);

            let x = occ_entry.get();
            assert(*x == 20);

            let x = occ_entry.get_mut();
            assert(*x == 20);
            *x = 30;

            assert(occ_entry.key() == 5);
            assert(occ_entry.value() == 30);

            let x = occ_entry.into_mut();
            assert(*x == 30);
            *x = 40;

            assert(m@.dom().contains(5));
            assert(m@[5] == 40);

            // Now let's remove it

            let entry = m.entry(5);
            let mut occ_entry = entry.insert_entry(60);

            let (removed_key, removed_value) = occ_entry.remove_entry();
            assert(removed_key == 5);
            assert(removed_value == 60);

            assert(m@ =~= Map::empty());

            assert(false); // FAILS
        }

        fn test_occupied_entry2() {
            let mut m = HashMap::<u64, u64>::new();
            let entry = m.entry(5);
            let mut occ_entry = entry.insert_entry(20);

            let old_value = occ_entry.insert(17);
            assert(old_value == 20);

            assert(m@.dom().contains(5));
            assert(m@[5] == 17);

            let entry = m.entry(5);
            let mut occ_entry = entry.insert_entry(20);
            let mut old_value = occ_entry.remove();
            assert(old_value == 20);

            assert(m@ =~= Map::empty());

            assert(false); // FAILS
        }

        fn test_vacant_entry() {
            let mut m = HashMap::<u64, u64>::new();
            let entry = m.entry(5);

            let Entry::Vacant(vac_entry) = entry else { assert(false); return; };

            let k = vac_entry.into_key();
            assert(k == 5);

            assert(m@ =~= Map::empty());

            assert(false); // FAILS
        }

        fn test_vacant_entry2() {
            let mut m = HashMap::<u64, u64>::new();
            let entry = m.entry(5);

            let Entry::Vacant(vac_entry) = entry else { assert(false); return; };

            // do nothing

            assert(m@ =~= Map::empty());

            assert(false); // FAILS
        }

        fn test_vacant_entry3() {
            let mut m = HashMap::<u64, u64>::new();
            let entry = m.entry(5);

            let Entry::Vacant(vac_entry) = entry else { assert(false); return; };

            let r = vac_entry.insert(20);
            assert(*r == 20);
            *r = 30;

            assert(m@.dom().contains(5) && m[5] == 30);

            assert(false); // FAILS
        }

        fn test_vacant_entry4() {
            let mut m = HashMap::<u64, u64>::new();
            let entry = m.entry(5);

            let Entry::Vacant(vac_entry) = entry else { assert(false); return; };

            let mut occ_entry = vac_entry.insert_entry(20);
            let r = occ_entry.get_mut();
            assert(*r == 20);
            *r = 30;

            assert(m@.dom().contains(5) && m[5] == 30);

            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 7)
}

test_verify_one_file! {
    #[test] hash_map_clone_issue1835 verus_code! {
        use vstd::prelude::*;
        use std::collections::HashMap;

        pub struct WeirdPair {
            pub x: u64,
            pub y: u64,
        }

        impl Clone for WeirdPair {
            fn clone(&self) -> (ret: Self)
                ensures ret == (Self { x: self.x, y: 0 })
            {
                Self { x: self.x, y: 0 }
            }
        }

        fn test() {
            let mut h = HashMap::<u64, WeirdPair>::new();
            h.insert(0, WeirdPair { x: 1, y: 2 });
            let h2 = h.clone();
            assert(h2@.dom() == h@.dom());
            assert(h2@[0] == WeirdPair { x: 1, y: 0 } || h@[0] == h2@[0]);
        }

        fn test_fails() {
            let mut h = HashMap::<u64, WeirdPair>::new();
            h.insert(0, WeirdPair { x: 1, y: 2 });
            let h2 = h.clone();
            assert(h2@.dom() == h@.dom());
            assert(h2@[0] == WeirdPair { x: 1, y: 2 }); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] checked_rem_div_systematic verus_code! {
        use vstd::prelude::*;

        // These are all generated from actual rustc runs

        fn test_u8_checked_div() {
            let x = u8::checked_div(0, 0); assert(x == None);
            let x = u8::checked_div(0, 5); assert(x == Some(0u8));
            let x = u8::checked_div(0, 255); assert(x == Some(0u8));
            let x = u8::checked_div(10, 0); assert(x == None);
            let x = u8::checked_div(10, 5); assert(x == Some(2u8));
            let x = u8::checked_div(10, 255); assert(x == Some(0u8));
            let x = u8::checked_div(7, 0); assert(x == None);
            let x = u8::checked_div(7, 5); assert(x == Some(1u8));
            let x = u8::checked_div(7, 255); assert(x == Some(0u8));
            let x = u8::checked_div(255, 0); assert(x == None);
            let x = u8::checked_div(255, 5); assert(x == Some(51u8));
            let x = u8::checked_div(255, 255); assert(x == Some(1u8));
        }

        fn test_u8_checked_div_euclid() {
            let x = u8::checked_div_euclid(0, 0); assert(x == None);
            let x = u8::checked_div_euclid(0, 5); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(0, 255); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(10, 0); assert(x == None);
            let x = u8::checked_div_euclid(10, 5); assert(x == Some(2u8));
            let x = u8::checked_div_euclid(10, 255); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(7, 0); assert(x == None);
            let x = u8::checked_div_euclid(7, 5); assert(x == Some(1u8));
            let x = u8::checked_div_euclid(7, 255); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(255, 0); assert(x == None);
            let x = u8::checked_div_euclid(255, 5); assert(x == Some(51u8));
            let x = u8::checked_div_euclid(255, 255); assert(x == Some(1u8));
        }

        fn test_u8_checked_rem() {
            let x = u8::checked_rem(0, 0); assert(x == None);
            let x = u8::checked_rem(0, 5); assert(x == Some(0u8));
            let x = u8::checked_rem(0, 255); assert(x == Some(0u8));
            let x = u8::checked_rem(10, 0); assert(x == None);
            let x = u8::checked_rem(10, 5); assert(x == Some(0u8));
            let x = u8::checked_rem(10, 255); assert(x == Some(10u8));
            let x = u8::checked_rem(7, 0); assert(x == None);
            let x = u8::checked_rem(7, 5); assert(x == Some(2u8));
            let x = u8::checked_rem(7, 255); assert(x == Some(7u8));
            let x = u8::checked_rem(255, 0); assert(x == None);
            let x = u8::checked_rem(255, 5); assert(x == Some(0u8));
            let x = u8::checked_rem(255, 255); assert(x == Some(0u8));
        }

        fn test_u8_checked_rem_euclid() {
            let x = u8::checked_rem_euclid(0, 0); assert(x == None);
            let x = u8::checked_rem_euclid(0, 5); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(0, 255); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(10, 0); assert(x == None);
            let x = u8::checked_rem_euclid(10, 5); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(10, 255); assert(x == Some(10u8));
            let x = u8::checked_rem_euclid(7, 0); assert(x == None);
            let x = u8::checked_rem_euclid(7, 5); assert(x == Some(2u8));
            let x = u8::checked_rem_euclid(7, 255); assert(x == Some(7u8));
            let x = u8::checked_rem_euclid(255, 0); assert(x == None);
            let x = u8::checked_rem_euclid(255, 5); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(255, 255); assert(x == Some(0u8));
        }

        fn test_i8_checked_div() {
            let x = i8::checked_div(-128, -128); assert(x == Some(1i8));
            let x = i8::checked_div(-128, -5); assert(x == Some(25i8));
            let x = i8::checked_div(-128, 0); assert(x == None);
            let x = i8::checked_div(-128, 5); assert(x == Some(-25i8));
            let x = i8::checked_div(-128, 127); assert(x == Some(-1i8));
            let x = i8::checked_div(-128, -1); assert(x == None);
            let x = i8::checked_div(-128, 1); assert(x == Some(-128i8));
            let x = i8::checked_div(-10, -128); assert(x == Some(0i8));
            let x = i8::checked_div(-10, -5); assert(x == Some(2i8));
            let x = i8::checked_div(-10, 0); assert(x == None);
            let x = i8::checked_div(-10, 5); assert(x == Some(-2i8));
            let x = i8::checked_div(-10, 127); assert(x == Some(0i8));
            let x = i8::checked_div(-10, -1); assert(x == Some(10i8));
        }

        fn test_i8_checked_div_2() {
            let x = i8::checked_div(-10, 1); assert(x == Some(-10i8));
            let x = i8::checked_div(-7, -128); assert(x == Some(0i8));
            let x = i8::checked_div(-7, -5); assert(x == Some(1i8));
            let x = i8::checked_div(-7, 0); assert(x == None);
            let x = i8::checked_div(-7, 5); assert(x == Some(-1i8));
            let x = i8::checked_div(-7, 127); assert(x == Some(0i8));
            let x = i8::checked_div(-7, -1); assert(x == Some(7i8));
            let x = i8::checked_div(-7, 1); assert(x == Some(-7i8));
            let x = i8::checked_div(0, -128); assert(x == Some(0i8));
            let x = i8::checked_div(0, -5); assert(x == Some(0i8));
            let x = i8::checked_div(0, 0); assert(x == None);
            let x = i8::checked_div(0, 5); assert(x == Some(0i8));
            let x = i8::checked_div(0, 127); assert(x == Some(0i8));
        }

        fn test_i8_checked_div_3() {
            let x = i8::checked_div(0, -1); assert(x == Some(0i8));
            let x = i8::checked_div(0, 1); assert(x == Some(0i8));
            let x = i8::checked_div(7, -128); assert(x == Some(0i8));
            let x = i8::checked_div(7, -5); assert(x == Some(-1i8));
            let x = i8::checked_div(7, 0); assert(x == None);
            let x = i8::checked_div(7, 5); assert(x == Some(1i8));
            let x = i8::checked_div(7, 127); assert(x == Some(0i8));
            let x = i8::checked_div(7, -1); assert(x == Some(-7i8));
            let x = i8::checked_div(7, 1); assert(x == Some(7i8));
            let x = i8::checked_div(10, -128); assert(x == Some(0i8));
            let x = i8::checked_div(10, -5); assert(x == Some(-2i8));
            let x = i8::checked_div(10, 0); assert(x == None);
            let x = i8::checked_div(10, 5); assert(x == Some(2i8));
        }

        fn test_i8_checked_div_4() {
            let x = i8::checked_div(10, 127); assert(x == Some(0i8));
            let x = i8::checked_div(10, -1); assert(x == Some(-10i8));
            let x = i8::checked_div(10, 1); assert(x == Some(10i8));
            let x = i8::checked_div(127, -128); assert(x == Some(0i8));
            let x = i8::checked_div(127, -5); assert(x == Some(-25i8));
            let x = i8::checked_div(127, 0); assert(x == None);
            let x = i8::checked_div(127, 5); assert(x == Some(25i8));
            let x = i8::checked_div(127, 127); assert(x == Some(1i8));
            let x = i8::checked_div(127, -1); assert(x == Some(-127i8));
            let x = i8::checked_div(127, 1); assert(x == Some(127i8));
        }

        fn test_i8_checked_div_euclid() {
            let x = i8::checked_div_euclid(-128, -128); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(-128, -5); assert(x == Some(26i8));
            let x = i8::checked_div_euclid(-128, 0); assert(x == None);
            let x = i8::checked_div_euclid(-128, 5); assert(x == Some(-26i8));
            let x = i8::checked_div_euclid(-128, 127); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(-128, -1); assert(x == None);
            let x = i8::checked_div_euclid(-128, 1); assert(x == Some(-128i8));
            let x = i8::checked_div_euclid(-10, -128); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(-10, -5); assert(x == Some(2i8));
            let x = i8::checked_div_euclid(-10, 0); assert(x == None);
            let x = i8::checked_div_euclid(-10, 5); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(-10, 127); assert(x == Some(-1i8));
            let x = i8::checked_div_euclid(-10, -1); assert(x == Some(10i8));
        }

        fn test_i8_checked_div_euclid_2() {
            let x = i8::checked_div_euclid(-10, 1); assert(x == Some(-10i8));
            let x = i8::checked_div_euclid(-7, -128); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(-7, -5); assert(x == Some(2i8));
            let x = i8::checked_div_euclid(-7, 0); assert(x == None);
            let x = i8::checked_div_euclid(-7, 5); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(-7, 127); assert(x == Some(-1i8));
            let x = i8::checked_div_euclid(-7, -1); assert(x == Some(7i8));
            let x = i8::checked_div_euclid(-7, 1); assert(x == Some(-7i8));
            let x = i8::checked_div_euclid(0, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, -5); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, 0); assert(x == None);
            let x = i8::checked_div_euclid(0, 5); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, 127); assert(x == Some(0i8));
        }

        fn test_i8_checked_div_euclid_3() {
            let x = i8::checked_div_euclid(0, -1); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, 1); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(7, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(7, -5); assert(x == Some(-1i8));
            let x = i8::checked_div_euclid(7, 0); assert(x == None);
            let x = i8::checked_div_euclid(7, 5); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(7, 127); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(7, -1); assert(x == Some(-7i8));
            let x = i8::checked_div_euclid(7, 1); assert(x == Some(7i8));
            let x = i8::checked_div_euclid(10, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(10, -5); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(10, 0); assert(x == None);
            let x = i8::checked_div_euclid(10, 5); assert(x == Some(2i8));
        }

        fn test_i8_checked_div_euclid_4() {
            let x = i8::checked_div_euclid(10, 127); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(10, -1); assert(x == Some(-10i8));
            let x = i8::checked_div_euclid(10, 1); assert(x == Some(10i8));
            let x = i8::checked_div_euclid(127, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(127, -5); assert(x == Some(-25i8));
            let x = i8::checked_div_euclid(127, 0); assert(x == None);
            let x = i8::checked_div_euclid(127, 5); assert(x == Some(25i8));
            let x = i8::checked_div_euclid(127, 127); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(127, -1); assert(x == Some(-127i8));
            let x = i8::checked_div_euclid(127, 1); assert(x == Some(127i8));
        }

        fn test_i8_checked_rem() {
            let x = i8::checked_rem(-128, -128); assert(x == Some(0i8));
            let x = i8::checked_rem(-128, -5); assert(x == Some(-3i8));
            let x = i8::checked_rem(-128, 0); assert(x == None);
            let x = i8::checked_rem(-128, 5); assert(x == Some(-3i8));
            let x = i8::checked_rem(-128, 127); assert(x == Some(-1i8));
            let x = i8::checked_rem(-128, -1); assert(x == None);
            let x = i8::checked_rem(-128, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(-10, -128); assert(x == Some(-10i8));
            let x = i8::checked_rem(-10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem(-10, 0); assert(x == None);
            let x = i8::checked_rem(-10, 5); assert(x == Some(0i8));
            let x = i8::checked_rem(-10, 127); assert(x == Some(-10i8));
            let x = i8::checked_rem(-10, -1); assert(x == Some(0i8));
        }

        fn test_i8_checked_rem_2() {
            let x = i8::checked_rem(-10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(-7, -128); assert(x == Some(-7i8));
            let x = i8::checked_rem(-7, -5); assert(x == Some(-2i8));
            let x = i8::checked_rem(-7, 0); assert(x == None);
            let x = i8::checked_rem(-7, 5); assert(x == Some(-2i8));
            let x = i8::checked_rem(-7, 127); assert(x == Some(-7i8));
            let x = i8::checked_rem(-7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(-7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(0, -128); assert(x == Some(0i8));
            let x = i8::checked_rem(0, -5); assert(x == Some(0i8));
            let x = i8::checked_rem(0, 0); assert(x == None);
            let x = i8::checked_rem(0, 5); assert(x == Some(0i8));
            let x = i8::checked_rem(0, 127); assert(x == Some(0i8));
        }

        fn test_i8_checked_rem_3() {
            let x = i8::checked_rem(0, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(0, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(7, -128); assert(x == Some(7i8));
            let x = i8::checked_rem(7, -5); assert(x == Some(2i8));
            let x = i8::checked_rem(7, 0); assert(x == None);
            let x = i8::checked_rem(7, 5); assert(x == Some(2i8));
            let x = i8::checked_rem(7, 127); assert(x == Some(7i8));
            let x = i8::checked_rem(7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(10, -128); assert(x == Some(10i8));
            let x = i8::checked_rem(10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem(10, 0); assert(x == None);
            let x = i8::checked_rem(10, 5); assert(x == Some(0i8));
        }

        fn test_i8_checked_rem_4() {
            let x = i8::checked_rem(10, 127); assert(x == Some(10i8));
            let x = i8::checked_rem(10, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(127, -128); assert(x == Some(127i8));
            let x = i8::checked_rem(127, -5); assert(x == Some(2i8));
            let x = i8::checked_rem(127, 0); assert(x == None);
            let x = i8::checked_rem(127, 5); assert(x == Some(2i8));
            let x = i8::checked_rem(127, 127); assert(x == Some(0i8));
            let x = i8::checked_rem(127, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(127, 1); assert(x == Some(0i8));
        }

        fn test_i8_checked_rem_euclid() {
            let x = i8::checked_rem_euclid(-128, -128); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-128, -5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(-128, 0); assert(x == None);
            let x = i8::checked_rem_euclid(-128, 5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(-128, 127); assert(x == Some(126i8));
            let x = i8::checked_rem_euclid(-128, -1); assert(x == None);
            let x = i8::checked_rem_euclid(-128, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-10, -128); assert(x == Some(118i8));
            let x = i8::checked_rem_euclid(-10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-10, 0); assert(x == None);
            let x = i8::checked_rem_euclid(-10, 5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-10, 127); assert(x == Some(117i8));
            let x = i8::checked_rem_euclid(-10, -1); assert(x == Some(0i8));
        }

        fn test_i8_checked_rem_euclid_2() {
            let x = i8::checked_rem_euclid(-10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-7, -128); assert(x == Some(121i8));
            let x = i8::checked_rem_euclid(-7, -5); assert(x == Some(3i8));
            let x = i8::checked_rem_euclid(-7, 0); assert(x == None);
            let x = i8::checked_rem_euclid(-7, 5); assert(x == Some(3i8));
            let x = i8::checked_rem_euclid(-7, 127); assert(x == Some(120i8));
            let x = i8::checked_rem_euclid(-7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, -128); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, -5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, 0); assert(x == None);
            let x = i8::checked_rem_euclid(0, 5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, 127); assert(x == Some(0i8));
        }

        fn test_i8_checked_rem_euclid_3() {
            let x = i8::checked_rem_euclid(0, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(7, -128); assert(x == Some(7i8));
            let x = i8::checked_rem_euclid(7, -5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(7, 0); assert(x == None);
            let x = i8::checked_rem_euclid(7, 5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(7, 127); assert(x == Some(7i8));
            let x = i8::checked_rem_euclid(7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(10, -128); assert(x == Some(10i8));
            let x = i8::checked_rem_euclid(10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(10, 0); assert(x == None);
            let x = i8::checked_rem_euclid(10, 5); assert(x == Some(0i8));
        }

        fn test_i8_checked_rem_euclid_4() {
            let x = i8::checked_rem_euclid(10, 127); assert(x == Some(10i8));
            let x = i8::checked_rem_euclid(10, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(127, -128); assert(x == Some(127i8));
            let x = i8::checked_rem_euclid(127, -5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(127, 0); assert(x == None);
            let x = i8::checked_rem_euclid(127, 5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(127, 127); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(127, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(127, 1); assert(x == Some(0i8));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] checked_next_multiple_of verus_code! {
        use vstd::prelude::*;

        fn test_u8_checked_next_multiple_of() {
            let x = u8::checked_next_multiple_of(0, 0); assert(x == None);   // rhs == 0
            let x = u8::checked_next_multiple_of(10, 0); assert(x == None);  // rhs == 0
            let x = u8::checked_next_multiple_of(0, 5); assert(x == Some(0u8));
            let x = u8::checked_next_multiple_of(10, 5); assert(x == Some(10u8));  // already a multiple
            let x = u8::checked_next_multiple_of(10, 3); assert(x == Some(12u8));  // round up
            let x = u8::checked_next_multiple_of(250, 7); assert(x == Some(252u8));
            let x = u8::checked_next_multiple_of(255, 1); assert(x == Some(255u8));
            let x = u8::checked_next_multiple_of(255, 2); assert(x == None);   // round up overflows
            let x = u8::checked_next_multiple_of(200, 64); assert(x == None); // round up overflows
        }

        fn test_usize_checked_next_multiple_of() {
            let x = usize::checked_next_multiple_of(0, 4); assert(x == Some(0usize));
            let x = usize::checked_next_multiple_of(8, 4); assert(x == Some(8usize));  // already a multiple
            let x = usize::checked_next_multiple_of(10, 4); assert(x == Some(12usize)); // round up
            let x = usize::checked_next_multiple_of(100, 64); assert(x == Some(128usize));
            let x = usize::checked_next_multiple_of(10, 0); assert(x == None);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] checked_rem_div_systematic_fails verus_code! {
        use vstd::prelude::*;

        fn fails_u8_checked_div() {
            let x = u8::checked_div(0, 0); assert(x == None);
            let x = u8::checked_div(0, 5); assert(x == Some(0u8));
            let x = u8::checked_div(0, 255); assert(x == Some(0u8));
            let x = u8::checked_div(10, 0); assert(x == None);
            let x = u8::checked_div(10, 5); assert(x == Some(2u8));
            let x = u8::checked_div(10, 255); assert(x == Some(0u8));
            let x = u8::checked_div(7, 0); assert(x == None);
            let x = u8::checked_div(7, 5); assert(x == Some(1u8));
            let x = u8::checked_div(7, 255); assert(x == Some(0u8));
            let x = u8::checked_div(255, 0); assert(x == None);
            let x = u8::checked_div(255, 5); assert(x == Some(51u8));
            let x = u8::checked_div(255, 255); assert(x == Some(1u8));
            assert(false); // FAILS
        }

        fn fails_u8_checked_div_euclid() {
            let x = u8::checked_div_euclid(0, 0); assert(x == None);
            let x = u8::checked_div_euclid(0, 5); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(0, 255); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(10, 0); assert(x == None);
            let x = u8::checked_div_euclid(10, 5); assert(x == Some(2u8));
            let x = u8::checked_div_euclid(10, 255); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(7, 0); assert(x == None);
            let x = u8::checked_div_euclid(7, 5); assert(x == Some(1u8));
            let x = u8::checked_div_euclid(7, 255); assert(x == Some(0u8));
            let x = u8::checked_div_euclid(255, 0); assert(x == None);
            let x = u8::checked_div_euclid(255, 5); assert(x == Some(51u8));
            let x = u8::checked_div_euclid(255, 255); assert(x == Some(1u8));
            assert(false); // FAILS
        }

        fn fails_u8_checked_rem() {
            let x = u8::checked_rem(0, 0); assert(x == None);
            let x = u8::checked_rem(0, 5); assert(x == Some(0u8));
            let x = u8::checked_rem(0, 255); assert(x == Some(0u8));
            let x = u8::checked_rem(10, 0); assert(x == None);
            let x = u8::checked_rem(10, 5); assert(x == Some(0u8));
            let x = u8::checked_rem(10, 255); assert(x == Some(10u8));
            let x = u8::checked_rem(7, 0); assert(x == None);
            let x = u8::checked_rem(7, 5); assert(x == Some(2u8));
            let x = u8::checked_rem(7, 255); assert(x == Some(7u8));
            let x = u8::checked_rem(255, 0); assert(x == None);
            let x = u8::checked_rem(255, 5); assert(x == Some(0u8));
            let x = u8::checked_rem(255, 255); assert(x == Some(0u8));
            assert(false); // FAILS
        }

        fn fails_u8_checked_rem_euclid() {
            let x = u8::checked_rem_euclid(0, 0); assert(x == None);
            let x = u8::checked_rem_euclid(0, 5); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(0, 255); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(10, 0); assert(x == None);
            let x = u8::checked_rem_euclid(10, 5); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(10, 255); assert(x == Some(10u8));
            let x = u8::checked_rem_euclid(7, 0); assert(x == None);
            let x = u8::checked_rem_euclid(7, 5); assert(x == Some(2u8));
            let x = u8::checked_rem_euclid(7, 255); assert(x == Some(7u8));
            let x = u8::checked_rem_euclid(255, 0); assert(x == None);
            let x = u8::checked_rem_euclid(255, 5); assert(x == Some(0u8));
            let x = u8::checked_rem_euclid(255, 255); assert(x == Some(0u8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div() {
            let x = i8::checked_div(-128, -128); assert(x == Some(1i8));
            let x = i8::checked_div(-128, -5); assert(x == Some(25i8));
            let x = i8::checked_div(-128, 0); assert(x == None);
            let x = i8::checked_div(-128, 5); assert(x == Some(-25i8));
            let x = i8::checked_div(-128, 127); assert(x == Some(-1i8));
            let x = i8::checked_div(-128, -1); assert(x == None);
            let x = i8::checked_div(-128, 1); assert(x == Some(-128i8));
            let x = i8::checked_div(-10, -128); assert(x == Some(0i8));
            let x = i8::checked_div(-10, -5); assert(x == Some(2i8));
            let x = i8::checked_div(-10, 0); assert(x == None);
            let x = i8::checked_div(-10, 5); assert(x == Some(-2i8));
            let x = i8::checked_div(-10, 127); assert(x == Some(0i8));
            let x = i8::checked_div(-10, -1); assert(x == Some(10i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div_2() {
            let x = i8::checked_div(-10, 1); assert(x == Some(-10i8));
            let x = i8::checked_div(-7, -128); assert(x == Some(0i8));
            let x = i8::checked_div(-7, -5); assert(x == Some(1i8));
            let x = i8::checked_div(-7, 0); assert(x == None);
            let x = i8::checked_div(-7, 5); assert(x == Some(-1i8));
            let x = i8::checked_div(-7, 127); assert(x == Some(0i8));
            let x = i8::checked_div(-7, -1); assert(x == Some(7i8));
            let x = i8::checked_div(-7, 1); assert(x == Some(-7i8));
            let x = i8::checked_div(0, -128); assert(x == Some(0i8));
            let x = i8::checked_div(0, -5); assert(x == Some(0i8));
            let x = i8::checked_div(0, 0); assert(x == None);
            let x = i8::checked_div(0, 5); assert(x == Some(0i8));
            let x = i8::checked_div(0, 127); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div_3() {
            let x = i8::checked_div(0, -1); assert(x == Some(0i8));
            let x = i8::checked_div(0, 1); assert(x == Some(0i8));
            let x = i8::checked_div(7, -128); assert(x == Some(0i8));
            let x = i8::checked_div(7, -5); assert(x == Some(-1i8));
            let x = i8::checked_div(7, 0); assert(x == None);
            let x = i8::checked_div(7, 5); assert(x == Some(1i8));
            let x = i8::checked_div(7, 127); assert(x == Some(0i8));
            let x = i8::checked_div(7, -1); assert(x == Some(-7i8));
            let x = i8::checked_div(7, 1); assert(x == Some(7i8));
            let x = i8::checked_div(10, -128); assert(x == Some(0i8));
            let x = i8::checked_div(10, -5); assert(x == Some(-2i8));
            let x = i8::checked_div(10, 0); assert(x == None);
            let x = i8::checked_div(10, 5); assert(x == Some(2i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div_4() {
            let x = i8::checked_div(10, 127); assert(x == Some(0i8));
            let x = i8::checked_div(10, -1); assert(x == Some(-10i8));
            let x = i8::checked_div(10, 1); assert(x == Some(10i8));
            let x = i8::checked_div(127, -128); assert(x == Some(0i8));
            let x = i8::checked_div(127, -5); assert(x == Some(-25i8));
            let x = i8::checked_div(127, 0); assert(x == None);
            let x = i8::checked_div(127, 5); assert(x == Some(25i8));
            let x = i8::checked_div(127, 127); assert(x == Some(1i8));
            let x = i8::checked_div(127, -1); assert(x == Some(-127i8));
            let x = i8::checked_div(127, 1); assert(x == Some(127i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div_euclid() {
            let x = i8::checked_div_euclid(-128, -128); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(-128, -5); assert(x == Some(26i8));
            let x = i8::checked_div_euclid(-128, 0); assert(x == None);
            let x = i8::checked_div_euclid(-128, 5); assert(x == Some(-26i8));
            let x = i8::checked_div_euclid(-128, 127); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(-128, -1); assert(x == None);
            let x = i8::checked_div_euclid(-128, 1); assert(x == Some(-128i8));
            let x = i8::checked_div_euclid(-10, -128); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(-10, -5); assert(x == Some(2i8));
            let x = i8::checked_div_euclid(-10, 0); assert(x == None);
            let x = i8::checked_div_euclid(-10, 5); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(-10, 127); assert(x == Some(-1i8));
            let x = i8::checked_div_euclid(-10, -1); assert(x == Some(10i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div_euclid_2() {
            let x = i8::checked_div_euclid(-10, 1); assert(x == Some(-10i8));
            let x = i8::checked_div_euclid(-7, -128); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(-7, -5); assert(x == Some(2i8));
            let x = i8::checked_div_euclid(-7, 0); assert(x == None);
            let x = i8::checked_div_euclid(-7, 5); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(-7, 127); assert(x == Some(-1i8));
            let x = i8::checked_div_euclid(-7, -1); assert(x == Some(7i8));
            let x = i8::checked_div_euclid(-7, 1); assert(x == Some(-7i8));
            let x = i8::checked_div_euclid(0, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, -5); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, 0); assert(x == None);
            let x = i8::checked_div_euclid(0, 5); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, 127); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div_euclid_3() {
            let x = i8::checked_div_euclid(0, -1); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(0, 1); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(7, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(7, -5); assert(x == Some(-1i8));
            let x = i8::checked_div_euclid(7, 0); assert(x == None);
            let x = i8::checked_div_euclid(7, 5); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(7, 127); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(7, -1); assert(x == Some(-7i8));
            let x = i8::checked_div_euclid(7, 1); assert(x == Some(7i8));
            let x = i8::checked_div_euclid(10, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(10, -5); assert(x == Some(-2i8));
            let x = i8::checked_div_euclid(10, 0); assert(x == None);
            let x = i8::checked_div_euclid(10, 5); assert(x == Some(2i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_div_euclid_4() {
            let x = i8::checked_div_euclid(10, 127); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(10, -1); assert(x == Some(-10i8));
            let x = i8::checked_div_euclid(10, 1); assert(x == Some(10i8));
            let x = i8::checked_div_euclid(127, -128); assert(x == Some(0i8));
            let x = i8::checked_div_euclid(127, -5); assert(x == Some(-25i8));
            let x = i8::checked_div_euclid(127, 0); assert(x == None);
            let x = i8::checked_div_euclid(127, 5); assert(x == Some(25i8));
            let x = i8::checked_div_euclid(127, 127); assert(x == Some(1i8));
            let x = i8::checked_div_euclid(127, -1); assert(x == Some(-127i8));
            let x = i8::checked_div_euclid(127, 1); assert(x == Some(127i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem() {
            let x = i8::checked_rem(-128, -128); assert(x == Some(0i8));
            let x = i8::checked_rem(-128, -5); assert(x == Some(-3i8));
            let x = i8::checked_rem(-128, 0); assert(x == None);
            let x = i8::checked_rem(-128, 5); assert(x == Some(-3i8));
            let x = i8::checked_rem(-128, 127); assert(x == Some(-1i8));
            let x = i8::checked_rem(-128, -1); assert(x == None);
            let x = i8::checked_rem(-128, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(-10, -128); assert(x == Some(-10i8));
            let x = i8::checked_rem(-10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem(-10, 0); assert(x == None);
            let x = i8::checked_rem(-10, 5); assert(x == Some(0i8));
            let x = i8::checked_rem(-10, 127); assert(x == Some(-10i8));
            let x = i8::checked_rem(-10, -1); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem_2() {
            let x = i8::checked_rem(-10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(-7, -128); assert(x == Some(-7i8));
            let x = i8::checked_rem(-7, -5); assert(x == Some(-2i8));
            let x = i8::checked_rem(-7, 0); assert(x == None);
            let x = i8::checked_rem(-7, 5); assert(x == Some(-2i8));
            let x = i8::checked_rem(-7, 127); assert(x == Some(-7i8));
            let x = i8::checked_rem(-7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(-7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(0, -128); assert(x == Some(0i8));
            let x = i8::checked_rem(0, -5); assert(x == Some(0i8));
            let x = i8::checked_rem(0, 0); assert(x == None);
            let x = i8::checked_rem(0, 5); assert(x == Some(0i8));
            let x = i8::checked_rem(0, 127); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem_3() {
            let x = i8::checked_rem(0, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(0, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(7, -128); assert(x == Some(7i8));
            let x = i8::checked_rem(7, -5); assert(x == Some(2i8));
            let x = i8::checked_rem(7, 0); assert(x == None);
            let x = i8::checked_rem(7, 5); assert(x == Some(2i8));
            let x = i8::checked_rem(7, 127); assert(x == Some(7i8));
            let x = i8::checked_rem(7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(10, -128); assert(x == Some(10i8));
            let x = i8::checked_rem(10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem(10, 0); assert(x == None);
            let x = i8::checked_rem(10, 5); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem_4() {
            let x = i8::checked_rem(10, 127); assert(x == Some(10i8));
            let x = i8::checked_rem(10, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem(127, -128); assert(x == Some(127i8));
            let x = i8::checked_rem(127, -5); assert(x == Some(2i8));
            let x = i8::checked_rem(127, 0); assert(x == None);
            let x = i8::checked_rem(127, 5); assert(x == Some(2i8));
            let x = i8::checked_rem(127, 127); assert(x == Some(0i8));
            let x = i8::checked_rem(127, -1); assert(x == Some(0i8));
            let x = i8::checked_rem(127, 1); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem_euclid() {
            let x = i8::checked_rem_euclid(-128, -128); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-128, -5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(-128, 0); assert(x == None);
            let x = i8::checked_rem_euclid(-128, 5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(-128, 127); assert(x == Some(126i8));
            let x = i8::checked_rem_euclid(-128, -1); assert(x == None);
            let x = i8::checked_rem_euclid(-128, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-10, -128); assert(x == Some(118i8));
            let x = i8::checked_rem_euclid(-10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-10, 0); assert(x == None);
            let x = i8::checked_rem_euclid(-10, 5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-10, 127); assert(x == Some(117i8));
            let x = i8::checked_rem_euclid(-10, -1); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem_euclid_2() {
            let x = i8::checked_rem_euclid(-10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-7, -128); assert(x == Some(121i8));
            let x = i8::checked_rem_euclid(-7, -5); assert(x == Some(3i8));
            let x = i8::checked_rem_euclid(-7, 0); assert(x == None);
            let x = i8::checked_rem_euclid(-7, 5); assert(x == Some(3i8));
            let x = i8::checked_rem_euclid(-7, 127); assert(x == Some(120i8));
            let x = i8::checked_rem_euclid(-7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(-7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, -128); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, -5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, 0); assert(x == None);
            let x = i8::checked_rem_euclid(0, 5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, 127); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem_euclid_3() {
            let x = i8::checked_rem_euclid(0, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(0, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(7, -128); assert(x == Some(7i8));
            let x = i8::checked_rem_euclid(7, -5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(7, 0); assert(x == None);
            let x = i8::checked_rem_euclid(7, 5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(7, 127); assert(x == Some(7i8));
            let x = i8::checked_rem_euclid(7, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(7, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(10, -128); assert(x == Some(10i8));
            let x = i8::checked_rem_euclid(10, -5); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(10, 0); assert(x == None);
            let x = i8::checked_rem_euclid(10, 5); assert(x == Some(0i8));
            assert(false); // FAILS
        }

        fn fails_i8_checked_rem_euclid_4() {
            let x = i8::checked_rem_euclid(10, 127); assert(x == Some(10i8));
            let x = i8::checked_rem_euclid(10, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(10, 1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(127, -128); assert(x == Some(127i8));
            let x = i8::checked_rem_euclid(127, -5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(127, 0); assert(x == None);
            let x = i8::checked_rem_euclid(127, 5); assert(x == Some(2i8));
            let x = i8::checked_rem_euclid(127, 127); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(127, -1); assert(x == Some(0i8));
            let x = i8::checked_rem_euclid(127, 1); assert(x == Some(0i8));
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 20)
}

test_verify_one_file! {
    #[test] nonzero verus_code! {

        use vstd::prelude::*;
        use vstd::std_specs::nonzero::*;
        use std::num::{NonZeroU64, NonZeroI32, NonZeroU128, NonZeroI128};

        fn test() {
            let x = NonZeroI32::new(-20).unwrap();
            assert(x@ == -20);

            let x1 = x.clone();
            assert(x1@ == -20);

            let x2 = unsafe { NonZeroI32::new_unchecked(30)};
            assert(x2@ == 30);

            // assert(x1 < x2); SpecOrd is not supported.

            let b = x1 < x2;
            assert(b);

            let x3 = x2.get();
            assert(x3 == 30);
        }

        fn test_bitor() {
            let x = NonZeroU64::new(0x1011).unwrap();
            let y = NonZeroU64::new(0x100).unwrap();
            let z = x | y;
            assert(0x1011 | 0x100 == 0x1111) by (compute_only);
            assert(z@ == 0x1111);

            let z1 = x | 0x1000;
            assert(0x1011 == 0x1011 | 0x1000) by (compute_only);
            assert(z1@ == x@);
            assert(z1 == x);
        }

        fn test_128(x: u128, n: NonZeroU128, m: NonZeroI128) -> u128 {
            assert(m.get() != 0);
            x / n.get()
        }

    } => Ok(())
}

test_verify_one_file! {
    #[test] impl_not_issue2519 verus_code! {
        use std::ops::*;
        use vstd::prelude::*;
        use vstd::std_specs::ops::*;

        #[derive(Copy, Clone, PartialEq, Eq)]
        pub enum B {
            True,
            False,
        }

        impl Not for B {
            type Output = Self;

            fn not(self) -> (res: Self)
                ensures
                    self is True ==> res is False,
                    self is False ==> res is True,
            {
                match self {
                    B::True => B::False,
                    B::False => B::True,
                }
            }
        }

        impl NotSpecImpl for B {
            open spec fn obeys_not_spec() -> bool {
                true
            }

            open spec fn not_req(self) -> bool {
                true
            }

            open spec fn not_spec(self) -> Self::Output {
                match self {
                    B::True => B::False,
                    B::False => B::True,
                }
            }
        }

        fn main() {
            let c1 = B::True.not();
            assert(c1 == B::False);

            let c2 = !B::True;
            assert(c2 == B::False);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] impl_neg_issue2519 verus_code! {
        use std::ops::*;
        use vstd::prelude::*;
        use vstd::std_specs::ops::*;

        #[derive(Copy, Clone, PartialEq, Eq)]
        pub enum B {
            True,
            False,
        }

        impl Neg for B {
            type Output = Self;

            fn neg(self) -> (res: Self)
                ensures
                    self is True ==> res is False,
                    self is False ==> res is True,
            {
                match self {
                    B::True => B::False,
                    B::False => B::True,
                }
            }
        }

        impl NegSpecImpl for B {
            open spec fn obeys_neg_spec() -> bool {
                true
            }

            open spec fn neg_req(self) -> bool {
                true
            }

            open spec fn neg_spec(self) -> Self::Output {
                match self {
                    B::True => B::False,
                    B::False => B::True,
                }
            }
        }

        fn main() {
            let c1 = B::True.neg();
            assert(c1 == B::False);

            let c2 = -B::True;
            assert(c2 == B::False);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] unary_op_of_refs verus_code! {
        fn test_not() {
            let x = false;
            let x_ref = &x;

            let y1 = !x;
            let y2 = !x_ref;
            assert(y1 == true);
            assert(y2 == true);
        }

        fn test_bitnot() {
            let x: u8 = 0;
            let x_ref = &x;

            assert(!0u8 == 255) by(compute_only);

            let y1 = !x;
            let y2 = !x_ref;
            assert(y1 == 255);
            assert(y2 == 255);
        }

        fn test_neg() {
            let x: i8 = 10;
            let x_ref = &x;

            let y1 = -x;
            let y2 = -x_ref;
            assert(y1 == -10);
            assert(y2 == -10);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] binary_op_of_refs verus_code! {
        fn test_bitwise(x: u32, y: i32, b: bool) {
            let y1 = &x & 0x7f;
            let y2 = 0x7f | &x;
            let y3 = &y ^ &y;
            assert(y1 == x & 0x7f);
            assert(y2 == 0x7f | x);
            assert(y3 == y ^ y);

            let b1 = &b & true;
            let b2 = false | &b;
            let b3 = &b ^ &b;
            assert(b1 == b);
            assert(b2 == b);
            assert(b3 == false);
        }

        fn test_shift(x: u8, s: u32)
            requires s < 8
        {
            let y1 = &x << s;
            let y2 = x >> &s;
            assert(y1 == x << s);
            assert(y2 == x >> s);
        }

        fn test_shift_fails(x: u8, s: u32)
            requires s < 32
        {
            let y = &x << s; // FAILS
        }
    } => Err(e) => assert_fails(e, 1)
}

test_verify_one_file! {
    #[test] format_ok verus_code! {
        use vstd::*;
        fn test() {
            let x = format!("ok");
            let x = format!("ok {}!", 2);
            let x = format!("ok {}!", &(2 + 2));
            let x = format!("ok {:?}!", &(2 + 2));
            let x = format!("ok {:04}!", &(2 + 2));
            let u = 5usize + 5usize;
            let x = format!("ok {} then {} then {} and {}", &(2 + 2), true, x, u);

            let w: usize = 65535;
            let x = 5u8;
            let _ = format!("{:1$}", x, w);
            let _ = format!("{:width$}", x, width = w);
            let _ = format!("{x:w$}");
            let _ = format!("{:.1$}", x, w);
            let _ = format!("{:.*}", w, x);
            let _ = format!("{:.prec$}", x, prec = w);
            let _ = format_args!("{:1$}", x, w);
            let _ = format!("{:5}", x);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] format_count_out_of_range verus_code! {
        use vstd::*;

        fn width() {
            let w: usize = 65536;
            let _ = format!("{:1$}", 5u8, w); // FAILS
        }

        fn precision() {
            let p: usize = 65536;
            let _ = format!("{:.*}", p, 5u8); // FAILS
        }

        fn format_args_width() {
            let w: usize = 65536;
            let _ = format_args!("{:1$}", 5u8, w); // FAILS
        }
    } => Err(err) => {
        assert_vir_error_msgs(err.clone(), &["precondition not satisfied"; 3]);
        assert_help_error_msg(err.clone(), "*x <= u16::MAX");
        assert_fails(err, 3);
    }
}

test_verify_one_file! {
    #[test] print_ok verus_code! {
        use vstd::*;

        // TODO: add std::io::* specs in general to vstd
        // For now, users can add their own (e.g. with "requires true"):
        pub assume_specification [std::io::_print] (_0: std::fmt::Arguments<'_>);

        fn test() {
            println!("ok");
            println!("ok {}!", 2);
            println!("ok {}!", &(2 + 2));
            println!("ok {:?}!", &(2 + 2));
            println!("ok {:04}!", &(2 + 2));
            let u = 5usize + 5usize;
            let x = "hello";
            println!("ok {} then {} then {} and {}", &(2 + 2), true, x, u);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] panic_ok verus_code! {
        use vstd::*;
        fn test() {
            if 2 + 2 == 3 { panic!("{} = {}", 2 + 2, 3); }
            assert!(2 + 2 == 4);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] panic_fails verus_code! {
        use vstd::*;
        fn test1() {
            panic!(); // FAILS
        }
        fn test2() {
            panic!("{} = {}", 2 + 2, 3); // FAILS
        }
        fn test3() {
            assert!(2 + 2 == 3); // FAILS
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 3);
        assert!(err.errors.iter().all(|e| e.rendered.contains("precondition not satisfied")));
    }
}

test_verify_one_file! {
    // `Drop::drop` is not in the function map, so pruning could not determine its mask and
    // dropped the invariant-mask set operations that the mask check below still uses (crash
    // "unknown function: vstd::iset::ISet::subset_of" instead of this error)
    #[test] drop_opens_invariants_none_calls_fn_with_default_mask verus_code! {
        use vstd::prelude::*;
        fn f() no_unwind {}
        pub struct S;
        impl Drop for S {
            fn drop(&mut self)
                opens_invariants none
                no_unwind
            {
                f(); // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // as above, for an impl of an external trait (also not in the function map)
    #[test] external_trait_impl_opens_invariants_none_calls_fn_with_default_mask verus_code! {
        use vstd::prelude::*;
        #[verifier::external]
        trait MyTrait {
            fn foo();
        }
        fn f() no_unwind {}
        pub struct S;
        impl MyTrait for S {
            fn foo()
                opens_invariants none
                no_unwind
            {
                f(); // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] assert_eq_ok verus_code! {
        use vstd::*;
        fn test(x: u64, v: Vec<u8>) requires x < 10, v.len() == 2 {
            assert_eq!(x + 0, x);
            assert_ne!(x, x + 1);
            assert_eq!(v.len(), 2, "len is {}", v.len());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] assert_eq_fails verus_code! {
        use vstd::*;
        fn test1(x: u64) {
            assert_eq!(x, 3); // FAILS
        }
        fn test2(x: u64) {
            assert_ne!(x, 3, "x is {}", x); // FAILS
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 2);
        assert!(err.errors.iter().all(|e| e.rendered.contains("precondition not satisfied")));
    }
}

test_verify_one_file! {
    #[test] maybe_uninit_write verus_code! {
        use core::mem::MaybeUninit;
        use vstd::prelude::*;
        use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

        fn test() {
            let mut m: MaybeUninit<u8> = MaybeUninit::uninit();
            let r = m.write(5);
            assert(*r == 5);
            *r = 7;
            assert(m.mem_contents().is_init());
            assert(m.mem_contents().value() == 7);
            let v = unsafe { m.assume_init() };
            assert(v == 7);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] slice_unchecked_specs verus_code! {
        use vstd::prelude::*;

        fn get_usize(s: &[u8], i: usize) requires i < s.len() {
            let x = unsafe { s.get_unchecked(i) };
            assert(*x == s@[i as int]);
        }

        fn get_range(s: &[u8], a: usize, b: usize) requires a <= b <= s.len() {
            let sub = unsafe { s.get_unchecked(a..b) };
            assert(sub@ == s@.subrange(a as int, b as int));
        }

        fn get_mut(s: &mut [u8], i: usize) requires i < old(s).len() {
            let x = unsafe { s.get_unchecked_mut(i) };
            assert(*x == old(s)@[i as int]);
            *x = 7u8;
            assert(s@ == old(s)@.update(i as int, 7u8));
        }

        fn split(s: &[u8], mid: usize) requires mid <= s.len() {
            let (l, r) = unsafe { s.split_at_unchecked(mid) };
            assert(l@ == s@.subrange(0, mid as int));
            assert(r@ == s@.subrange(mid as int, s@.len() as int));
        }

        fn split_mut(s: &mut [u8], mid: usize) requires mid <= old(s).len() {
            let (l, r) = unsafe { s.split_at_mut_unchecked(mid) };
            let ghost lv = l@;
            let ghost rv = r@;
            assert(lv == old(s)@.subrange(0, mid as int));
            assert(rv == old(s)@.subrange(mid as int, old(s)@.len() as int));
            assert(s@ == lv + rv);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] maybe_uninit_array_assume_init verus_code! {
        use core::mem::MaybeUninit;
        use vstd::prelude::*;
        use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

        fn test() {
            let a = [MaybeUninit::new(1u8), MaybeUninit::new(2u8)];
            let r = unsafe { MaybeUninit::array_assume_init(a) };
            assert(r@[0] == 1u8);
            assert(r@[1] == 2u8);
        }

        fn test_generic<T>(a: [MaybeUninit<T>; 2])
            requires
                forall|i: int| #![auto] 0 <= i < 2 ==> a@[i].mem_contents().is_init(),
        {
            let r = unsafe { MaybeUninit::array_assume_init(a) };
            assert(r@[0] == a@[0].mem_contents().value());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] maybe_uninit_array_assume_init_requires_init verus_code! {
        use core::mem::MaybeUninit;
        use vstd::prelude::*;

        fn test() {
            let a = [MaybeUninit::new(1u8), MaybeUninit::<u8>::uninit()];
            let _r = unsafe { MaybeUninit::array_assume_init(a) };
        }
    } => Err(err) => {
        assert!(err.errors.iter().all(|e| e.rendered.contains("precondition not satisfied")));
    }
}

test_verify_one_file! {
    #[test] nonnull_specs verus_code! {
        use vstd::prelude::*;
        use core::ptr::NonNull;

        fn roundtrip(ptr: *mut u8)
            requires ptr@.addr != 0,
        {
            let nn = unsafe { NonNull::new_unchecked(ptr) };
            let back = nn.as_ptr();
            assert(back == ptr);
        }

        fn new_some(ptr: *mut u8)
            requires ptr@.addr != 0,
        {
            let o = NonNull::new(ptr);
            assert(o is Some);
            if let Some(nn) = o {
                assert(nn.as_ptr() == ptr);
            }
        }

        fn new_none(ptr: *mut u8)
            requires ptr@.addr == 0,
        {
            let o = NonNull::new(ptr);
            assert(o is None);
        }

        fn invariant<T>(nn: NonNull<T>) {
            broadcast use vstd::std_specs::ptr::axiom_nonnull_addr_nonzero;
            assert(nn.as_ptr()@.addr != 0);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] from_le_bytes verus_code! {
        use vstd::prelude::*;
        use vstd::bytes::*;

        fn test_u8(b: [u8; 1]) {
            let x = u8::from_le_bytes(b);
            assert(x == b[0]);
            let y = u8::from_le_bytes([0x2a]);
            assert(y == 0x2a);
        }

        fn test_u16(b: [u8; 2]) {
            let x = u16::from_le_bytes(b);
            assert(x == spec_u16_from_le_bytes(b@));
            let y = u16_from_le_bytes(b.as_slice());
            assert(x == y);
        }

        fn test_u32(b: [u8; 4]) {
            let x = u32::from_le_bytes(b);
            assert(x == spec_u32_from_le_bytes(b@));
            let y = u32_from_le_bytes(b.as_slice());
            assert(x == y);
        }

        fn test_u64(b: [u8; 8]) {
            let x = u64::from_le_bytes(b);
            assert(x == spec_u64_from_le_bytes(b@));
            let y = u64_from_le_bytes(b.as_slice());
            assert(x == y);
        }

        fn test_round_trip(w: u16, x: u32, y: u64, bw: [u8; 2], bx: [u8; 4], by: [u8; 8])
            requires
                bw@ == spec_u16_to_le_bytes(w),
                bx@ == spec_u32_to_le_bytes(x),
                by@ == spec_u64_to_le_bytes(y),
        {
            proof {
                lemma_auto_spec_u16_to_from_le_bytes();
                lemma_auto_spec_u32_to_from_le_bytes();
                lemma_auto_spec_u64_to_from_le_bytes();
                // triggers of the u16 and u32 lemmas
                assert(spec_u16_to_le_bytes(w).len() == 2);
                assert(spec_u32_to_le_bytes(x).len() == 4);
            }
            let w2 = u16::from_le_bytes(bw);
            let x2 = u32::from_le_bytes(bx);
            let y2 = u64::from_le_bytes(by);
            assert(w2 == w);
            assert(x2 == x);
            assert(y2 == y);
        }

        fn test_value() {
            let b: [u8; 8] = [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01];
            let x = u64::from_le_bytes(b);
            proof {
                let v: u64 = 0x0102_0304_0506_0708;
                assert({
                    &&& (v & 0xff) as u8 == 0x08
                    &&& ((v >> 8) & 0xff) as u8 == 0x07
                    &&& ((v >> 16) & 0xff) as u8 == 0x06
                    &&& ((v >> 24) & 0xff) as u8 == 0x05
                    &&& ((v >> 32) & 0xff) as u8 == 0x04
                    &&& ((v >> 40) & 0xff) as u8 == 0x03
                    &&& ((v >> 48) & 0xff) as u8 == 0x02
                    &&& ((v >> 56) & 0xff) as u8 == 0x01
                }) by (bit_vector) requires v == 0x0102_0304_0506_0708u64;
                spec_u64_to_le_bytes_to_open(v);
                assert(spec_u64_to_le_bytes(v) =~= b@);
                lemma_auto_spec_u64_to_from_le_bytes();
            }
            assert(x == 0x0102_0304_0506_0708u64);
            assert(x == 0x0807_0605_0403_0201u64); // FAILS
        }

        fn test_no_unwind(bv: [u8; 1], bw: [u8; 2], bx: [u8; 4], by: [u8; 8])
            no_unwind
        {
            let _ = u8::from_le_bytes(bv);
            let _ = u16::from_le_bytes(bw);
            let _ = u32::from_le_bytes(bx);
            let _ = u64::from_le_bytes(by);
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] reverse_bits verus_code! {
        use vstd::prelude::*;

        fn test_spec_and_involution(a: u8, b: u16, c: u32, d: u64) {
            let ra = a.reverse_bits();
            let rb = b.reverse_bits();
            let rc = c.reverse_bits();
            let rd = d.reverse_bits();
            assert(ra == a.reverse_bits());
            assert(ra.reverse_bits() == a);
            assert(rb.reverse_bits() == b);
            assert(rc.reverse_bits() == c);
            assert(rd.reverse_bits() == d);
        }

        fn test_bits(x: u32) {
            let r = x.reverse_bits();
            assert((r >> 31u32) & 1u32 == (x >> sub(31u32, 31u32)) & 1u32);
            assert((r >> 0u32) & 1u32 == (x >> sub(31u32, 0u32)) & 1u32);
            assert((x >> sub(31u32, 31u32)) & 1u32 == x & 1u32) by (bit_vector);
            assert((r >> 31u32) & 1u32 == x & 1u32);
        }

        fn test_value() {
            let r = 6u8.reverse_bits();
            assert(r == 0x60u8) by (bit_vector)
                requires
                    (r >> 0u8) & 1u8 == (6u8 >> 7u8) & 1u8,
                    (r >> 1u8) & 1u8 == (6u8 >> 6u8) & 1u8,
                    (r >> 2u8) & 1u8 == (6u8 >> 5u8) & 1u8,
                    (r >> 3u8) & 1u8 == (6u8 >> 4u8) & 1u8,
                    (r >> 4u8) & 1u8 == (6u8 >> 3u8) & 1u8,
                    (r >> 5u8) & 1u8 == (6u8 >> 2u8) & 1u8,
                    (r >> 6u8) & 1u8 == (6u8 >> 1u8) & 1u8,
                    (r >> 7u8) & 1u8 == (6u8 >> 0u8) & 1u8,
            ;
        }

        fn test_no_unwind(a: u8, b: u16, c: u32, d: u64)
            no_unwind
        {
            let _ = a.reverse_bits();
            let _ = b.reverse_bits();
            let _ = c.reverse_bits();
            let _ = d.reverse_bits();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] trailing_zeros_u128_usize verus_code! {
        use vstd::prelude::*;

        fn test_u128(x: u128)
            requires x != 0,
        {
            let t = x.trailing_zeros();
            assert(t < 128);
            assert((x >> t as u128) & 1u128 == 1u128);
            // the low bit is clear whenever there is at least one trailing zero
            assert(t > 0 ==> (x >> 0u128) & 1u128 == 0u128);
        }

        fn test_u128_zero() {
            let t = 0u128.trailing_zeros();
            assert(t == 128);
        }

        fn test_usize(x: usize)
            requires x != 0,
        {
            let t = x.trailing_zeros();
            assert(t < usize::BITS);
            assert((x >> t as usize) & 1usize == 1usize);
        }

        fn test_usize_zero() {
            let t = 0usize.trailing_zeros();
            assert(t == usize::BITS);
        }

        spec fn spec_tz(x: usize) -> u32 {
            x.trailing_zeros()
        }

        proof fn test_usize_spec(x: usize)
            requires x != 0,
        {
            assert(spec_tz(x) < usize::BITS);
        }

        fn test_wrong(x: u128)
            requires x != 0,
        {
            let t = x.trailing_zeros();
            assert(t == 0); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] leading_zeros_u128_usize verus_code! {
        use vstd::prelude::*;

        fn test_u128(x: u128)
            requires x != 0,
        {
            let l = x.leading_zeros();
            assert(l < 128);
            assert((x >> sub(127u128, l as u128)) & 1u128 != 0u128);
            assert(x >> sub(128u128, l as u128) == 0);
        }

        fn test_u128_top() {
            let l = u128::MAX.leading_zeros();
            assert((u128::MAX >> 127u128) & 1u128 == 1u128) by (bit_vector);
            assert(l == 0);
        }

        fn test_usize(x: usize)
            requires x != 0,
        {
            let l = x.leading_zeros();
            assert(l < usize::BITS);
            assert(x >> sub(usize::BITS as usize, l as usize) == 0);
        }

        fn test_usize_zero() {
            let l = 0usize.leading_zeros();
            assert(l == usize::BITS);
        }

        fn test_wrong(x: usize)
            requires x != 0,
        {
            let l = x.leading_zeros();
            assert(l == 0); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] count_ones verus_code! {
        use vstd::prelude::*;

        fn test_bounds(a: u8, b: u16, c: u32, d: u64, e: u128, f: usize) {
            assert(a.count_ones() <= 8);
            assert(b.count_ones() <= 16);
            assert(c.count_ones() <= 32);
            assert(d.count_ones() <= 64);
            assert(e.count_ones() <= 128);
            assert(f.count_ones() <= usize::BITS);
        }

        fn test_zero(a: u8, f: usize) {
            let ca = a.count_ones();
            assert(ca == 0 <==> a == 0);
            let cf = f.count_ones();
            assert(cf == 0 <==> f == 0);
            assert(0u64.count_ones() == 0);
        }

        fn test_nonzero(x: u32)
            requires x != 0,
        {
            let c = x.count_ones();
            assert(c >= 1);
        }

        fn test_no_unwind(a: u8, b: u16, c: u32, d: u64, e: u128, f: usize)
            no_unwind
        {
            let _ = a.count_ones();
            let _ = b.count_ones();
            let _ = c.count_ones();
            let _ = d.count_ones();
            let _ = e.count_ones();
            let _ = f.count_ones();
        }

        fn test_wrong(x: u64)
            requires x != 0,
        {
            let c = x.count_ones();
            assert(c == 1); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] count_ones_values verus_code! {
        use vstd::prelude::*;
        use vstd::bits::nat_count_ones;

        fn test_small_values() {
            assert(1u32.count_ones() == 1);
            assert(0u8.count_ones() == 0);
            assert(1u128.count_ones() == 1);
            assert(1usize.count_ones() == 1);
            let c = 1u64.count_ones();
            assert(c == 1);
        }

        fn test_values_with_fuel() {
            assert(4u16.count_ones() == 1) by {
                reveal_with_fuel(nat_count_ones, 3);
            }
            let c = 7u32.count_ones();
            assert(c == 3) by {
                reveal_with_fuel(nat_count_ones, 3);
            }
        }

        proof fn test_values_by_compute() {
            assert(0xffu8.count_ones() == 8) by (compute);
            assert(0xffff_ffff_ffff_ffffu64.count_ones() == 64) by (compute);
            assert(0x8000_0000_0000_0000_0000_0000_0000_0001u128.count_ones() == 2) by (compute);
        }

        spec fn spec_count_ones(x: u8) -> u32 {
            x.count_ones()
        }

        proof fn test_spec_values() {
            assert(spec_count_ones(1) == 1);
            assert(spec_count_ones(6) == 2) by (compute);
        }

        proof fn test_wrong() {
            reveal_with_fuel(nat_count_ones, 2);
            assert(2u32.count_ones() == 2); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] termination_impl_no_precondition_allowed verus_code! {
        use vstd::prelude::*;

        struct X { }

        impl std::process::Termination for X {
            fn report(self) -> std::process::ExitCode
                requires false
            {
                loop{}
            }
        }

        fn main() -> X {
            X { }
        }
    } => Err(err) => assert_vir_error_msg(err, "trait method implementation cannot declare `requires` clauses; these can only be inherited from the trait declaration")
}

test_verify_one_file! {
    #[test] autoderive_clone_structs_enums verus_code! {
        use vstd::prelude::*;

        #[derive(Clone)]
        pub struct Single {
        }

        fn test1() {
            let x = Single { };
            let y = x.clone();
            assert(y == Single { });
        }

        #[derive(Clone)]
        pub struct X {
            pub a: u64
        }

        fn test2() {
            let x = X { a: 20 };
            let y = x.clone();
            assert(y.a == 20);
        }

        #[derive(Clone)]
        pub struct X2 {
            pub x: X,
        }

        fn test3() {
            let x2 = X2 { x: X { a: 20 } };
            let y = x2.clone();
            assert(y.x.a == 20);
        }

        #[derive(Clone)]
        pub enum Option<A> {
            Some(A),
            None,
        }

        fn test4() {
            let x = Option::<u64>::None;
            let y = x.clone();
            assert(y == Option::<u64>::None);
        }

        fn test5() {
            let x = Option::Some(X2 { x: X { a: 5 } });
            let y = x.clone();
            assert(y == Option::Some(X2 { x: X { a: 5 } }));
        }

        pub trait Tr {
            type R: Clone;
        }

        #[derive(Clone)]
        pub enum ComplexOption<A: Tr> {
            Some(A::R),
            None,
        }

        #[derive(Clone)]
        pub struct Z;

        impl Tr for Z {
            type R = X2;
        }

        fn test6() {
            let x = ComplexOption::<Z>::Some(X2 { x: X { a: 5 } });
            let y = x.clone();
            assert(y == ComplexOption::<Z>::Some(X2 { x: X { a: 5 } }));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] autoderive_clone_with_visibility verus_code! {
        #[derive(Clone)]
        pub struct X {
            pub a: u64
        }

        #[derive(Clone)]
        pub struct X2 {
            pub x: X,
        }

        mod inner_mod {
            use vstd::prelude::*;
            use super::X2;
            use super::X;

            #[derive(Clone)]
            pub(crate) struct Foo {
                pub j: u64,
                x: X2,
            }

            fn test_from_inside() {
                let foo = Foo { j: 1, x: X2 { x: X { a: 2 } } };
                let foo2 = foo.clone();
                assert(foo2 == Foo { j: 1, x: X2 { x: X { a: 2 } } });
            }

            pub(crate) fn new() -> Foo {
                Foo { j: 1, x: X2 { x: X { a: 2 } } }
            }
        }
        use inner_mod::Foo;

        fn test_from_outside() {
            let foo = inner_mod::new();
            let foo2 = foo.clone();
        }
    } => Ok(())
}

/// The types the drop-check tests drop
const DROP_TYPES: &str = code_str! {
    use vstd::prelude::*;
    use vstd::invariant::*;
    // a type whose `Drop` impl Verus does not check, so it may unwind
    struct PanickingDrop;
    impl Drop for PanickingDrop {
        fn drop(&mut self) { panic!("unverified Drop panicked"); }
    }
    verus! {
    #[verifier::external_type_specification]
    struct ExPanickingDrop(PanickingDrop);
    // a type whose `Drop` impl Verus checks, so it is no_unwind
    pub struct VerifiedDrop { pub x: u8 }
    impl Drop for VerifiedDrop {
        fn drop(&mut self)
            opens_invariants none
            no_unwind
        { }
    }
    struct P;
    impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
    }
};

test_verify_one_file! {
    // (a) a `no_unwind` function drops a value whose `Drop` impl Verus does not check (#2949)
    #[test] check_drops_no_unwind_unverified DROP_TYPES.to_string() + verus_code_str! {
        fn f(d: PanickingDrop) no_unwind { }
    } => Err(err) => assert_vir_error_msg(err, "whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a `no_unwind` function may drop a value whose `Drop` impl Verus checks
    #[test] check_drops_no_unwind_verified DROP_TYPES.to_string() + verus_code_str! {
        fn f(v: VerifiedDrop) no_unwind { }
    } => Ok(())
}

test_verify_one_file! {
    // a function that may unwind may drop anything
    #[test] check_drops_may_unwind DROP_TYPES.to_string() + verus_code_str! {
        fn f(d: PanickingDrop) { }
    } => Ok(())
}

test_verify_one_file! {
    // a `no_unwind` function that moves the value out does not drop it, and the spec copy that
    // time-travel prevention makes of an exec variable used in spec code is not dropped either
    #[test] check_drops_no_unwind_moved_out DROP_TYPES.to_string() + verus_code_str! {
        fn f(d: PanickingDrop) -> (r: PanickingDrop)
            ensures r == d,
            no_unwind
        {
            let x = d;
            assert(x == d);
            x
        }
    } => Ok(())
}

test_verify_one_file! {
    // (b) an unwinding drop in a local invariant block would exit it early
    #[test] check_drops_local_invariant_block DROP_TYPES.to_string() + verus_code_str! {
        fn f(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            open_local_invariant!(i => inner => {
                let x = d;
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "whose `Drop` impl is not verified, in an invariant block")
}

test_verify_one_file! {
    // a drop that cannot unwind is fine in a local invariant block
    #[test] check_drops_local_invariant_block_verified DROP_TYPES.to_string() + verus_code_str! {
        fn f(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, v: VerifiedDrop) {
            open_local_invariant!(i => inner => {
                let x = v;
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    // (c) a drop in an atomic invariant block is a step of its own, even if Verus checks the `Drop` impl (#778)
    #[test] check_drops_atomic_invariant_block DROP_TYPES.to_string() + verus_code_str! {
        fn f(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, v: VerifiedDrop) {
            open_atomic_invariant!(i => inner => {
                let x = v;
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "in an atomic invariant block, but running its `Drop` impl is not one atomic step")
}

test_verify_one_file! {
    // a drop after the block has closed is fine
    #[test] check_drops_after_atomic_invariant_block DROP_TYPES.to_string() + verus_code_str! {
        fn f(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: PanickingDrop) {
            open_atomic_invariant!(i => inner => {
                let y: u8 = 1;
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    // (c) a drop in an atomic function
    #[test] check_drops_atomic_function DROP_TYPES.to_string() + verus_code_str! {
        #[verifier::atomic]
        fn f(v: VerifiedDrop)
            opens_invariants none
            no_unwind
        { }
    } => Err(err) => assert_vir_error_msg(err, "in an atomic function, but running its `Drop` impl is not one atomic step")
}

test_verify_one_file! {
    // invariant blocks in closures are checked too
    #[test] check_drops_closure_atomic_invariant_block DROP_TYPES.to_string() + verus_code_str! {
        fn f(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, v: VerifiedDrop) {
            let c = move || {
                open_atomic_invariant!(i => inner => {
                    let x = v;
                });
            };
        }
    } => Err(err) => assert_vir_error_msg(err, "in an atomic invariant block, but running its `Drop` impl is not one atomic step")
}

test_verify_one_file! {
    // an atomic block inside a local one: the drop after the atomic block closes is in the local block only
    #[test] check_drops_nested_invariant_blocks DROP_TYPES.to_string() + verus_code_str! {
        fn f(Tracked(li): Tracked<&LocalInvariant<int, u8, P>>, Tracked(ai): Tracked<&AtomicInvariant<int, u8, P>>, v: VerifiedDrop)
            requires li.namespace() != ai.namespace(),
        {
            open_local_invariant!(li => inner => {
                open_atomic_invariant!(ai => inner2 => {
                    let y: u8 = 1;
                });
                let x = v;
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    // a value moved into a trait method resolves to the verified impl, whose own drops are checked
    #[test] check_drops_trait_method_resolved DROP_TYPES.to_string() + verus_code_str! {
        trait T { fn take(self, d: VerifiedDrop) no_unwind; }
        struct S;
        impl T for S { fn take(self, d: VerifiedDrop) { } }
        fn f(s: S, v: VerifiedDrop) no_unwind {
            s.take(v);
        }
    } => Ok(())
}

test_verify_one_file! {
    // the type argument is not checked where Verus does not rely on the callee being no_unwind
    #[test] check_drops_type_argument_may_unwind_caller DROP_TYPES.to_string() + verus_code_str! {
        fn consume<T>(x: T) no_unwind { }
        fn f(d: PanickingDrop) { consume(d); }
    } => Ok(())
}

test_verify_one_file! {
    // `Option::<T>::unwrap_or` is `no_unwind` in vstd, and drops `default` inside std when the
    // option is `Some`: that drop may unwind
    #[test] check_drops_callee_unwrap_or DROP_TYPES.to_string() + verus_code_str! {
        fn f(o: Option<PanickingDrop>, d: PanickingDrop) -> PanickingDrop no_unwind {
            o.unwrap_or(d)
        }
    } => Err(err) => assert_vir_error_msg(err, "this calls `std::option::Option::<T>::unwrap_or`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}

test_verify_one_file! {
    // a type invariant is left broken by the unwinding drop inside the callee
    #[test] check_drops_callee_unwrap_or_field_borrow DROP_TYPES.to_string() + verus_code_str! {
        pub struct B { x: u32 }
        impl B {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x > 0 }
            pub fn go(&mut self, o: Option<PanickingDrop>, d: PanickingDrop) -> PanickingDrop {
                helper(&mut self.x, o, d)
            }
        }
        fn helper(x: &mut u32, o: Option<PanickingDrop>, d: PanickingDrop) -> (t: PanickingDrop)
            ensures *final(x) > 0,
            no_unwind
        {
            *x = 0;
            let t = o.unwrap_or(d);
            *x = 1;
            t
        }
    } => Err(err) => assert_vir_error_msg(err, "this calls `std::option::Option::<T>::unwrap_or`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}

test_verify_one_file! {
    // `Result::<T, E>::ok` drops the error
    #[test] check_drops_callee_result_ok DROP_TYPES.to_string() + verus_code_str! {
        fn f(r: Result<u8, PanickingDrop>) -> Option<u8> no_unwind {
            r.ok()
        }
    } => Err(err) => assert_vir_error_msg(err, "this calls `std::result::Result::<T, E>::ok`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}

test_verify_one_file! {
    // `Result::<T, E>::err` drops the value
    #[test] check_drops_callee_result_err DROP_TYPES.to_string() + verus_code_str! {
        fn f(r: Result<PanickingDrop, u8>) -> Option<u8> no_unwind {
            r.err()
        }
    } => Err(err) => assert_vir_error_msg(err, "this calls `std::result::Result::<T, E>::err`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}

test_verify_one_file! {
    // a generic `no_unwind` function of this crate called with types that have no `Drop` impl to run
    #[test] check_drops_callee_generic_verified DROP_TYPES.to_string() + verus_code_str! {
        fn consume<T>(x: T) no_unwind { }
        fn g(d: &PanickingDrop) no_unwind { consume::<&PanickingDrop>(d); }
        fn h(v: Vec<u8>) no_unwind { consume(v); }
    } => Ok(())
}

test_verify_one_file! {
    // (the same call with a value of the unverified type)
    #[test] check_drops_callee_generic_verified_rejected DROP_TYPES.to_string() + verus_code_str! {
        fn consume<T>(x: T) no_unwind { }
        fn f(d: Option<PanickingDrop>) no_unwind { consume::<Option<PanickingDrop>>(d); }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // an instantiation that may drop through a `&mut` type argument
    // (checked on the monomorphized instances: the instance `set::<&mut Vec<PanickingDrop>>` drops only a reference)
    #[test] check_drops_callee_mut_ref_type_argument DROP_TYPES.to_string() + verus_code_str! {
        fn set<T>(x: T) no_unwind { }
        fn f(v: &mut Vec<PanickingDrop>) no_unwind { set::<&mut Vec<PanickingDrop>>(v); }
    } => Ok(())
}

test_verify_one_file! {
    // an unwinding drop in a callee of an invariant block exits it early (the callee is
    // `opens_invariants none no_unwind`, so Verus accepts the call in the block)
    #[test] check_drops_callee_local_invariant_block DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn f(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // `Box<T>` with `T: ?Sized` is a sized value that the callee drops: a slice is watched by
    // its element type
    #[test] check_drops_callee_unsized_slice DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T: ?Sized>(d: Box<T>) no_unwind { }
        fn f(d: Box<[PanickingDrop]>) no_unwind { eat::<[PanickingDrop]>(d); }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // the drop glue of a `dyn` type argument is not known
    #[test] check_drops_callee_unsized_dyn DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { }
        fn eat<T: ?Sized>(d: Box<T>) no_unwind { }
        fn f(d: Box<dyn Tr>) no_unwind { eat::<dyn Tr>(d); }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `dyn Tr` in a `no_unwind` function, whose drop glue is not known here")
}

test_verify_one_file! {
    // the same in an invariant block, with a callee Verus accepts there
    #[test] check_drops_callee_unsized_invariant_block DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T: ?Sized>(d: Box<T>) opens_invariants none no_unwind { }
        fn f(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: Box<[PanickingDrop]>) {
            open_local_invariant!(i => inner => {
                eat::<[PanickingDrop]>(d);
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // controls: unsized type arguments without drop glue or with a verified `Drop` impl
    #[test] check_drops_callee_unsized_controls DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T: ?Sized>(d: Box<T>) no_unwind { }
        fn a(d: Box<[u8]>) no_unwind { eat::<[u8]>(d); }
        fn b(d: Box<str>) no_unwind { eat::<str>(d); }
        fn c(d: Box<[VerifiedDrop]>) no_unwind { eat::<[VerifiedDrop]>(d); }
    } => Ok(())
}

test_verify_one_file! {
    // A generic function relies on drops of its type parameter's values in an invariant block
    // (here through a callee): this is checked where the parameter is instantiated
    #[test] check_drops_generic_invariant_block_callee DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // the same for a `T` value dropped in the block itself
    #[test] check_drops_generic_invariant_block_drop DROP_TYPES.to_string() + verus_code_str! {
        fn h<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            open_local_invariant!(i => inner => {
                let x = d;
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in an invariant block")
}

test_verify_one_file! {
    // an atomic invariant block: running any `Drop` impl is a step of its own
    #[test] check_drops_generic_atomic_invariant_block DROP_TYPES.to_string() + verus_code_str! {
        fn h<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
            open_atomic_invariant!(i => inner => {
                let x = d;
            });
        }
        fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: VerifiedDrop) {
            h(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `VerifiedDrop` in an atomic invariant block, but running its `Drop` impl is not one atomic step (move the value out)")
}

test_verify_one_file! {
    // the reliance is passed on through generic callers, also recursive ones
    #[test] check_drops_generic_invariant_block_chain DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h2<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T, n: u8)
            decreases n,
        {
            if n == 0 {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            } else {
                h2(Tracked(i), d, (n - 1) as u8);
            }
        }
        fn h1<Q>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: Q) {
            h2(Tracked(i), d, 3);
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h1(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a generic caller that must not unwind passes the reliance on
    #[test] check_drops_generic_invariant_block_no_unwind_caller DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) no_unwind {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn n<Q>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: Q) no_unwind {
            h(Tracked(i), d);
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            n(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a generic impl of a trait method, called through a type parameter whose impl is chosen
    // where the function is instantiated
    #[test] check_drops_generic_invariant_block_trait_method DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        trait Run { fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T); }
        struct S;
        impl Run for S {
            fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            }
        }
        fn call<R: Run, T>(r: &R, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            r.run(Tracked(i), d);
        }
        fn go(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            call(s, Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // the block is in a closure of the generic function
    #[test] check_drops_generic_invariant_block_closure DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            let c = move || {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            };
            c();
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // A projection `S::A` is named in the summary of the function and normalized where `S` is
    // instantiated
    #[test] check_drops_generic_invariant_block_assoc_type DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { type A; }
        struct Q;
        impl Tr for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a projection with generic arguments (of the trait and of the function), passed on by a
    // generic caller, nested, and equal to another type parameter
    #[test] check_drops_generic_invariant_block_assoc_type_args DROP_TYPES.to_string() + verus_code_str! {
        trait Tr<X> { type A; }
        struct Q;
        impl Tr<Vec<u8>> for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<X, S: Tr<Vec<X>>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn k<Y, R: Tr<Vec<Y>>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: R::A) {
            h::<Y, R>(Tracked(i), d);
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            k::<u8, Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    #[test] check_drops_generic_invariant_block_assoc_type_nested DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { type A: Tr0; }
        trait Tr0 { type B; }
        struct M;
        struct Q;
        impl Tr0 for M { type B = PanickingDrop; }
        impl Tr for Q { type A = M; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: <S::A as Tr0>::B) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // `S::A` equals the type parameter `U` in the function's environment: the summary names `U`
    #[test] check_drops_generic_invariant_block_assoc_type_is_param DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { type A; }
        struct Q;
        impl Tr for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr<A = U>, U>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<Q, PanickingDrop>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a trait method called on a projection: the impl is chosen where the projection is known
    #[test] check_drops_generic_invariant_block_assoc_type_self DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { type A; }
        struct Q;
        struct S;
        impl Tr for Q { type A = S; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        trait Run { fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T); }
        impl Run for S {
            fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            }
        }
        fn call<R: Tr, T>(r: &R::A, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) where R::A: Run {
            r.run(Tracked(i), d);
        }
        fn go(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            call::<Q, PanickingDrop>(s, Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a `no_unwind` function that drops a projection: relied on at every use
    // (the check of the body of each function rejects it, as the generic body shows the drop)
    #[test] check_drops_no_unwind_assoc_type DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { type A; }
        struct Q;
        impl Tr for Q { type A = PanickingDrop; }
        fn nu<S: Tr>(d: S::A) opens_invariants none no_unwind { let x = d; }
        fn go(d: PanickingDrop) {
            nu::<Q>(d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `<S as Tr>::A` in a `no_unwind` function")
}

test_verify_one_file! {
    // a generic function with an invariant block that drops a value whose type does not depend
    // on the type parameter, and that nothing in the crate instantiates: no instance shows the
    // drop, and a crate that imports the function can call it, so the check of the generic body
    // rejects it
    #[test] check_drops_generic_invariant_block_independent_type DROP_TYPES.to_string() + verus_code_str! {
        fn f<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            open_local_invariant!(i => inner => {
                let x = d;
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "whose `Drop` impl is not verified, in an invariant block")
}

test_verify_one_file! {
    // control: the same function with a type whose `Drop` impl is verified
    #[test] check_drops_generic_invariant_block_independent_type_verified DROP_TYPES.to_string() + verus_code_str! {
        fn f<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: VerifiedDrop) {
            open_local_invariant!(i => inner => {
                let x = d;
            });
        }
    } => Ok(())
}

test_verify_one_file! {
    // controls: projections that normalize to a type without a `Drop` impl, or that nobody
    // instantiates with one
    #[test] check_drops_generic_invariant_block_assoc_type_controls DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { type A; }
        trait Tr2<X> { type A; }
        trait Tr0 { type B; }
        struct Q;
        struct Q8;
        struct M8;
        impl Tr for Q { type A = PanickingDrop; }
        impl Tr for Q8 { type A = u8; }
        impl Tr2<u8> for Q8 { type A = VerifiedDrop; }
        impl Tr0 for M8 { type B = u8; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn h2<S: Tr2<u8>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn k<R: Tr>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: R::A) {
            h::<R>(Tracked(i), d);
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, e: u8, f: VerifiedDrop) {
            h::<Q8>(Tracked(i), e);
            k::<Q8>(Tracked(i), e);
            h2::<Q8>(Tracked(i), f);
        }
    } => Ok(())
}

test_verify_one_file! {
    // an array in the arguments of a trait that a bound names is named in the summary: the use
    // normalizes `<S as Tr<[u8; 2]>>::A` for its own `S`
    #[test] check_drops_generic_invariant_block_array_arg DROP_TYPES.to_string() + verus_code_str! {
        trait Tr<X> { type A; }
        struct Q;
        impl Tr<[u8; 2]> for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr<[u8; 2]>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // the length of the array is a const parameter of the function
    #[test] check_drops_generic_invariant_block_array_const_param DROP_TYPES.to_string() + verus_code_str! {
        trait Tr<X> { type A; }
        struct Q;
        impl Tr<[u8; 4]> for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<const N: usize, S: Tr<[u8; N]>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<4, Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a constant in the arguments of a trait
    #[test] check_drops_generic_invariant_block_const_arg DROP_TYPES.to_string() + verus_code_str! {
        trait Tr<const B: bool, const N: u8> { type A; }
        struct Q;
        impl Tr<true, 3> for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr<true, 3>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a `dyn` type in the arguments of a trait
    #[test] check_drops_generic_invariant_block_dyn_arg DROP_TYPES.to_string() + verus_code_str! {
        trait Tr<X> { type A; }
        trait Z {}
        struct Q;
        impl Tr<Box<dyn Z>> for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr<Box<dyn Z>>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a trait method called on a bound with an array argument: the entry in the summary names
    // the array
    #[test] check_drops_generic_invariant_block_trait_method_array_arg DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        trait Run<X> { fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T); }
        struct S;
        impl Run<[u8; 2]> for S {
            fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
                open_local_invariant!(i => inner => {
                eat(d);
            });
            }
        }
        fn call<R: Run<[u8; 2]>, T>(r: &R, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            r.run(Tracked(i), d);
        }
        fn go(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            call(s, Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a trait method called on a bound whose trait argument is a `dyn` type with an auto trait:
    // the summary names it, and the impl that runs is checked
    #[test] check_drops_generic_invariant_block_trait_method_dyn_send_arg DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        trait Z {}
        trait Run<X: ?Sized> { fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T); }
        struct S;
        impl Run<Box<dyn Z + Send>> for S {
            fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            }
        }
        fn call<R: Run<Box<dyn Z + Send>>, T>(r: &R, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            r.run(Tracked(i), d);
        }
        fn go(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            call(s, Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // the same with a higher-ranked `dyn` type
    #[test] check_drops_generic_invariant_block_trait_method_dyn_hr_arg DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        trait Zh<A> {}
        trait Run<X: ?Sized> { fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T); }
        struct S;
        impl Run<Box<dyn for<'a> Zh<&'a u8>>> for S {
            fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            }
        }
        fn call<R: Run<Box<dyn for<'a> Zh<&'a u8>>>, T>(r: &R, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            r.run(Tracked(i), d);
        }
        fn go(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            call(s, Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a projection with a `dyn` type with auto traits in the arguments of the trait
    #[test] check_drops_generic_invariant_block_dyn_send_arg DROP_TYPES.to_string() + verus_code_str! {
        trait Tr<X: ?Sized> { type A; }
        trait Z {}
        struct Q;
        impl Tr<Box<dyn Z + Send + Sync>> for Q { type A = PanickingDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h<S: Tr<Box<dyn Z + Send + Sync>>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h::<Q>(Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a trait method called on a bound whose trait argument a summary cannot name (a closure
    // type): the placeholder still selects the blanket impl, whose summary is checked
    #[test] check_drops_generic_invariant_block_trait_method_closure_arg DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        trait Run<X> { fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T); }
        struct S;
        impl<X> Run<Box<X>> for S {
            fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            }
        }
        fn call<R: Run<Box<G>>, G, T>(r: &R, g: G, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            r.run(Tracked(i), d);
        }
        fn mid<T>(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            call(s, || {}, Tracked(i), d);
        }
        fn go(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            mid(s, Tracked(i), d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // controls: the shapes above with types that cannot unwind
    #[test] check_drops_generic_invariant_block_dyn_auto_controls DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        trait Z {}
        trait Zh<A> {}
        trait Run<X: ?Sized> { fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T); }
        struct S;
        impl<X: ?Sized> Run<Box<X>> for S {
            fn run<T>(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
                open_local_invariant!(i => inner => {
                    eat(d);
                });
            }
        }
        fn call<R: Run<Box<dyn Z + Send>>, T>(r: &R, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            r.run(Tracked(i), d);
        }
        fn call_hr<R: Run<Box<dyn for<'a> Zh<&'a u8>>>, T>(r: &R, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            r.run(Tracked(i), d);
        }
        trait Tr<X: ?Sized> { type A; }
        struct Q;
        impl Tr<Box<dyn Z + Send + Sync>> for Q { type A = VerifiedDrop; }
        impl Tr<Box<dyn for<'a> Zh<&'a u8>>> for Q { type A = u8; }
        fn h<S: Tr<Box<dyn Z + Send + Sync>>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn h_hr<S: Tr<Box<dyn for<'a> Zh<&'a u8>>>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(s: &S, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: VerifiedDrop, e: VerifiedDrop) {
            call(s, Tracked(i), d);
            call_hr(s, Tracked(i), 7u8);
            h::<Q>(Tracked(i), e);
            h_hr::<Q>(Tracked(i), 7u8);
        }
    } => Ok(())
}

test_verify_one_file! {
    // controls: the same shapes with types that cannot unwind
    #[test] check_drops_generic_invariant_block_named_args_controls DROP_TYPES.to_string() + verus_code_str! {
        trait Tr<X> { type A; }
        trait Tc<const B: bool, const N: u8> { type A; }
        trait Z {}
        struct Q8;
        struct QV;
        impl Tr<[u8; 2]> for Q8 { type A = u8; }
        impl Tr<[u8; 4]> for Q8 { type A = u8; }
        impl Tr<Box<dyn Z>> for Q8 { type A = VerifiedDrop; }
        impl Tc<true, 3> for Q8 { type A = u8; }
        // (the same arguments, a type that panics: not the one the use asks for)
        impl Tc<false, 3> for QV { type A = PanickingDrop; }
        impl Tc<true, 3> for QV { type A = VerifiedDrop; }
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h1<S: Tr<[u8; 2]>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn h2<const N: usize, S: Tr<[u8; N]>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn h3<S: Tr<Box<dyn Z>>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn h4<S: Tc<true, 3>>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: S::A) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, e: u8, f: VerifiedDrop) {
            h1::<Q8>(Tracked(i), e);
            h2::<4, Q8>(Tracked(i), e);
            h3::<Q8>(Tracked(i), f);
            h4::<Q8>(Tracked(i), e);
            h4::<QV>(Tracked(i), VerifiedDrop { x: 1 });
        }
    } => Ok(())
}

test_verify_one_file! {
    // two `impl Trait` parameters are two parameters (they have the same name): the one that
    // the block drops is the second
    #[test] check_drops_generic_invariant_block_impl_trait_params DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, a: impl Sized, d: impl Sized) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h(Tracked(i), 1u8, d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // the parameters of the impl come first (index 0), the `impl Trait` parameters after them
    #[test] check_drops_generic_invariant_block_impl_trait_params_in_impl DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        struct W<T>(Option<T>);
        impl<T> W<T> {
            fn h(&self, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, a: impl Sized, d: impl Sized) {
                open_local_invariant!(i => inner => {
                eat(d);
            });
            }
        }
        fn go(w: &W<u8>, Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            w.h(Tracked(i), 1u8, d);
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control: the value that the block drops is the one that cannot unwind (the other `impl
    // Trait` argument is dropped outside the block)
    #[test] check_drops_generic_invariant_block_impl_trait_params_control DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn h(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, a: impl Sized, d: impl Sized) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            h(Tracked(i), d, 1u8);
        }
    } => Ok(())
}

test_verify_one_file! {
    // controls: generic functions with invariant blocks that drop no `T` value
    #[test] check_drops_generic_invariant_block_controls DROP_TYPES.to_string() + verus_code_str! {
        fn eat_ref<T>(d: &T) opens_invariants none no_unwind { }
        fn eat_copy<T: Copy>(d: T) opens_invariants none no_unwind { }
        fn a<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: &T) {
            open_local_invariant!(i => inner => {
                eat_ref(d);
            });
        }
        fn b<T: Copy>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            open_local_invariant!(i => inner => {
                let x = d;
                eat_copy(d);
            });
        }
        fn c<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) -> T {
            open_local_invariant!(i => inner => {
                let y: u8 = 1;
            });
            d
        }
        fn e<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            let x = d;
            open_local_invariant!(i => inner => {
                let y: u8 = 1;
            });
        }
        // a generic function that drops a `T` in an invariant block is accepted when no caller
        // instantiates `T` with a type whose drop may unwind (it is checked where `T` is
        // instantiated), also with a type whose `Drop` impl is verified
        fn eat<T>(d: T) opens_invariants none no_unwind { }
        fn g<T>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: T) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
        fn g1<Q>(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: Q) {
            g(Tracked(i), d);
        }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: VerifiedDrop, e: u8) {
            g1(Tracked(i), d);
            g1(Tracked(i), e);
        }
    } => Ok(())

}

test_verify_one_file! {
    // `no_unwind when c` is relied on like `no_unwind`: by a caller that proves `c`, and in its body
    #[test] check_drops_no_unwind_when_callee DROP_TYPES.to_string() + verus_code_str! {
        fn eat<T>(d: T) opens_invariants none no_unwind when true { }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, d: PanickingDrop) {
            open_local_invariant!(i => inner => {
                eat(d);
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    #[test] check_drops_no_unwind_when_body DROP_TYPES.to_string() + verus_code_str! {
        fn f(d: PanickingDrop) opens_invariants none no_unwind when true {
            let x = d;
        }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // an atomic callee that drops a value of its type argument runs the value's `Drop` impl,
    // which is a step of its own (also a verified impl), here and where a generic caller is
    // instantiated
    #[test] check_drops_atomic_callee_drop_impl DROP_TYPES.to_string() + verus_code_str! {
        #[verifier::atomic] #[verifier::external_body]
        fn at<T>(d: T) opens_invariants none no_unwind { }
        fn f(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, v: VerifiedDrop) {
            open_atomic_invariant!(i => inner => {
                at(v);
            });
        }
    } => Err(err) => assert_vir_error_msg(err, "this calls `at`, which may drop a `VerifiedDrop`, but running its `Drop` impl is not one atomic step, in an atomic invariant block")
}

test_verify_one_file! {
    #[test] check_drops_atomic_callee_drop_impl_generic DROP_TYPES.to_string() + verus_code_str! {
        #[verifier::atomic] #[verifier::external_body]
        fn at<T>(d: T) opens_invariants none no_unwind { }
        fn h<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
            open_atomic_invariant!(i => inner => {
                at(d);
            });
        }
        fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, v: VerifiedDrop) {
            h(Tracked(i), v);
        }
    } => Err(err) => assert_vir_error_msg(err, "this calls `at`, which may drop a `VerifiedDrop`, but running its `Drop` impl is not one atomic step, in an atomic invariant block")
}

test_verify_one_file! {
    // control: a type without a `Drop` impl
    #[test] check_drops_atomic_callee_drop_impl_controls DROP_TYPES.to_string() + verus_code_str! {
        #[verifier::atomic] #[verifier::external_body]
        fn at<T>(d: T) opens_invariants none no_unwind { }
        fn h<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
            open_atomic_invariant!(i => inner => {
                at(d);
            });
        }
        fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, e: u8) {
            h(Tracked(i), e);
        }
    } => Ok(())
}

test_verify_one_file! {
    // an atomic callee is trusted, as an atomic function is, with the drops of the values that its
    // own code makes (a `Vec<u8>`), if it is given nothing that has a `Drop` impl
    #[test] check_drops_atomic_callee_own_values DROP_TYPES.to_string() + verus_code_str! {
        #[verifier::atomic] #[verifier::external_body]
        fn at(n: u32) opens_invariants none no_unwind { let _x = vec![1u8]; let _y = n; }
        fn f(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) {
            open_atomic_invariant!(i => inner => {
                at(5u32);
            });
        }
    } => Ok(())
}

/// A user type that a std type calls through its `Drop` impl
const WRITE_TYPES: &str = code_str! {
    // writing to it panics, and `BufWriter`'s `Drop` impl writes what is buffered
    struct PW;
    impl std::io::Write for PW {
        fn write(&mut self, _b: &[u8]) -> std::io::Result<usize> { panic!("user write panicked") }
        fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
    }
    struct Wrap(std::io::BufWriter<PW>);
    struct WrapVec(std::io::BufWriter<Vec<u8>>);
    struct Plain(u8);
};

test_verify_one_file! {
    // the `Drop` impl of a std type runs the user's method (`BufWriter<PW>` calls `PW::write`), where Verus
    // relies on no unwinding
    #[test] check_drops_std_drop_calls_user_method DROP_TYPES.to_string() + WRITE_TYPES + verus_code_str! {
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExWrap(Wrap);
        #[verifier::external_body]
        fn mkw() -> (w: Wrap) opens_invariants none no_unwind {
            use std::io::Write;
            let mut b = std::io::BufWriter::new(PW);
            b.write_all(b"x").unwrap();
            Wrap(b)
        }
        fn eat_g<T>(w: T) opens_invariants none no_unwind { }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>) {
            open_local_invariant!(i => inner => {
                eat_g(mkw());
            });
        }
    } => Err(err) => assert_any_vir_error_msg(err, "whose `Drop` impl runs code of the user's types")
}

test_verify_one_file! {
    // the same for a value that is dropped where it goes out of scope, in the function that relies on no unwinding
    #[test] check_drops_std_drop_calls_user_method_scope_end DROP_TYPES.to_string() + WRITE_TYPES + verus_code_str! {
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExWrap(Wrap);
        fn f(w: Wrap) opens_invariants none no_unwind {
            let x = w;
        }
    } => Err(err) => assert_vir_error_msg(err, "whose `Drop` impl runs code of the user's types")
}

test_verify_one_file! {
    // controls: std types whose `Drop` impls run no user method (their type arguments are std's, or a
    // user type that has no method to run)
    #[test] check_drops_std_drop_controls DROP_TYPES.to_string() + WRITE_TYPES + verus_code_str! {
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExWrapVec(WrapVec);
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExPlain(Plain);
        fn f(w: WrapVec, v: Vec<Plain>, b: Box<Plain>) opens_invariants none no_unwind {
            let x = w;
            let y = v;
            let z = b;
        }
        fn eat_g<T>(w: T) opens_invariants none no_unwind { }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, w: WrapVec, v: Vec<Plain>) {
            open_local_invariant!(i => inner => {
                eat_g(w);
                eat_g(v);
            });
        }
    } => Ok(())
}

const STD_GENERIC_TYPES: &str = code_str! {
    // std's `Drop` code reaches the user's methods through std generic functions: `PeekMut::drop`
    // calls `PartialOrd::le::<X>`, which calls `X::partial_cmp`; `Splice::drop` calls `It::next`
    // through std's adapters. `X` and `It` have no `Drop` impl.
    struct X(u8);
    impl PartialEq for X { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }
    impl Eq for X {}
    impl PartialOrd for X {
        fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) }
    }
    impl Ord for X {
        fn cmp(&self, o: &Self) -> std::cmp::Ordering {
            if self.0 == 0 || o.0 == 0 { panic!("user cmp panicked") }
            self.0.cmp(&o.0)
        }
    }
    struct WrapPeek(std::collections::binary_heap::PeekMut<'static, X>);
    struct WrapPeekStd(std::collections::binary_heap::PeekMut<'static, u32>);
    struct It;
    impl Iterator for It {
        type Item = u8;
        fn next(&mut self) -> Option<u8> { panic!("user next panicked") }
    }
    struct WrapSplice(std::vec::Splice<'static, It>);
    struct WrapSpliceStd(std::vec::Splice<'static, std::vec::IntoIter<u8>>);
};

test_verify_one_file! {
    // the code of a std `Drop` impl reaches a user's method through a std generic function that
    // is given a user's type without a `Drop` impl
    #[test] check_drops_std_drop_generic_calls_user_method DROP_TYPES.to_string() + STD_GENERIC_TYPES + verus_code_str! {
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExWrapPeek(WrapPeek);
        fn f(w: WrapPeek) opens_invariants none no_unwind {
            let x = w;
        }
    } => Err(err) => assert_vir_error_msg(err, "whose `Drop` impl runs code of the user's types")
}

test_verify_one_file! {
    #[test] check_drops_std_drop_generic_calls_user_iterator DROP_TYPES.to_string() + STD_GENERIC_TYPES + verus_code_str! {
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExWrapSplice(WrapSplice);
        fn eat_g<T>(w: T) opens_invariants none no_unwind { }
        fn go(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, w: WrapSplice) {
            open_local_invariant!(i => inner => {
                eat_g(w);
            });
        }
    } => Err(err) => assert_any_vir_error_msg(err, "whose `Drop` impl runs code of the user's types")
}

test_verify_one_file! {
    // controls: the same std types with std's type arguments run no method of the user
    #[test] check_drops_std_drop_generic_controls DROP_TYPES.to_string() + STD_GENERIC_TYPES + verus_code_str! {
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExWrapPeekStd(WrapPeekStd);
        #[verifier::external_type_specification] #[verifier::external_body]
        struct ExWrapSpliceStd(WrapSpliceStd);
        fn f(w: WrapPeekStd, v: WrapSpliceStd) opens_invariants none no_unwind {
            let x = w;
            let y = v;
        }
    } => Ok(())
}

test_verify_one_file! {
    // a value coerced to `dyn Tr` is dropped through the impl for its type, which may drop a
    // value of its type parameter in a method that Verus relies on not unwinding
    // (checked on the monomorphized instances: a coercion to `dyn` is not a reliance point: the instance of the method is checked where a call through the `dyn` value relies on it, and there is none here)
    #[test] check_drops_dyn_coercion DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { fn clear(&mut self) ensures no_unwind; }
        struct W<T> { v: Option<T> }
        impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
        fn f(w: &mut W<PanickingDrop>) {
            let d: &mut dyn Tr = w;
        }
    } => Ok(())
}

test_verify_one_file! {
    // the coercion in a generic function: checked where the type parameter is instantiated
    // (checked on the monomorphized instances: a coercion to `dyn` is not a reliance point: the instance of the method is checked where a call through the `dyn` value relies on it, and there is none here)
    #[test] check_drops_dyn_coercion_generic DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { fn clear(&mut self) ensures no_unwind; }
        struct W<T> { v: Option<T> }
        impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
        fn mk<T>(w: &mut W<T>) {
            let d: &mut dyn Tr = w;
        }
        fn go(w: &mut W<PanickingDrop>) {
            mk(w);
        }
    } => Ok(())
}

test_verify_one_file! {
    // a method of a supertrait that has generic arguments (`Sup<u8>`)
    // (checked on the monomorphized instances: a coercion to `dyn` is not a reliance point: the instance of the method is checked where a call through the `dyn` value relies on it, and there is none here)
    #[test] check_drops_dyn_coercion_supertrait_args DROP_TYPES.to_string() + verus_code_str! {
        trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
        trait Tr: Sup<u8> { }
        struct W<T> { v: Option<T> }
        impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
        impl<T> Tr for W<T> { }
        fn f(w: &mut W<PanickingDrop>) {
            let d: &mut dyn Tr = w;
        }
    } => Ok(())
}

test_verify_one_file! {
    // a supertrait with arguments, reached through another supertrait
    // (checked on the monomorphized instances: a coercion to `dyn` is not a reliance point: the instance of the method is checked where a call through the `dyn` value relies on it, and there is none here)
    #[test] check_drops_dyn_coercion_supertrait_chain DROP_TYPES.to_string() + verus_code_str! {
        trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
        trait Mid: Sup<u8> { }
        trait Tr: Mid { }
        struct W<T> { v: Option<T> }
        impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
        impl<T> Mid for W<T> { }
        impl<T> Tr for W<T> { }
        fn f(w: &mut W<PanickingDrop>) {
            let d: &mut dyn Tr = w;
        }
    } => Ok(())
}

test_verify_one_file! {
    // controls: a supertrait with arguments, for a type with a verified `Drop` impl, and for an
    // impl that drops nothing
    #[test] check_drops_dyn_coercion_supertrait_args_controls DROP_TYPES.to_string() + verus_code_str! {
        trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
        trait Tr: Sup<u8> { }
        struct W<T> { v: Option<T> }
        impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
        impl<T> Tr for W<T> { }
        struct N<T> { v: u8, t: core::marker::PhantomData<T> }
        impl<T> Sup<u8> for N<T> { fn clear(&mut self) { self.v = 0; } }
        impl<T> Tr for N<T> { }
        fn f(a: &mut W<VerifiedDrop>, b: &mut N<PanickingDrop>) {
            let d1: &mut dyn Tr = a;
            let d2: &mut dyn Tr = b;
        }
    } => Ok(())
}

test_verify_one_file! {
    // controls: a type whose `Drop` impl is verified, a type without one, a method that is not
    // `no_unwind`, and an impl that drops nothing
    #[test] check_drops_dyn_coercion_controls DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { fn clear(&mut self) ensures no_unwind; }
        trait Tr2 { fn clear2(&mut self); }
        struct W<T> { v: Option<T> }
        impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
        impl<T> Tr2 for W<T> { fn clear2(&mut self) { self.v = None; } }
        struct N<T> { v: u8, t: core::marker::PhantomData<T> }
        impl<T> Tr for N<T> { fn clear(&mut self) { self.v = 0; } }
        fn mk<T>(w: &mut W<T>) {
            let d: &mut dyn Tr2 = w;
        }
        fn f(a: &mut W<VerifiedDrop>, b: &mut W<u8>, c: &mut W<PanickingDrop>, e: &mut N<PanickingDrop>) {
            let d1: &mut dyn Tr = a;
            let d2: &mut dyn Tr = b;
            let d3: &mut dyn Tr2 = c;
            let d4: &mut dyn Tr = e;
        }
    } => Ok(())
}

test_verify_one_file! {
    // the coercion of a value whose type is a type parameter: the impl is checked where the
    // type parameter is instantiated
    // (checked on the monomorphized instances: a coercion to `dyn` is not a reliance point: the instance of the method is checked where a call through the `dyn` value relies on it, and there is none here)
    #[test] check_drops_dyn_coercion_param_source DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { fn clear(&mut self) ensures no_unwind; }
        struct W<T> { v: Option<T> }
        impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
        fn conv<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
        fn conv2<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { conv(w) }
        fn go(w: &mut W<PanickingDrop>) {
            let d = conv2(w);
        }
    } => Ok(())
}

test_verify_one_file! {
    // the same through a supertrait with generic arguments
    // (checked on the monomorphized instances: a coercion to `dyn` is not a reliance point: the instance of the method is checked where a call through the `dyn` value relies on it, and there is none here)
    #[test] check_drops_dyn_coercion_param_source_supertrait DROP_TYPES.to_string() + verus_code_str! {
        trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
        trait Tr: Sup<u8> { }
        struct W<T> { v: Option<T> }
        impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
        impl<T> Tr for W<T> { }
        fn conv<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
        fn go(w: &mut W<PanickingDrop>) {
            let d = conv(w);
        }
    } => Ok(())
}

test_verify_one_file! {
    // controls: a type whose `Drop` impl is verified, a type without one, a method that is not
    // `no_unwind`, an impl that drops nothing
    #[test] check_drops_dyn_coercion_param_source_controls DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { fn clear(&mut self) ensures no_unwind; }
        trait Tr2 { fn clear2(&mut self); }
        struct W<T> { v: Option<T> }
        impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
        impl<T> Tr2 for W<T> { fn clear2(&mut self) { self.v = None; } }
        struct N<T> { v: u8, t: core::marker::PhantomData<T> }
        impl<T> Tr for N<T> { fn clear(&mut self) { self.v = 0; } }
        fn conv<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
        fn conv2<S: Tr2 + 'static>(w: &mut S) -> &mut dyn Tr2 { w }
        fn go(a: &mut W<VerifiedDrop>, b: &mut W<u8>, c: &mut W<PanickingDrop>, e: &mut N<PanickingDrop>) {
            let d1 = conv(a);
            let d2 = conv(b);
            let d3 = conv2(c);
            let d4 = conv(e);
        }
    } => Ok(())
}

test_verify_one_file! {
    // a drop through a shared reference: `Cell::set` drops the old `Box<T>`
    #[test] check_drops_callee_shared_cell_unsized DROP_TYPES.to_string() + verus_code_str! {
        use std::cell::Cell;
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExCell<T: ?Sized>(Cell<T>);
        pub assume_specification<T>[ Cell::<T>::set ](c: &Cell<T>, v: T) ensures no_unwind;
        fn clear<T: ?Sized>(c: &Cell<Option<Box<T>>>) ensures no_unwind { c.set(None); }
        fn f(c: &Cell<Option<Box<[PanickingDrop]>>>) ensures no_unwind { clear::<[PanickingDrop]>(c); }
    } => Err(err) => assert_vir_error_msg(err, "this calls `std::cell::Cell::<T>::set`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}

test_verify_one_file! {
    // a drop through a raw pointer
    #[test] check_drops_callee_raw_pointer_unsized DROP_TYPES.to_string() + verus_code_str! {
        #[verifier::external_body]
        fn clear<T: ?Sized>(p: *mut Box<T>) ensures no_unwind { unsafe { core::ptr::drop_in_place(p); } }
        fn f(p: *mut Box<[PanickingDrop]>) ensures no_unwind { clear::<[PanickingDrop]>(p); }
    } => Err(err) => assert_vir_error_msg(err, "this calls `clear`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}

test_verify_one_file! {
    // a generic impl of a `no_unwind` trait method drops a value of its type parameter; the
    // impl does not repeat `no_unwind`, the trait's specification does
    #[test] check_drops_callee_generic_trait_impl DROP_TYPES.to_string() + verus_code_str! {
        trait Tr { fn clear(&mut self) ensures no_unwind; }
        struct W<T> { v: Option<T> }
        impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
        fn f(d: &mut W<PanickingDrop>) no_unwind { d.clear(); }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // controls: generic `no_unwind` callees of this crate that drop nothing
    #[test] check_drops_callee_generic_borrow_only DROP_TYPES.to_string() + verus_code_str! {
        fn count<T>(v: &Vec<T>) -> (n: usize) ensures no_unwind { v.len() }
        fn keep<T>(d: T) -> (r: T) ensures no_unwind { d }
        struct W<T>(T);
        impl<T> W<T> { fn n(&self) -> u8 ensures no_unwind { 1 } }
        fn f(v: &Vec<PanickingDrop>, w: &W<PanickingDrop>) no_unwind { count(v); w.n(); }
        fn g(d: PanickingDrop) -> PanickingDrop no_unwind { keep(d) }
    } => Ok(())
}

test_verify_one_file! {
    // controls: the callee's type has a verified `Drop` impl, no drop glue, or the caller may unwind
    #[test] check_drops_callee_controls DROP_TYPES.to_string() + verus_code_str! {
        fn a(o: Option<VerifiedDrop>, d: VerifiedDrop) -> VerifiedDrop no_unwind { o.unwrap_or(d) }
        fn b(o: Option<u8>) -> u8 no_unwind { o.unwrap_or(3) }
        fn c(o: Option<PanickingDrop>, d: PanickingDrop) -> PanickingDrop { o.unwrap_or(d) }
        fn d(o: Option<&PanickingDrop>, e: &PanickingDrop) -> bool no_unwind { o.is_some() }
        fn e(r: Result<u8, VerifiedDrop>) -> Option<u8> no_unwind { r.ok() }
        // a call outside the invariant block
        fn f(Tracked(i): Tracked<&LocalInvariant<int, u8, P>>, o: Option<PanickingDrop>, d: PanickingDrop) {
            let x = o.unwrap_or(d);
            open_local_invariant!(i => inner => {
                let y: u8 = 1;
            });
        }
        // a verified callee: its own drops are checked in its body
        fn callee(x: &mut u8) no_unwind { *x = 1; }
        fn g(x: &mut u8, p: &PanickingDrop) no_unwind { callee(x); }
    } => Ok(())
}

test_verify_one_file! {
    // the drop glue of a `dyn` type is not known: it may run any `Drop` impl
    #[test] check_drops_dyn verus_code! {
        use vstd::prelude::*;
        trait T { }
        fn f(x: Box<dyn T>) no_unwind { }
    } => Err(err) => assert_vir_error_msg(err, "this may drop a `dyn T` in a `no_unwind` function, whose drop glue is not known here")
}

test_verify_one_file! {
    // tracked values do not exist in the compiled program, so they are not dropped there
    #[test] check_drops_tracked_values_not_dropped verus_code! {
        use vstd::prelude::*;
        use vstd::invariant::*;
        struct P;
        impl<G> InvariantPredicate<int, G> for P { open spec fn inv(k: int, g: G) -> bool { true } }
        fn f<G>(Tracked(inv): Tracked<&AtomicInvariant<int, G, P>>, Tracked(g): Tracked<G>) no_unwind {
            open_atomic_invariant!(inv => x => {
                proof {
                    let tracked y = x;
                    x = y;
                }
            });
            proof {
                let tracked h = g;
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] slice_sorts verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::OrdSpec;
        use std::cmp::Ordering;
        fn sorted(v: &mut Vec<u8>)
            requires old(v)@.len() == 2,
            ensures final(v)@[0] <= final(v)@[1], final(v)@.to_multiset() == old(v)@.to_multiset(),
        {
            v.sort();
        }
        fn sorted_unstable(v: &mut [u8])
            requires old(v)@.len() == 2,
            ensures final(v)@[0] <= final(v)@[1],
        {
            v.sort_unstable();
        }
        fn by(v: &mut Vec<u8>) ensures final(v)@.len() == old(v)@.len() {
            v.sort_by(|a: &u8, b: &u8| -> (o: Ordering) ensures o == (*a).cmp_spec(b) { a.cmp(b) });
        }
        fn by_key(v: &mut Vec<(u8, u8)>) ensures final(v)@.len() == old(v)@.len() {
            v.sort_by_key(|p: &(u8, u8)| -> (k: u8) ensures k == p.0 { p.0 });
        }
        fn by_sorted_by_compare(v: &mut Vec<u8>)
            requires old(v)@.len() == 2,
            ensures final(v)@[0] >= final(v)@[1],
        {
            // sorted by the comparator's order (here: descending); calling the comparator on
            // two elements shows what it says about them
            let c = |a: &u8, b: &u8| -> (o: Ordering) ensures o == (*b).cmp_spec(a) { b.cmp(a) };
            v.sort_by(c);
            let o = c(&v[0], &v[1]);
            assert(o != Ordering::Greater);
        }
        fn by_key_sorted(v: &mut Vec<(u8, u8)>)
            requires old(v)@.len() == 2,
            ensures final(v)@[0].0 <= final(v)@[1].0,
        {
            let f = |p: &(u8, u8)| -> (k: u8) ensures k == p.0 { p.0 };
            v.sort_by_key(f);
            let k0 = f(&v[0]);
            let k1 = f(&v[1]);
            assert(k0 <= k1);
        }
        fn by_not_sorted(v: &mut Vec<u8>) requires old(v)@.len() == 2 {
            // only the comparator's order is known, not `<=`
            v.sort_by(|a: &u8, b: &u8| -> (o: Ordering) ensures o == (*b).cmp_spec(a) { b.cmp(a) });
            assert(v@[0] <= v@[1]); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // std's sorts may panic if the order is not total (Rust >= 1.81): the comparator must be
    // a total order on the elements, so an unannotated comparator is rejected
    #[test] sort_by_requires_total_order verus_code! {
        use vstd::prelude::*;
        fn unannotated(v: &mut Vec<u8>) {
            v.sort_by(|a: &u8, b: &u8| a.cmp(b)); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // the key function must be deterministic (std calls it more than once per element)
    #[test] sort_by_key_requires_deterministic_key verus_code! {
        use vstd::prelude::*;
        fn unannotated(v: &mut Vec<(u8, u8)>) {
            v.sort_by_key(|p: &(u8, u8)| p.0); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // a type whose `Ord` is not known to be lawful cannot be sorted with `sort`
    #[test] sort_requires_lawful_ord verus_code! {
        use vstd::prelude::*;
        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        struct K(u8);
        fn f(v: &mut Vec<K>) {
            v.sort(); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] derive_debug_all_formatter_fns verus_code! {
        use vstd::prelude::*;

        // write_str: unit struct, empty tuple struct, empty braced struct
        #[derive(Debug)] struct Unit;
        #[derive(Debug)] struct EmptyTuple();
        #[derive(Debug)] struct EmptyStruct {}

        // write_str with a match: all-fieldless enum
        #[derive(Debug)] enum Fieldless { A, B(), C {} }

        // debug_tuple_field{1..5}_finish
        #[derive(Debug)] struct T1(u8);
        #[derive(Debug)] struct T2(u8, u16);
        #[derive(Debug)] struct T3(u8, u16, u32);
        #[derive(Debug)] struct T4(u8, u16, u32, u64);
        #[derive(Debug)] struct T5(u8, u16, u32, u64, bool);
        // debug_tuple_fields_finish
        #[derive(Debug)] struct T6(u8, u16, u32, u64, bool, char);

        // debug_struct_field{1..5}_finish
        #[derive(Debug)] struct S1 { a: u8 }
        #[derive(Debug)] struct S2 { a: u8, b: u16 }
        #[derive(Debug)] struct S3 { a: u8, b: u16, c: u32 }
        #[derive(Debug)] struct S4 { a: u8, b: u16, c: u32, d: u64 }
        #[derive(Debug)] struct S5 { a: u8, b: u16, c: u32, d: u64, e: bool }
        // debug_struct_fields_finish
        #[derive(Debug)] struct S6 { a: u8, b: u16, c: u32, d: u64, e: bool, f: char }

        // enum mixing all of the above
        #[derive(Debug)]
        enum Mixed {
            U,
            T0(),
            S0 {},
            T1(u8),
            T2(u8, i8),
            T3(u8, i8, u16),
            T4(u8, i8, u16, i16),
            T5(u8, i8, u16, i16, u32),
            T6(u8, i8, u16, i16, u32, i32),
            S1 { a: u8 },
            S2 { a: u8, b: i8 },
            S3 { a: u8, b: i8, c: u16 },
            S4 { a: u8, b: i8, c: u16, d: i16 },
            S5 { a: u8, b: i8, c: u16, d: i16, e: u32 },
            S6 { a: u8, b: i8, c: u16, d: i16, e: u32, f: i32 },
        }

        // references to Debug types
        #[derive(Debug)] struct Refs<'a> { a: &'a u8, b: &'a str }
        #[derive(Debug)] struct Refs6<'a>(&'a u8, &'a u8, &'a u8, &'a u8, &'a u8, &'a &'a str);
    } => Ok(())
}

test_verify_one_file! {
    #[test] derive_debug_generic verus_code! {
        use vstd::prelude::*;
        use core::fmt::{Debug, Formatter};
        use vstd::std_specs::fmt::{DebugSpec, DebugSpecImpl};

        #[derive(Debug)]
        pub struct G<A> { pub a: A, pub b: u8 }

        #[derive(Debug)]
        pub struct G6<A>(pub A, pub A, pub A, pub A, pub A, pub A);


        #[derive(Debug)]
        pub enum E<A> { None, Some(A) }

        // nested derived types
        #[derive(Debug)]
        struct Outer { g: G<u32>, e: E<G<u8>>, g6: G6<u8> }

        fn test(o: &Outer) {
            let _ = vstd::pervasive::__new_argument(o);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] derive_debug_format verus_code! {
        use vstd::prelude::*;
        use core::fmt::Formatter;
        use vstd::std_specs::fmt::DebugSpecImpl;

        #[derive(Debug)]
        struct P { x: u8, y: u8 }

        fn test() {
            let p = P { x: 1, y: 2 };
            let s = format!("{:?}", p);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] derive_debug_generic_without_spec_ok verus_code! {
        use vstd::prelude::*;

        #[derive(Debug)] // FAILS
        struct G<A> { a: A }
    } => Ok(())
}

test_verify_one_file! {
    #[test] autoderive_partialeq_issue3178 verus_code! {
        use vstd::prelude::*;

        #[derive(PartialEq)]
        pub struct W { x: u8 }

        impl vstd::std_specs::cmp::PartialEqSpecImpl for W {
            open spec fn obeys_eq_spec() -> bool { true }
            open spec fn eq_spec(&self, other: &Self) -> bool { false }
        }
    } => Err(err) => assert_vir_error_msg(err, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] autoderive_partialeq_with_user_provided_spec verus_code! {
        use vstd::prelude::*;

        #[derive(PartialEq)]
        pub struct W { pub x: u8 }

        impl vstd::std_specs::cmp::PartialEqSpecImpl for W {
            open spec fn obeys_eq_spec() -> bool { true }
            open spec fn eq_spec(&self, other: &Self) -> bool { self.x == other.x }
        }

        fn test() {
            let w1 = W { x: 0 };
            let w2 = W { x: 0 };
            let w3 = W { x: 4 };

            let x = w1 == w2;
            assert(x);

            let x = w1 == w3;
            assert(!x);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] autoderive_partialeq_with_no_user_provided_spec verus_code! {
        use vstd::prelude::*;

        #[derive(PartialEq)]
        pub struct W { pub x: u8 }

        fn test() {
            let w1 = W { x: 0 };
            let w2 = W { x: 0 };
            let w3 = W { x: 4 };

            let x = w1 == w2;
            assert(x); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] autoderive_partialeq_obeys_eq_spec_default_false verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialEqSpec;

        #[derive(PartialEq)]
        pub struct W { pub x: u8 }

        #[derive(PartialEq)]
        pub struct G<A> { pub a: A }

        proof fn test() {
            assert(!<W as PartialEqSpec>::obeys_eq_spec());
            assert(!<G<u8> as PartialEqSpec>::obeys_eq_spec());
        }

        proof fn test_fail() {
            assert(<W as PartialEqSpec>::obeys_eq_spec()); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] autoderive_partialeq_obeys_eq_spec_user_override verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialEqSpec;

        #[derive(PartialEq)]
        pub struct W { pub x: u8 }

        impl vstd::std_specs::cmp::PartialEqSpecImpl for W {
            open spec fn obeys_eq_spec() -> bool { true }
            open spec fn eq_spec(&self, other: &Self) -> bool { self.x == other.x }
        }

        proof fn test() {
            assert(<W as PartialEqSpec>::obeys_eq_spec());
        }

        proof fn test_fails() {
            assert(!<W as PartialEqSpec>::obeys_eq_spec()); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] manual_partialeq_obeys_eq_spec_no_default verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialEqSpec;

        pub struct W { pub x: u8 }

        impl PartialEq for W {
            #[verifier::external_body]
            fn eq(&self, other: &Self) -> bool {
                self.x == other.x
            }
        }

        // Not automatically derived, so obeys_eq_spec is uninterpreted
        proof fn test_false() {
            assert(!<W as PartialEqSpec>::obeys_eq_spec()); // FAILS
        }

        proof fn test_true() {
            assert(<W as PartialEqSpec>::obeys_eq_spec()); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] autoderive_partialord_obeys_spec_default_false verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::{PartialOrdSpec, OrdSpec};

        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        pub struct W { pub x: u8 }

        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        pub struct G<A> { pub a: A }

        proof fn test() {
            assert(!<W as PartialOrdSpec>::obeys_partial_cmp_spec());
            assert(!<G<u8> as PartialOrdSpec>::obeys_partial_cmp_spec());
            assert(!<W as OrdSpec>::obeys_cmp_spec());
            assert(!<G<u8> as OrdSpec>::obeys_cmp_spec());
        }

        proof fn test_fail1() {
            assert(<W as PartialOrdSpec>::obeys_partial_cmp_spec()); // FAILS
        }

        proof fn test_fail2() {
            assert(<W as OrdSpec>::obeys_cmp_spec()); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] autoderive_partialord_obeys_spec_user_override verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialOrdSpec;

        #[derive(PartialEq, PartialOrd)]
        pub struct W { pub x: u8 }

        impl vstd::std_specs::cmp::PartialOrdSpecImpl for W {
            open spec fn obeys_partial_cmp_spec() -> bool { true }
            open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
                vstd::std_specs::cmp::PartialOrdSpec::partial_cmp_spec(&self.x, &other.x)
            }
        }

        proof fn test() {
            assert(<W as PartialOrdSpec>::obeys_partial_cmp_spec());
        }

        proof fn test_fails() {
            assert(!<W as PartialOrdSpec>::obeys_partial_cmp_spec()); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] manual_partialord_obeys_spec_no_default verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialOrdSpec;

        #[derive(PartialEq)]
        pub struct W { pub x: u8 }

        impl PartialOrd for W {
            #[verifier::external_body]
            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
                self.x.partial_cmp(&other.x)
            }
        }

        // Not automatically derived, so obeys_partial_cmp_spec is uninterpreted
        proof fn test_false() {
            assert(!<W as PartialOrdSpec>::obeys_partial_cmp_spec()); // FAILS
        }

        proof fn test_true() {
            assert(<W as PartialOrdSpec>::obeys_partial_cmp_spec()); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] autoderive_ord_with_wrong_user_provided_spec verus_code! {
        use vstd::prelude::*;

        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        pub struct W { pub x: u8 }

        impl vstd::std_specs::cmp::OrdSpecImpl for W {
            open spec fn obeys_cmp_spec() -> bool { true }
            open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
                core::cmp::Ordering::Equal
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "postcondition not satisfied")
}

test_verify_one_file! {
    // `unchecked_add`, `unchecked_sub`, `unchecked_mul`: undefined behaviour when the exact result
    // is outside the type's range, so that is their precondition; they ensure the exact result
    #[test] unchecked_integer_arithmetic verus_code! {
        use vstd::prelude::*;
        fn add(x: u8, y: u8) -> (r: u8)
            requires x + y <= 255,
            ensures r == x + y,
        {
            unsafe { x.unchecked_add(y) }
        }
        fn add_i(x: i8, y: i8) -> (r: i8)
            requires i8::MIN <= x + y <= i8::MAX,
            ensures r == x + y,
        {
            unsafe { x.unchecked_add(y) }
        }
        fn sub(x: i16, y: i16) -> (r: i16)
            requires i16::MIN <= x - y <= i16::MAX,
            ensures r == x - y,
        {
            unsafe { x.unchecked_sub(y) }
        }
        fn sub_u(x: usize, y: usize) -> (r: usize)
            requires y <= x,
            ensures r == x - y,
        {
            unsafe { x.unchecked_sub(y) }
        }
        fn mul(x: u64, y: u64) -> (r: u64)
            requires x * y <= u64::MAX,
            ensures r == x * y,
        {
            unsafe { x.unchecked_mul(y) }
        }
        fn mul_i(x: i32, y: i32) -> (r: i32)
            requires i32::MIN <= x * y <= i32::MAX,
            ensures r == x * y,
        {
            unsafe { x.unchecked_mul(y) }
        }
    } => Ok(())
}

test_verify_one_file! {
    // each precondition, for both bounds of the signed types
    #[test] unchecked_integer_arithmetic_requires verus_code! {
        use vstd::prelude::*;
        fn ua(x: u8, y: u8) -> u8 {
            unsafe { x.unchecked_add(y) } // FAILS
        }
        fn us(x: u16, y: u16) -> u16 {
            unsafe { x.unchecked_sub(y) } // FAILS
        }
        fn um(x: u32, y: u32) -> u32 {
            unsafe { x.unchecked_mul(y) } // FAILS
        }
        fn sa_hi(x: i8, y: i8) -> i8
            requires x >= 0, y >= 0,
        {
            unsafe { x.unchecked_add(y) } // FAILS
        }
        fn sa_lo(x: i8, y: i8) -> i8
            requires x < 0, y < 0,
        {
            unsafe { x.unchecked_add(y) } // FAILS
        }
        fn ss_hi(x: i32, y: i32) -> i32
            requires x >= 0, y < 0,
        {
            unsafe { x.unchecked_sub(y) } // FAILS
        }
        fn ss_lo(x: i32, y: i32) -> i32
            requires x < 0, y >= 0,
        {
            unsafe { x.unchecked_sub(y) } // FAILS
        }
        fn sm_hi(x: i64, y: i64) -> i64
            requires x >= 0, y >= 0,
        {
            unsafe { x.unchecked_mul(y) } // FAILS
        }
        fn sm_lo(x: isize, y: isize) -> isize
            requires x >= 0, y < 0,
        {
            unsafe { x.unchecked_mul(y) } // FAILS
        }
    } => Err(err) => assert_fails(err, 9)
}

test_verify_one_file! {
    // `assert_unchecked(cond)` is undefined behaviour when `cond` is false
    #[test] hint_assert_unchecked verus_code! {
        use vstd::prelude::*;
        fn get(x: u8) -> u8
            requires x <= 100,
        {
            unsafe { core::hint::assert_unchecked(x <= 100) };
            x
        }
        fn unproved(x: u8) {
            unsafe { core::hint::assert_unchecked(x <= 100) }; // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // `checked_neg`, `checked_pow`, `checked_shl`, `checked_shr` and `abs_diff` of the primitive
    // integer types: edge cases (MIN, MAX, BITS - 1, BITS, the overflow exponent) at several widths
    #[test] checked_neg_pow_shl_shr_abs_diff verus_code! {
        use vstd::prelude::*;
        proof fn neg() {
            assert(0u8.checked_neg() == Some(0u8)) by (compute);
            assert(1u8.checked_neg() == None::<u8>) by (compute);
            assert(u8::MAX.checked_neg() == None::<u8>) by (compute);
            assert(0u64.checked_neg() == Some(0u64)) by (compute);
            assert(u64::MAX.checked_neg() == None::<u64>) by (compute);
            assert(u128::MAX.checked_neg() == None::<u128>) by (compute);
            assert(i8::MIN.checked_neg() == None::<i8>) by (compute);
            assert(i8::MAX.checked_neg() == Some(-127i8)) by (compute);
            assert(0i8.checked_neg() == Some(0i8)) by (compute);
            assert((-1i16).checked_neg() == Some(1i16)) by (compute);
            assert(i16::MIN.checked_neg() == None::<i16>) by (compute);
            assert(i32::MIN.checked_neg() == None::<i32>) by (compute);
            assert(i64::MIN.checked_neg() == None::<i64>) by (compute);
            assert(i64::MAX.checked_neg() == Some(-9223372036854775807i64)) by (compute);
            assert(i128::MIN.checked_neg() == None::<i128>) by (compute);
            assert(isize::MIN.checked_neg() == None::<isize>) by (compute);
        }
        proof fn shifts() {
            assert(0x80u8.checked_shl(1) == Some(0u8)) by (compute);
            assert(1u8.checked_shl(7) == Some(0x80u8)) by (compute);
            assert(1u8.checked_shl(8) == None::<u8>) by (compute);
            assert(1u16.checked_shl(15) == Some(0x8000u16)) by (compute);
            assert(1u16.checked_shl(16) == None::<u16>) by (compute);
            assert(1u32.checked_shl(31) == Some(0x8000_0000u32)) by (compute);
            assert(1u32.checked_shl(32) == None::<u32>) by (compute);
            assert(1u64.checked_shl(63) == Some(0x8000_0000_0000_0000u64)) by (compute);
            assert(1u64.checked_shl(64) == None::<u64>) by (compute);
            assert(1u128.checked_shl(127) == Some(0x8000_0000_0000_0000_0000_0000_0000_0000u128)) by (compute);
            assert(1u128.checked_shl(128) == None::<u128>) by (compute);
            assert(1usize.checked_shl(usize::BITS) == None::<usize>) by (compute);
            assert(64i8.checked_shl(1) == Some(-128i8)) by (compute);
            assert(1i8.checked_shl(7) == Some(-128i8)) by (compute);
            assert(1i8.checked_shl(8) == None::<i8>) by (compute);
            assert(1i32.checked_shl(31) == Some(i32::MIN)) by (compute);
            assert(1i32.checked_shl(32) == None::<i32>) by (compute);
            assert(1i64.checked_shl(64) == None::<i64>) by (compute);
            assert(0x80u8.checked_shr(7) == Some(1u8)) by (compute);
            assert(0x80u8.checked_shr(8) == None::<u8>) by (compute);
            assert(0u8.checked_shr(8) == None::<u8>) by (compute);
            assert(u16::MAX.checked_shr(15) == Some(1u16)) by (compute);
            assert(u16::MAX.checked_shr(16) == None::<u16>) by (compute);
            assert(u32::MAX.checked_shr(31) == Some(1u32)) by (compute);
            assert(u32::MAX.checked_shr(32) == None::<u32>) by (compute);
            assert(u64::MAX.checked_shr(64) == None::<u64>) by (compute);
            assert(u128::MAX.checked_shr(127) == Some(1u128)) by (compute);
            assert(u128::MAX.checked_shr(128) == None::<u128>) by (compute);
            assert((-8i8).checked_shr(1) == Some(-4i8)) by (compute);
            assert(i8::MIN.checked_shr(7) == Some(-1i8)) by (compute);
            assert(i8::MIN.checked_shr(8) == None::<i8>) by (compute);
            assert(i16::MIN.checked_shr(15) == Some(-1i16)) by (compute);
            assert(i32::MIN.checked_shr(32) == None::<i32>) by (compute);
            assert(i64::MIN.checked_shr(63) == Some(-1i64)) by (compute);
            assert(i128::MIN.checked_shr(128) == None::<i128>) by (compute);
        }
        proof fn pows() {
            reveal_with_fuel(vstd::arithmetic::power::pow, 40);
            assert(0u8.checked_pow(0) == Some(1u8));
            assert(0u8.checked_pow(5) == Some(0u8));
            assert(3u8.checked_pow(5) == Some(243u8));
            assert(3u8.checked_pow(6) == None::<u8>);
            assert(2u8.checked_pow(7) == Some(128u8));
            assert(2u8.checked_pow(8) == None::<u8>);
            assert(2u16.checked_pow(15) == Some(0x8000u16));
            assert(2u16.checked_pow(16) == None::<u16>);
            assert(2u32.checked_pow(31) == Some(0x8000_0000u32));
            assert(2u32.checked_pow(32) == None::<u32>);
            assert((-2i8).checked_pow(7) == Some(-128i8));
            assert((-2i8).checked_pow(8) == None::<i8>);
            assert(2i8.checked_pow(7) == None::<i8>);
            assert(2i8.checked_pow(6) == Some(64i8));
            assert((-1i8).checked_pow(3) == Some(-1i8));
            assert((-2i16).checked_pow(15) == Some(i16::MIN));
            assert((-2i16).checked_pow(16) == None::<i16>);
            assert((-2i32).checked_pow(31) == Some(i32::MIN));
            assert((-2i32).checked_pow(32) == None::<i32>);
            assert(2i32.checked_pow(31) == None::<i32>);
        }
        proof fn abs_diffs() {
            assert(0u8.abs_diff(255u8) == 255u8) by (compute);
            assert(255u8.abs_diff(0u8) == 255u8) by (compute);
            assert(200u8.abs_diff(255u8) == 55u8) by (compute);
            assert(7u16.abs_diff(7u16) == 0u16) by (compute);
            assert(u32::MAX.abs_diff(0u32) == u32::MAX) by (compute);
            assert(u64::MAX.abs_diff(1u64) == (u64::MAX - 1) as u64) by (compute);
            assert(0u128.abs_diff(u128::MAX) == u128::MAX) by (compute);
            assert(i8::MIN.abs_diff(i8::MAX) == 255u8) by (compute);
            assert(i8::MAX.abs_diff(i8::MIN) == 255u8) by (compute);
            assert((-1i8).abs_diff(1i8) == 2u8) by (compute);
            assert(i16::MIN.abs_diff(i16::MAX) == 0xFFFFu16) by (compute);
            assert(i32::MIN.abs_diff(i32::MAX) == u32::MAX) by (compute);
            assert(i64::MIN.abs_diff(0i64) == 0x8000_0000_0000_0000u64) by (compute);
            assert(i128::MIN.abs_diff(i128::MAX) == u128::MAX) by (compute);
            assert(isize::MIN.abs_diff(isize::MIN) == 0usize) by (compute);
        }
        fn exec_calls(x: u8, y: i8) {
            let n = x.checked_neg();
            assert(x == 0 ==> n == Some(0u8));
            let a = y.abs_diff(y);
            assert(a == 0);
            let s = 1u32.checked_shl(5);
            assert(s == 1u32.checked_shl(5));
            assert(1u32.checked_shl(5) == Some(32u32)) by (compute);
            let p = 10u8.checked_pow(2);
            assert(p == Some(100u8)) by { reveal_with_fuel(vstd::arithmetic::power::pow, 3); }
        }
    } => Ok(())
}

test_verify_one_file! {
    // a wrong claim about each of `checked_neg`, `checked_pow`, `checked_shl`, `checked_shr` and
    // `abs_diff` is rejected, for the unsigned and the signed type
    #[test] checked_neg_pow_shl_shr_abs_diff_wrong verus_code! {
        use vstd::prelude::*;
        proof fn wrong_neg_u() { assert(1u8.checked_neg() == Some(255u8)); } // FAILS
        proof fn wrong_neg_i() { assert(i8::MIN.checked_neg() == Some(i8::MIN)); } // FAILS
        proof fn wrong_shl_u() { assert(1u8.checked_shl(8) == Some(0u8)); } // FAILS
        proof fn wrong_shl_i() { assert(64i8.checked_shl(1) == Some(64i8)); } // FAILS
        proof fn wrong_shr_u() { assert(1u8.checked_shr(8) == Some(0u8)); } // FAILS
        proof fn wrong_shr_i() { assert((-8i8).checked_shr(1) == Some(124i8)); } // FAILS
        proof fn wrong_pow_u() {
            reveal_with_fuel(vstd::arithmetic::power::pow, 10);
            assert(2u8.checked_pow(8) == Some(0u8)); // FAILS
        }
        proof fn wrong_pow_i() {
            reveal_with_fuel(vstd::arithmetic::power::pow, 10);
            assert(2i8.checked_pow(7) == Some(-128i8)); // FAILS
        }
        proof fn wrong_abs_diff_u() { assert(3u8.abs_diff(5u8) == 254u8); } // FAILS
        proof fn wrong_abs_diff_i() {
            assert(i8::MIN.abs_diff(i8::MAX) == 0u8); // FAILS
        }
    } => Err(err) => assert_fails(err, 10)
}

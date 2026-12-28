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
    #[test] to_bytes verus_code! {
        use vstd::prelude::*;
        use vstd::bytes::*;

        fn test_u8(x: u8)
            no_unwind
        {
            let le = x.to_le_bytes();
            let be = x.to_be_bytes();
            let ne = x.to_ne_bytes();
            assert(le[0] == x);
            assert(be[0] == x);
            assert(ne[0] == x);
        }

        fn test_u16(x: u16)
            no_unwind
        {
            let le = x.to_le_bytes();
            let be = x.to_be_bytes();
            let ne = x.to_ne_bytes();
            assert(le@ == spec_u16_to_le_bytes(x));
            assert(be@ == spec_u16_to_be_bytes(x));
            assert(ne@ == spec_u16_to_ne_bytes(x));
        }

        fn test_u32(x: u32)
            no_unwind
        {
            let le = x.to_le_bytes();
            let be = x.to_be_bytes();
            let ne = x.to_ne_bytes();
            assert(le@ == spec_u32_to_le_bytes(x));
            assert(be@ == spec_u32_to_be_bytes(x));
            assert(ne@ == spec_u32_to_ne_bytes(x));
        }

        fn test_u64(x: u64)
            no_unwind
        {
            let le = x.to_le_bytes();
            let be = x.to_be_bytes();
            let ne = x.to_ne_bytes();
            assert(le@ == spec_u64_to_le_bytes(x));
            assert(be@ == spec_u64_to_be_bytes(x));
            assert(ne@ == spec_u64_to_ne_bytes(x));
            proof {
                lemma_auto_spec_u64_to_from_le_bytes();
                lemma_auto_spec_u64_to_from_be_bytes();
                lemma_auto_spec_u64_to_from_ne_bytes();
            }
            let a = u64::from_le_bytes(le);
            let b = u64::from_be_bytes(be);
            let c = u64::from_ne_bytes(ne);
            assert(a == x && b == x && c == x);
        }

        fn test_u128(x: u128)
            no_unwind
        {
            let le = x.to_le_bytes();
            let be = x.to_be_bytes();
            let ne = x.to_ne_bytes();
            assert(le@ == spec_u128_to_le_bytes(x));
            assert(be@ == spec_u128_to_be_bytes(x));
            assert(ne@ == spec_u128_to_ne_bytes(x));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] be_and_ne_bytes verus_code! {
        use vstd::prelude::*;
        use vstd::bytes::*;

        fn test_u8(bytes: [u8; 1])
            no_unwind
        {
            let be = u8::from_be_bytes(bytes);
            let ne = u8::from_ne_bytes(bytes);
            assert(be == bytes[0]);
            assert(ne == bytes[0]);
        }

        fn test_u16(bytes: [u8; 2])
            no_unwind
        {
            let be = u16::from_be_bytes(bytes);
            let ne = u16::from_ne_bytes(bytes);
            assert(be == spec_u16_from_be_bytes(bytes@));
            assert(ne == spec_u16_from_ne_bytes(bytes@));
        }

        fn test_u32(bytes: [u8; 4])
            no_unwind
        {
            let be = u32::from_be_bytes(bytes);
            let ne = u32::from_ne_bytes(bytes);
            assert(be == spec_u32_from_be_bytes(bytes@));
            assert(ne == spec_u32_from_ne_bytes(bytes@));
        }

        fn test_u64(bytes: [u8; 8])
            no_unwind
        {
            let be = u64::from_be_bytes(bytes);
            let ne = u64::from_ne_bytes(bytes);
            assert(be == spec_u64_from_be_bytes(bytes@));
            assert(ne == spec_u64_from_ne_bytes(bytes@));
        }

        fn test_u128(bytes: [u8; 16])
            no_unwind
        {
            let be = u128::from_be_bytes(bytes);
            let ne = u128::from_ne_bytes(bytes);
            assert(be == spec_u128_from_be_bytes(bytes@));
            assert(ne == spec_u128_from_ne_bytes(bytes@));
        }

        fn test_byte_order(x: u64, bytes: &[u8])
            requires bytes@.len() == 8,
        {
            let be = u64_to_be_bytes(x);
            let ne = u64_to_ne_bytes(x);
            let a = u64_from_be_bytes(bytes);
            let b = u64_from_ne_bytes(bytes);
            proof {
                spec_u64_to_be_bytes_to_open(x);
                assert(be@[0] == ((x >> 56) & 0xff) as u8);
                assert(be@[7] == (x & 0xff) as u8);
                lemma_auto_spec_u64_to_from_be_bytes();
                assert(spec_u64_to_be_bytes(a) == bytes@);
            }
            if cfg!(target_endian = "little") {
                assert(ne@ == spec_u64_to_le_bytes(x));
                assert(b == spec_u64_from_le_bytes(bytes@));
            } else {
                assert(ne@ == be@);
                assert(b == a);
            }
        }

        fn test_round_trip(x: u16, bytes: &[u8])
            requires bytes@.len() == 4,
        {
            proof {
                lemma_auto_spec_u16_to_from_be_bytes();
                lemma_auto_spec_u16_to_from_ne_bytes();
                lemma_auto_spec_u32_to_from_be_bytes();
                lemma_auto_spec_u32_to_from_ne_bytes();
            }
            let a = u16_from_be_bytes(u16_to_be_bytes(x).as_slice());
            let b = u16_from_ne_bytes(u16_to_ne_bytes(x).as_slice());
            assert(a == x && b == x);
            let be = u32_to_be_bytes(u32_from_be_bytes(bytes));
            let ne = u32_to_ne_bytes(u32_from_ne_bytes(bytes));
            assert(be@ == bytes@ && ne@ == bytes@);
        }

        fn test_slice_and_vec(x: u128) {
            proof {
                lemma_auto_spec_u128_to_from_be_bytes();
                lemma_auto_spec_u128_to_from_ne_bytes();
            }
            let be = u128_to_be_bytes(x);
            let ne = u128_to_ne_bytes(x);
            let a = u128_from_be_bytes(be.as_slice());
            let b = u128_from_ne_bytes(ne.as_slice());
            assert(a == x && b == x);
        }
    } => Ok(())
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

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_vec_into_iter verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::vec::*;

        fn test() {
            let mut v1: Vec<u32> = Vec::new();
            let mut v2: Vec<u32> = Vec::new();
            v1.push(3);
            v1.push(4);
            assert(v1@ == seq![3u32, 4u32]);

            v2.push(5);
            assert(v2.len() == 1);
            v2.push(7);
            assert(v2@.len() == 2);
            v2.insert(1, 6);
            assert(v2@ == seq![5u32, 6u32, 7u32]);

            v1.append(&mut v2);
            assert(v2@.len() == 0);
            assert(v1@.len() == 5);
            assert(v1@ == seq![3u32, 4u32, 5u32, 6u32, 7u32]);
            v1.remove(2);
            assert(v1@ == seq![3u32, 4u32, 6u32, 7u32]);

            v1.push(8u32);
            v1.push(9u32);
            assert(v1@ == seq![3u32, 4u32, 6u32, 7u32, 8u32, 9u32]);

            v1.swap_remove(5);
            assert(v1@ == seq![3u32, 4u32, 6u32, 7u32, 8u32]);

            let mut i: usize = 0;
            for x in it: v1
                invariant
                    i == it.index(),
                    it.seq() == seq![3u32, 4u32, 6u32, 7u32, 8u32],
            {
                assert(x > 2);
                assert(x < 10);
                i = i + 1;
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_vec_dec verus_code! {
        use vstd::prelude::*;
        struct Tree {
            children: Vec<Tree>,
        }

        fn recurse(tree: &Tree)
            decreases *tree
        {
            if tree.children.len() > 0 {
                recurse(&tree.children[0]);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_vec_as_ref verus_code! {
        use vstd::prelude::*;
        fn test(v: Vec<u8>) {
            let s: &[u8] = v.as_ref();
            assert(s@ == v@);
            assert(s@.len() == 0); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] clone_from_contracts verus_code! {
        use vstd::prelude::*;

        // Arbitrary lengths cover empty, growing, equal, shrinking, and clearing vectors.
        fn clone_from_lengths(dest: &mut Vec<u64>, source: &Vec<u64>) {
            dest.clone_from(source);
            assert(dest@ == source@);
            assert(*dest == *source); // FAILS: contents do not determine whole-Vec equality.
        }

        fn nested_containers(dest: &mut Vec<[u64; 3]>, source: &Vec<[u64; 3]>)
            ensures final(dest).deep_view() == source.deep_view(),
        {
            dest.clone_from(source);
        }

        pub struct Value { pub id: u64, pub scratch: u64 }
        impl View for Value {
            type V = u64;
            open spec fn view(&self) -> u64 { self.id }
        }
        impl Clone for Value {
            fn clone(&self) -> (result: Self)
                ensures result@ == self@,
            { Value { id: self.id, scratch: 0 } }
            fn clone_from(&mut self, source: &Self)
                ensures final(self)@ == source@,
            { self.id = source.id; }
        }

        fn update_generic<T: Clone + View>(dest: &mut T, source: &T)
            requires forall|source: T, previous: T, result: T|
                #[trigger] cloned_from(source, previous, result) ==> result@ == source@,
            ensures final(dest)@ == source@,
        {
            dest.clone_from(source);
            assert(cloned_from(*source, *old(dest), *dest));
        }

        fn grow(dest: &mut Vec<Value>, source: &Vec<Value>)
            requires old(dest).len() <= source.len(),
            ensures
                final(dest).len() == source.len(),
                forall|i: int| 0 <= i < source.len() ==> final(dest)@[i]@ == source@[i]@,
        {
            assert forall|source: Value, previous: Value, result: Value|
                #[trigger] cloned_from(source, previous, result) implies result@ == source@ by {}
            dest.clone_from(source);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // creating an empty vector does not allocate, so it cannot unwind (#3712); `push` can
    #[test] vec_new_no_unwind verus_code! {
        use vstd::prelude::*;
        fn fresh() -> (v: Vec<u16>)
            ensures v@ == Seq::<u16>::empty(),
            no_unwind
        {
            Vec::new()
        }
        fn fresh_in<A: std::alloc::Allocator>(alloc: A) -> Vec<u16, A>
            no_unwind
        {
            Vec::new_in(alloc)
        }
        fn append(v: &mut Vec<u16>)
            no_unwind
        {
            v.push(42); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // `with_capacity` and `reserve` panic if the new capacity exceeds `isize::MAX` bytes
    #[test] vec_capacity_preconditions verus_code! {
        use vstd::prelude::*;
        fn ok(n: usize, v: &mut Vec<u64>)
            requires n < 1000, old(v)@.len() < 1000,
        {
            let w: Vec<u64> = Vec::with_capacity(n);
            v.reserve(n);
            let z: Vec<()> = Vec::with_capacity(usize::MAX);
        }
        fn ok_zst(v: &mut Vec<()>)
            requires old(v)@.len() == 0,
        {
            v.reserve(usize::MAX);
        }
        fn make(n: usize) -> Vec<u8> {
            Vec::with_capacity(n) // FAILS
        }
        fn grow(v: &mut Vec<u8>, n: usize) {
            v.reserve(n); // FAILS
        }
        // only the bound on the bytes fails
        fn grow_wide(v: &mut Vec<u64>, n: usize)
            requires n <= isize::MAX, old(v)@.len() < 1000,
        {
            v.reserve(n); // FAILS
        }
        // zero-sized elements: only the bound on the new length applies
        fn grow_zst(v: &mut Vec<()>)
            requires old(v)@.len() > 0,
        {
            v.reserve(usize::MAX); // FAILS
        }
    } => Err(err) => assert_fails(err, 4)
}

const WITH_CAPACITY_IN: &str = code_str! {
    #![feature(allocator_api)]
    use vstd::prelude::*;
    use std::alloc::Allocator;
    verus! {
    fn ok<A: Allocator>(n: usize, a: A)
        requires n < 1000,
    {
        let v: Vec<u64, A> = Vec::with_capacity_in(n, a);
    }
    fn make<A: Allocator>(n: usize, a: A) -> Vec<u8, A> {
        Vec::with_capacity_in(n, a) // FAILS
    }
    }
};

test_verify_one_file_with_options! {
    // `with_capacity_in` panics if the capacity exceeds `isize::MAX` bytes
    #[test] vec_with_capacity_in_precondition ["no-auto-import-verus_builtin"] =>
        FEATURE_PRELUDE.to_string() + WITH_CAPACITY_IN
    => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // `resize` allocates for the new length
    #[test] vec_resize_precondition verus_code! {
        use vstd::prelude::*;
        fn ok(v: &mut Vec<u64>, n: usize)
            requires n < 1000,
        {
            v.resize(n, 0);
            v.resize(0, 0);
        }
        fn ok_zst(v: &mut Vec<()>) {
            v.resize(usize::MAX, ());
        }
        fn grow(v: &mut Vec<u8>, n: usize) {
            v.resize(n, 0); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // `VecDeque::with_capacity`, `reserve` and `resize` panic if the capacity exceeds
    // `isize::MAX` bytes
    #[test] vecdeque_capacity_preconditions verus_code! {
        use vstd::prelude::*;
        use std::collections::VecDeque;
        fn ok(d: &mut VecDeque<u64>, n: usize)
            requires n < 1000, old(d)@.len() < 1000,
        {
            let e: VecDeque<u64> = VecDeque::with_capacity(n);
            d.reserve(n);
            d.resize(n, 0);
        }
        fn make(n: usize) -> VecDeque<u8> {
            VecDeque::with_capacity(n) // FAILS
        }
        fn grow(d: &mut VecDeque<u8>, n: usize) {
            d.reserve(n); // FAILS
        }
        fn resize(d: &mut VecDeque<u8>, n: usize) {
            d.resize(n, 0); // FAILS
        }
        // only the bound on the new length fails
        fn grow_zst(d: &mut VecDeque<()>, n: usize) {
            d.reserve(n); // FAILS
        }
        fn ok_zst(d: &mut VecDeque<()>, n: usize)
            requires old(d)@.len() + n <= usize::MAX,
        {
            d.reserve(n);
        }
        // only the bound on the bytes fails
        fn grow_wide(d: &mut VecDeque<u64>, n: usize)
            requires n <= isize::MAX, old(d)@.len() < 1000,
        {
            d.reserve(n); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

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
        fn make(n: usize) -> Vec<u8> {
            Vec::with_capacity(n) // FAILS
        }
        fn grow(v: &mut Vec<u8>, n: usize) {
            v.reserve(n); // FAILS
        }
        fn grow_wide(v: &mut Vec<u64>, n: usize)
            requires n <= isize::MAX,
        {
            v.reserve(n); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_map_from_set verus_code! {
        use vstd::set::*;
        use vstd::map::*;

        proof fn test_map_new() {
            let s1 = Set::<int>::empty().insert(1).insert(2).insert(3);
            let m1 = Map::new(s1, |k: int| 10 * k);
            assert(m1[2] == 20);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test1 verus_code! {
        use vstd::set::*;
        use vstd::map::*;

        proof fn test_map() {
            let s1 = Set::<int>::empty().insert(1).insert(2).insert(3);
            let m1 = Map::new(s1, |k: int| 10 * k);
            assert(m1.index(2) == 20);
            let s2 = Set::<int>::empty().insert(1).insert(3).insert(2);
            let m2 = Map::new(s2, |k: int| 3 * k + 7 * k);
            assert(m1 =~= m2);
            let m3 = map![10int => true ==> false, 20int => false ==> true];
            assert(!m3.index(10));
            assert(m3.index(20));
            let m4 = map![10int => true ==> false, 20int => false ==> true,];
            assert(!m4.index(10));
            assert(m4.index(20));
        }

        proof fn testfun_eq() {
            let s = Set::<int>::empty().insert(1).insert(2).insert(3);
            let m1 = Map::new(s, |x: int| x + 4);
            let m2 = Map::new(s, |y: int| y + (2 + 2));
            // m1 and m2 are equal even without extensional equality:
            assert(equal(m1, m2));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test1_fails1 verus_code! {
        use vstd::set::*;
        use vstd::map::*;

        proof fn test_map() {
            let s1 = Set::<int>::empty().insert(1).insert(2).insert(3);
            let m1 = Map::new(s1, |k: int| 10 * k);
            assert(m1.index(2) == 20);
            assert(m1.index(4) == 40); // FAILS
            let s2 = Set::<int>::empty().insert(1).insert(3).insert(2);
            let m2 = Map::new(s2, |k: int| 3 * k + 7 * k);
            assert(m1 =~= m2);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test1_fails2 verus_code! {
        use vstd::set::*;
        use vstd::map::*;

        proof fn test_map() {
            let s1 = Set::<int>::empty().insert(1).insert(2).insert(3);
            let m1 = Map::new(s1, |k: int| 10 * k);
            assert(m1.index(2) == 20);
            let s2 = Set::<int>::empty().insert(1).insert(3).insert(2);
            let m2 = Map::new(s2, |k: int| 3 * k + 8 * k);
            assert(equal(m1, m2)) by {} // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test1_fails_subtype verus_code! {
        use vstd::set::*;
        use vstd::map::*;

        proof fn test_map() {
            let s1 = Set::<int>::empty().insert(1).insert(2).insert(3);
            let m1 = Map::new(s1, |k: int| 10 * k);
            let m3: Map<int, int> = m1;
            let m4: Map<nat, int> = m1; // FAILS: see https://github.com/FStarLang/FStar/issues/1542
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] test1_fails_eq verus_code! {
        use vstd::set::*;
        use vstd::map::*;

        #[verifier::auto_ext_equal(/* no auto_ext_equal */)]
        proof fn testfun_eq() {
            let s = Set::<int>::empty().insert(1).insert(2).insert(3);
            let m1 = Map::new(s, |x: int| x + 4);
            let m2 = Map::new(s, |y: int| (2 + 2) + y);
            // would require extensional equality:
            assert(m1 == m2); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] map_contains verus_code! {
        use vstd::set::*;
        use vstd::map::*;
        use vstd::map_lib::group_map_extra;

        proof fn test() {
            broadcast use group_map_extra;

            let m = map![10int => 100int, 20int => 200int];
            assert(m.contains_key(10));
            assert(m.contains_value(200));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] map_insert_implies_contains verus_code! {
        use vstd::set::*;
        use vstd::map::*;
        use vstd::map_lib::group_map_extra;

        proof fn test(m: Map<int, int>) {
            broadcast use group_map_extra;

            let m2 = m.insert(1int, 2int).insert(3int, 4int);
            assert(m2.contains_key(1));
            assert(m2.contains_value(4));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] map_overwrite verus_code! {
        use vstd::set::*;
        use vstd::map::*;
        use vstd::map_lib::group_map_extra;

        proof fn test() {
            broadcast use group_map_extra;

            let m = map![
                1int => 1int,
                2int => 3int,
            ].insert(1, 2).insert(2, 4);

            // inclusions
            assert(m.contains_value(2));
            assert(m.contains_value(4));

            // non-inclusions
            assert(!m.contains_value(1));
            assert(!m.contains_value(3));
            assert(!m.contains_value(5));

            // overwrite one of the keys
            let m2 = m.insert(1, 3);
            assert(m.insert(1, 3).contains_value(3)); // it has the new value
            assert(!m.insert(1, 3).contains_value(2)); // it does not have the old value
            assert(m.insert(1, 3).contains_value(4)); // it retains the unrelated value from the other key
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] set_choose_regression_408 verus_code! {
        use vstd::set::Set;
        proof fn choose_contains_set(m: Set<nat>)
            requires m.finite(), m.len() > 0
        {
            let c = m.choose();
            assert(m.contains(c));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] tracked_union_map_spec_input verus_code! {
        use vstd::prelude::*;

        proof fn test<V>(tracked perm: V) {
            let tracked mut left = Map::<int, V>::tracked_empty();
            // A spec map must not manufacture tracked ownership of its values.
            left.tracked_union_prefer_right(map![0int => perm]);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    #[test] tracked_union_imap_spec_input verus_code! {
        use vstd::prelude::*;

        proof fn test<V>(tracked perm: V) {
            let tracked mut left = IMap::<int, V>::tracked_empty();
            // A spec map must not manufacture tracked ownership of its values.
            left.tracked_union_prefer_right(imap![0int => perm]);
        }
    } => Err(err) => assert_vir_error_msg(err, "expression has mode spec, expected mode proof")
}

test_verify_one_file! {
    #[test] map_extra_insert_domain_unchanged verus_code! {
        use vstd::prelude::*;

        // `p` is uninterpreted, so the equality has to come from the broadcast lemma
        // rather than from extensional equality on `==` in `ensures`.
        uninterp spec fn p(s: Set<int>) -> bool;

        proof fn test(m: Map<int, int>, k: int, v: int)
            requires
                m.contains_key(k),
                p(m.insert(k, v).dom()),
            ensures
                p(m.dom()),
        {
            broadcast use vstd::map_lib::group_map_extra;
        }
    } => Ok(())
}

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test1 verus_code! {
        use vstd::seq::*;
        use vstd::seq_lib::*;

        proof fn test_seq() {
            let s1 = Seq::new(5, |i: int| 10 * i);
            assert(s1.len() == 5);
            assert(s1.index(3) == 30);
            let s2 = Seq::<int>::empty().push(0).push(10).push(20).push(30).push(40);
            assert(s1 =~= s2);
            assert(s1 == s2);
            let s3 = s2[1..4];
            assert(s3.len() == 3);
            let s4 = Seq::<int>::empty().push(10).push(20).push(30);
            assert(s3 =~= s4);
            let s5 = s3.add(s1);
            assert(s5.len() == 8);
            assert(s5.index(1) == 20);
            assert(s5.index(6) == 30);
            let s6 = s4.map(|i: int, a: int| 2 * i + a);
            assert(s6.len() == s4.len());
            assert(s6.index(2) == 34);
            let s7 = seq![true ==> false, false ==> true];
            assert(!s7.index(0));
            assert(s7.index(1));
            let s8: Seq<int> = seq![5; 10];
            assert(s8[0] == 5);
            assert(s8.len() == 10);

            assert(s1.to_iset().finite());
            assert(s6.to_iset().finite());
            assert(s7.to_iset().finite());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test1_fails1 verus_code! {
        use vstd::seq::*;

        proof fn test_seq() {
            let s1 = Seq::new(5, |i: int| 10 * i);
            assert(s1.len() == 5);
            assert(s1.index(3) == 30);
            assert(s1.index(5) == 50); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test1_fails2 verus_code! {
        use vstd::seq::*;

        proof fn test_seq() {
            let s1 = Seq::new(5, |i: int| 10 * i);
            assert(s1.len() == 5);
            assert(s1.index(3) == 30);
            let s2 = Seq::<int>::empty().push(0).push(10).push(20).push(30).push(40);
            assert(s1 =~= s2);
            assert(s1 == s2);
            let s3 = s2[1..4];
            assert(s3.len() == 3);
            let s4 = Seq::<int>::empty().push(10).push(20).push(30);
            assert(s3 =~= s4);
            let s5 = s3.add(s1);
            assert(s5.len() == 8);
            assert(s5.index(1) == 20);
            assert(s5.index(6) == 30);
            assert(false); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] auto_extensionality_syntax1 verus_code! {
        use vstd::seq::*;
        use vstd::seq_lib::*;
        proof fn test() {
            let s1 = Seq::new(5, |i: int| 10 * i);
            assert(s1.len() == 5);
            assert(s1.index(3) == 30);
            let s2 = Seq::<int>::empty().push(0).push(10).push(20).push(30).push(40);
            assert_seqs_equal!(s1, s2); // old syntax
            assert(s1 == s2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] auto_extensionality_syntax2 verus_code! {
        use vstd::seq::*;
        use vstd::seq_lib::*;
        proof fn test() {
            let s1 = Seq::new(5, |i: int| 10 * i);
            assert(s1.len() == 5);
            assert(s1.index(3) == 30);
            let s2 = Seq::<int>::empty().push(0).push(10).push(20).push(30).push(40);
            assert_seqs_equal!(s1 == s2); // new syntax
            assert(s1 == s2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] filter_lemmas verus_code! {
        use vstd::seq::*;
        use vstd::seq_lib::*;

        proof fn test() {
            let s1 = seq![10, 20, 30, 45, 55, 70];
            let s2 = s1.filter(|x: int| x < 40);
            let s3 = seq![90, 100];
            let s4 = s3.filter(|x: int| x < 40);
            // Test for successful broadcast of filter_lemma
            assert(forall|i: nat| i < s2.len() ==> s2[i as int] < 40);
            // Test for successful broadcast of filter_distributes_over_add
            assert((s1 + s3).filter(|x: int| x < 40) == (s2 + s4));
            // TODO: the following test will verify even if
            // push_distributes_over_add is not broadcasted.
            // Test for successful broadcast of push_distributes_over_add
            assert((s2 + s4).push(120) == s2 + s4.push(120));
        }

        proof fn filter_index_test1() {
           let seq: Seq<int> = seq![1, 2, 3, 4, 5];
           let even_indexed_vals: Seq<int> = seq.filter_index(|i:int| i % 2 == 0);
           reveal_with_fuel(Seq::<_>::filter_index, 6); // Needed for Verus to unfold the recursive definition of filter_index
           assert(even_indexed_vals =~= seq![1, 3, 5]);
        }

        proof fn filter_index_test2() {
           let seq: Seq<int> = seq![1, 2, 3, 4, 5];
           let even_indexed_vals: Seq<int> = seq.filter_index(|i:int| i % 2 == 0 && seq[i] >= 3);
           reveal_with_fuel(Seq::<_>::filter_index, 6); // Needed for Verus to unfold the recursive definition of filter_index
           assert(even_indexed_vals =~= seq![3, 5]);
        }

        proof fn filter_index_test1a() {
            let seq: Seq<int> = seq![1, 2, 3, 4, 5];
            let even_indexed_vals: Seq<int> = seq.filter_index(|i:int| i % 2 == 0);
            broadcast use Seq::lemma_filter_index;

            assert(even_indexed_vals.contains(1));
            assert(!even_indexed_vals.contains(2));
            assert(even_indexed_vals.contains(3));
            assert(!even_indexed_vals.contains(4));
            assert(even_indexed_vals.contains(5));
        }

        proof fn filter_index_test2a() {
            let seq: Seq<int> = seq![1, 2, 3, 4, 5];
            let even_indexed_vals: Seq<int> = seq.filter_index(|i:int| i % 2 == 0 && seq[i] >= 3);
            broadcast use Seq::lemma_filter_index;
            assert(!even_indexed_vals.contains(1));
            assert(!even_indexed_vals.contains(2));
            assert(even_indexed_vals.contains(3));
            assert(!even_indexed_vals.contains(4));
            assert(even_indexed_vals.contains(5));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] range_syntax verus_code! {
        use vstd::prelude::*;

        proof fn test(s: Seq<bool>) {
            assert(s[..] == s);
            assert(s[10..] == s[10..s.len()]);
            assert(s[..20] == s[0..20]);
            assert(s[..=19] == s[0..20]);
            assert(s[10..20] == s[10..20]);
            assert(s[10..=19] == s[10..20]);

            assert(s[..] == s);
            assert(s[10u32..] == s[10..s.len()]);
            assert(s[..20nat] == s[0..20]);
            assert(s[..=19u8] == s[0..20]);
            assert(s[10i64..20u16] == s[10..20]);
            assert(s[10i128..=19int] == s[10..20]);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] seq_extra_subrange_push verus_code! {
        use vstd::prelude::*;

        // `p` is uninterpreted, so the equality has to come from the broadcast lemma
        // rather than from extensional equality on `==` in `ensures`.
        uninterp spec fn p(s: Seq<int>) -> bool;

        proof fn test(s: Seq<int>, x: int, i: int, j: int)
            requires
                0 <= i <= j <= s.len(),
                p(s.push(x)[i..j]),
            ensures
                p(s[i..j]),
        {
            broadcast use Seq::group_seq_extra;
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] seq_extra_map_values_distributes_over_add verus_code! {
        use vstd::prelude::*;

        // `p` is uninterpreted, so the equality has to come from the broadcast lemma
        // rather than from extensional equality on `==` in `ensures`.
        uninterp spec fn p(s: Seq<int>) -> bool;

        proof fn test(a: Seq<int>, b: Seq<int>, f: spec_fn(int) -> int)
            requires
                p((a + b).map_values(f)),
            ensures
                p(a.map_values(f) + b.map_values(f)),
        {
            broadcast use Seq::group_seq_extra;
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] seq_extra_add_singleton verus_code! {
        use vstd::prelude::*;

        // `p` is uninterpreted, so the equality has to come from the broadcast lemma
        // rather than from extensional equality on `==` in `ensures`.
        uninterp spec fn p(s: Seq<int>) -> bool;

        proof fn test(s: Seq<int>, x: int)
            requires
                p(s + seq![x]),
            ensures
                p(s.push(x)),
        {
            broadcast use Seq::group_seq_extra;
        }
    } => Ok(())
}

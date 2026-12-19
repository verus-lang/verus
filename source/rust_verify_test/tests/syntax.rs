#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// `a !has b` and `a !is V` are binary operators; with no operand before the `!`, it negates a call
// of a function or closure that is named `has` or `is`.

test_verify_one_file! {
    #[test] negated_has_is_calls verus_code! {
        use vstd::prelude::*;
        fn negated_call_after_keyword(x: usize, b: bool) -> bool {
            let has = |i: usize| -> (r: bool) ensures r == (i < 3) { i < 3 };
            let is = |i: usize| -> (r: bool) ensures r == (i < 4) { i < 4 };
            if !has(x) {
                return !is(x);
            }
            if !is(x) && !has(x) {
                return false;
            }
            let c = !has(x);
            let d = b && !is(x);
            let e = match x {
                0 => !has(x),
                _ => !is(x),
            };
            let f = (!has(x), !is(x));
            let g = { !is(x) };
            let h = if b { !has(x) } else { !is(x) };
            c || d || e || f.0 || f.1 || g || h
        }

        proof fn negated_spec_closures(x: int) {
            let has = |i: int| i < 3;
            let is = |i: int| i < 4;
            assert(x >= 4 ==> !has(x) && !is(x));
            assert(x == 3 ==> !has(x) && is(x));
            assert(if x > 5 { !has(x) } else { true });
        }

        spec fn has(i: int) -> bool { i < 3 }
        spec fn is(i: int) -> bool { i < 4 }

        proof fn negated_spec_calls(x: int)
            requires !has(x),
            ensures !is(x) ==> !has(x) && !is(x),
        {
            assert(!has(x) ==> x >= 3);
            assert(b_implies(x));
        }

        spec fn b_implies(x: int) -> bool { !has(x) ==> !(x < 3) }
    } => Ok(())
}

test_verify_one_file! {
    #[test] binary_has_is_unchanged verus_code! {
        use vstd::prelude::*;
        enum E { A, B }
        proof fn binary(s: Set<int>, e: E)
            requires s.contains(3), e is A,
        {
            assert(s has 3);
            assert(!(s !has 3));
            assert(e !is B);
            assert((s has 3) && (e !is B));
            assert(s has 3 ==> e !is B);
            assert(s.remove(3) !has 3);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] binary_has_is_still_binary verus_code! {
        use vstd::prelude::*;
        enum E { A, B }
        proof fn binary(s: Set<int>, e: E)
            requires s.contains(3), e is A,
        {
            assert(s !has 3); // FAILS
        }
        proof fn binary_is(e: E)
            requires e is A,
        {
            assert(e !is A); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

// Tokens that end an operand before `!has` / `!is`: the postfix view `@`, a tuple field `.0`, a
// cast to a type with generic arguments, and the `>` of a turbofish path.

test_verify_one_file! {
    #[test] binary_has_is_after_view verus_code! {
        use vstd::prelude::*;
        enum E { A, B }
        proof fn view_has(gs: Ghost<Set<int>>, v: Vec<int>)
            requires gs@.contains(4),
        {
            assert(gs@ !has 3 || true);
            assert(gs@ has 4);
            assert(!(gs@ !has 4));
            assert(gs@ has 4 ==> gs@ !has 5 || true);
        }
        proof fn view_is(ge: Ghost<E>)
            requires ge@ is A,
        {
            assert(ge@ !is B);
            assert((ge@ !is B) && (ge@ is A));
        }
        proof fn view_has_after_and(gs: Ghost<Set<int>>, b: bool) {
            assert(b ==> (gs@ !has 3 || true));
            assert(!has_ex(3) ==> true);
        }
        spec fn has_ex(i: int) -> bool { i < 3 }
    } => Ok(())
}

test_verify_one_file! {
    #[test] binary_has_is_still_binary_after_view verus_code! {
        use vstd::prelude::*;
        proof fn view_has(gs: Ghost<Set<int>>)
            requires gs@.contains(4),
        {
            assert(gs@ !has 4); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] binary_has_is_after_field verus_code! {
        use vstd::prelude::*;
        enum E { A, B }
        proof fn field_has(p: (Set<int>, E), q: ((Set<int>, int), int))
            requires p.0.contains(4), p.1 is A,
        {
            assert(p.0 !has 3 || true);
            assert(p.0 has 4);
            assert(p.1 !is B);
            assert(q.0.0 !has 3 || true);
            assert(!(p.0 !has 4));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] binary_has_is_after_generic_path verus_code! {
        use vstd::prelude::*;
        enum E { A, B }
        spec fn mk<T>(t: T) -> T { t }
        proof fn turbofish(s: Set<int>, e: E)
            requires s.contains(4), e is A,
        {
            assert(mk::<Set<int>>(s) has 4);
            assert(mk::<Set<int>>(s) !has 3 || true);
            assert(mk::<E>(e) !is B);
            assert(s.remove(3) !has 3);
        }
    } => Ok(())
}

test_verify_one_file! {
    // the `>` of `==>` and `<==>` is not the end of a generic path: `!has(y)` is a negated call
    #[test] negated_call_after_comparison verus_code! {
        use vstd::prelude::*;
        spec fn has(i: int) -> bool { i < 3 }
        proof fn after_comparison(x: int, b: bool) {
            assert(b == !has(x) ==> true);
            assert(b ==> !has(x) || true);
            assert((b <==> !has(x)) || true);
        }
    } => Ok(())
}

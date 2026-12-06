//! Kani harnesses that check Verus `vstd` `assume_specification` contracts against the real
//! Rust standard library.
//!
//! vstd's specifications of std are trusted: Verus never checks them against what std does.
//! Each harness here re-implements a specification's postcondition as plain Rust and checks
//! it against the std API it describes, for all inputs (or all inputs up to a stated bound).
//! A failing harness is a specification that disagrees with std.
//!
//! These are the specifications that `tools/vstd-spec-check` (Verus SpecCheck) cannot check
//! with Kani yet (see its README):
//! - `bits`, `chars`: bit counts, and the `char` and UTF-8 specifications;
//! - this file: the signed division and remainder specifications, `wrapping_*`,
//!   `Option`/`Result` predicates, `RangeInclusive` bounds and `enumerate`, and regression
//!   harnesses for two specification bugs that have been fixed (#2603, #2674).
//!
//! Every `spec_*` function is plain Rust, so the crate also builds and runs its tests under
//! stock `rustc` (`cargo test`), where the harness predicates are checked exhaustively on
//! small domains with the toolchain Verus pins.

#![allow(clippy::all, dead_code)]

/// Bit counts (`std_specs/bits.rs`)
pub mod bits;

/// `char` predicates and conversions (`std_specs/char.rs`) and UTF-8 (`utf8.rs`)
pub mod chars;

use std::ops::{Bound, RangeBounds, RangeInclusive};

// ===========================================================================
// RangeInclusive bounds (#2674)
// ---------------------------------------------------------------------------
// vstd (`std_specs/range.rs`) models a `RangeInclusive` by its view `{ start, end,
// exhausted }`. `RangeInclusive::new` gives `{ start, end, exhausted: false }`. A range is
// empty (`spec_range_inclusive_is_empty`) when it is exhausted or `start > end`; then
// `start_bound`/`end_bound` are unspecified and, for a totally ordered `Idx`, it contains
// nothing (`axiom_range_inclusive_empty_contains`). Otherwise the bounds are
// `Included(start)`/`Included(end)`.
//
// #2674: the spec once claimed `end_bound() == Included(end)` unconditionally. After
// iteration had exhausted the range, std 1.98 returned `Excluded(end)`. Since Rust 1.99,
// `next` steps `start` past `end` instead of setting `exhausted` (except on overflow), so
// `end_bound()` is `Included(end)` again. The current spec leaves the bounds of an empty
// range unspecified, which holds for both. The harnesses below check what the current spec
// does say, on fresh and on iterated ranges.
// ===========================================================================

fn bound_owned(b: Bound<&u8>) -> Bound<u8> {
    match b {
        Bound::Included(&x) => Bound::Included(x),
        Bound::Excluded(&x) => Bound::Excluded(x),
        Bound::Unbounded => Bound::Unbounded,
    }
}

/// The current spec's claims about a fresh range `lo..=hi`.
fn range_inclusive_fresh_spec_holds(lo: u8, hi: u8) -> bool {
    let r: RangeInclusive<u8> = lo..=hi;
    // `is_empty`: exhausted (false for a fresh range) or out of order
    if r.is_empty() != (lo > hi) {
        return false;
    }
    if !r.is_empty() {
        bound_owned(r.start_bound()) == Bound::Included(lo)
            && bound_owned(r.end_bound()) == Bound::Included(hi)
    } else {
        true
    }
}

/// The current spec's claims about `lo..=hi` after `steps` calls of `next`: the items are
/// `lo, lo + 1, ..` (as many as the range has, `remaining`); once they are used up the range
/// is empty and contains nothing.
fn range_inclusive_iterated_spec_holds(lo: u8, hi: u8, steps: u8, x: u8) -> bool {
    let mut r: RangeInclusive<u8> = lo..=hi;
    let len: u16 = if lo <= hi { (hi - lo) as u16 + 1 } else { 0 };
    for i in 0..steps as u16 {
        let expected = if i < len {
            Some((lo as u16 + i) as u8)
        } else {
            None
        };
        if r.next() != expected {
            return false;
        }
    }
    if steps as u16 >= len {
        r.is_empty() && !r.contains(&x)
    } else {
        !r.is_empty()
    }
}

#[cfg(kani)]
#[kani::proof]
fn range_inclusive_fresh_spec() {
    assert!(range_inclusive_fresh_spec_holds(kani::any(), kani::any()));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn range_inclusive_iterated_spec() {
    let lo: u8 = kani::any();
    let hi: u8 = kani::any();
    let steps: u8 = kani::any();
    kani::assume(steps <= 3);
    // short ranges, so that 3 steps can use them up
    kani::assume(hi <= lo.saturating_add(2));
    assert!(range_inclusive_iterated_spec_holds(
        lo,
        hi,
        steps,
        kani::any()
    ));
}

// ===========================================================================
// Regression #2603 — signed checked_rem / checked_rem_euclid
// ---------------------------------------------------------------------------
// OLD buggy spec (before PR #2606, `source/vstd/
// std_specs/num.rs`, signed `checked_rem` / `checked_rem_euclid`):
//     checked_rem:        if rhs == 0 { None } else { Some(<sign-cased rem>) }
//     checked_rem_euclid: if rhs == 0 { None }
//                         else if MIN <= lhs%rhs <= MAX { Some(lhs%rhs) }
//                         else { None }
//   Both MISS the `lhs == MIN && rhs == -1` overflow case.
//
// Current spec (`std_specs/num.rs`, signed `checked_rem` / `checked_rem_euclid`):
//     if rhs == 0 || (lhs == <$iN>::MIN && rhs == -1) { None } else { Some(..) }
//
// Real std: i8::MIN.checked_rem(-1) == None and
//           i8::MIN.checked_rem_euclid(-1) == None (the division overflows).
// ===========================================================================

/// OLD (buggy) `checked_rem` spec projection for i8, faithful to the pre-#2606
/// sign-cased body, computed over i128 to avoid intermediate overflow.
fn spec_2603_checked_rem_old_i8(lhs: i8, rhs: i8) -> Option<i8> {
    if rhs == 0 {
        return None;
    }
    let x = lhs as i128;
    let d = rhs as i128;
    let output = if x == 0 {
        0
    } else if x > 0 && d > 0 {
        x % d
    } else if x < 0 && d < 0 {
        ((x * -1) % (d * -1)) * -1
    } else if x < 0 {
        ((x * -1) % d) * -1
    } else {
        x % (d * -1)
    };
    if output < i8::MIN as i128 || output > i8::MAX as i128 {
        None
    } else {
        Some(output as i8)
    }
}

/// NEW (fixed) `checked_rem` spec projection: truncated remainder, guarded.
fn spec_2603_checked_rem_new_i8(lhs: i8, rhs: i8) -> Option<i8> {
    if rhs == 0 || (lhs == i8::MIN && rhs == -1) {
        None
    } else {
        Some(((lhs as i128) % (rhs as i128)) as i8)
    }
}

/// OLD (buggy) `checked_rem_euclid` spec projection for i8.
fn spec_2603_checked_rem_euclid_old_i8(lhs: i8, rhs: i8) -> Option<i8> {
    if rhs == 0 {
        return None;
    }
    // Verus spec `%` on `int` is Euclidean modulo.
    let m = (lhs as i128).rem_euclid(rhs as i128);
    if m >= i8::MIN as i128 && m <= i8::MAX as i128 {
        Some(m as i8)
    } else {
        None
    }
}

/// NEW (fixed) `checked_rem_euclid` spec projection: Euclidean rem, guarded.
fn spec_2603_checked_rem_euclid_new_i8(lhs: i8, rhs: i8) -> Option<i8> {
    if rhs == 0 || (lhs == i8::MIN && rhs == -1) {
        None
    } else {
        Some((lhs as i128).rem_euclid(rhs as i128) as i8)
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::should_panic] // the pre-fix spec is wrong; this assertion must fail
fn r2603_checked_rem_old_spec_is_falsifiable() {
    let lhs: i8 = kani::any();
    let rhs: i8 = kani::any();
    // MUST FAIL: at (MIN, -1) the OLD spec yields Some(0) but std yields None.
    assert_eq!(
        spec_2603_checked_rem_old_i8(lhs, rhs),
        lhs.checked_rem(rhs),
        "#2603: OLD checked_rem spec disagrees with real std"
    );
}

#[cfg(kani)]
#[kani::proof]
fn r2603_checked_rem_new_spec_holds() {
    let lhs: i8 = kani::any();
    let rhs: i8 = kani::any();
    assert_eq!(
        spec_2603_checked_rem_new_i8(lhs, rhs),
        lhs.checked_rem(rhs),
        "#2603: NEW checked_rem spec must match real std"
    );
}

#[cfg(kani)]
#[kani::proof]
#[kani::should_panic] // the pre-fix spec is wrong; this assertion must fail
fn r2603_checked_rem_euclid_old_spec_is_falsifiable() {
    let lhs: i8 = kani::any();
    let rhs: i8 = kani::any();
    // MUST FAIL at (MIN, -1): OLD spec Some(0), std None.
    assert_eq!(
        spec_2603_checked_rem_euclid_old_i8(lhs, rhs),
        lhs.checked_rem_euclid(rhs),
        "#2603: OLD checked_rem_euclid spec disagrees with real std"
    );
}

#[cfg(kani)]
#[kani::proof]
fn r2603_checked_rem_euclid_new_spec_holds() {
    let lhs: i8 = kani::any();
    let rhs: i8 = kani::any();
    assert_eq!(
        spec_2603_checked_rem_euclid_new_i8(lhs, rhs),
        lhs.checked_rem_euclid(rhs),
        "#2603: NEW checked_rem_euclid spec must match real std"
    );
}

// ===========================================================================
// Scalar specifications. Each mirrors a current vstd specification (named in its doc
// comment) and must hold.
// ===========================================================================

// --- num.rs: wrapping_* (u8) ---------------------------------------------

/// mirrors `std_specs/num.rs`: <u8>::wrapping_add  (mod 256 arithmetic)
#[cfg(kani)]
#[kani::proof]
fn s_u8_wrapping_add() {
    let x: u8 = kani::any();
    let y: u8 = kani::any();
    let spec = ((x as u16 + y as u16) % 256) as u8;
    assert_eq!(spec, x.wrapping_add(y));
}

/// mirrors `std_specs/num.rs`: <u8>::wrapping_sub  (mod 256 arithmetic)
#[cfg(kani)]
#[kani::proof]
fn s_u8_wrapping_sub() {
    let x: u8 = kani::any();
    let y: u8 = kani::any();
    let spec = (((x as i16 - y as i16) & 0xff) as u16) as u8;
    assert_eq!(spec, x.wrapping_sub(y));
}

// --- option.rs -----------------------------------------------------------

/// mirrors `std_specs/option.rs`: Option::is_some / is_none
#[cfg(kani)]
#[kani::proof]
fn s_option_is_some_none() {
    let some: bool = kani::any();
    let v: u8 = kani::any();
    let o: Option<u8> = if some { Some(v) } else { None };
    assert_eq!(o.is_some(), matches!(o, Some(_)));
    assert_eq!(o.is_none(), matches!(o, None));
    // is_some and is_none are exact complements (option.rs models).
    assert_eq!(o.is_some(), !o.is_none());
}

// --- result.rs -----------------------------------------------------------

/// mirrors `std_specs/result.rs`: Result::is_ok / is_err
#[cfg(kani)]
#[kani::proof]
fn s_result_is_ok_err() {
    let ok: bool = kani::any();
    let v: u8 = kani::any();
    let r: Result<u8, u8> = if ok { Ok(v) } else { Err(v) };
    assert_eq!(r.is_ok(), matches!(r, Ok(_)));
    assert_eq!(r.is_err(), matches!(r, Err(_)));
    assert_eq!(r.is_ok(), !r.is_err());
}

// ===========================================================================
// Concrete-replay unit tests (run under stock `rustc` via `cargo test`).
// These pin the historical counterexamples so the regression signal survives
// even when Kani is not installed.
// ===========================================================================

/// vstd's `rust_div`/`rust_rem` (`vstd/arithmetic/div_mod.rs`), transcribed with
/// Euclidean `/` and `%` on unbounded integers (i64 is wide enough for i8/i16/i32 operands).
/// They are the ensures of vstd's signed `Div`/`Rem`/`DivAssign`/`RemAssign` specifications.
pub fn spec_rust_div(a: i64, b: i64) -> i64 {
    if a == 0 {
        0
    } else if a > 0 {
        a.div_euclid(b)
    } else {
        -((-a).div_euclid(b))
    }
}
pub fn spec_rust_rem(a: i64, b: i64) -> i64 {
    if a == 0 {
        0
    } else if a > 0 {
        a.rem_euclid(b)
    } else {
        -((-a).rem_euclid(b))
    }
}

#[cfg(kani)]
#[kani::proof]
fn signed_div_rem_specs_match_std_i8() {
    let a: i8 = kani::any();
    let b: i8 = kani::any();
    // the specifications' preconditions: nonzero divisor, no MIN / -1 overflow
    kani::assume(b != 0 && !(a == i8::MIN && b == -1));
    assert_eq!((a / b) as i64, spec_rust_div(a as i64, b as i64));
    assert_eq!((a % b) as i64, spec_rust_rem(a as i64, b as i64));
    let (mut x, mut y) = (a, a);
    x /= b;
    y %= b;
    assert_eq!(x as i64, spec_rust_div(a as i64, b as i64));
    assert_eq!(y as i64, spec_rust_rem(a as i64, b as i64));
}

/// vstd `std_specs/iter.rs`: `enumerate()`'s `remaining` is the inner iterator's with each
/// item paired with its position.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn enumerate_spec() {
    let a: [u8; 3] = kani::any();
    let mut n = 0usize;
    for (k, x) in a.iter().enumerate() {
        assert!(k == n);
        assert!(*x == a[n]);
        n += 1;
    }
    assert!(n == 3);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_range_inclusive_specs_match_std() {
        for lo in 0..=u8::MAX {
            for hi in 0..=u8::MAX {
                assert!(range_inclusive_fresh_spec_holds(lo, hi));
                if hi <= lo.saturating_add(2) {
                    for steps in 0..=4 {
                        for x in [0, lo, hi, lo.wrapping_add(1), u8::MAX] {
                            assert!(range_inclusive_iterated_spec_holds(lo, hi, steps, x));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn replay_2603_checked_rem_min_neg1() {
        // Real std: i8::MIN.checked_rem(-1) == None.
        assert_eq!(i8::MIN.checked_rem(-1), None);
        // OLD spec disagrees (Some(0)); NEW spec agrees (None).
        assert_eq!(spec_2603_checked_rem_old_i8(i8::MIN, -1), Some(0));
        assert_eq!(spec_2603_checked_rem_new_i8(i8::MIN, -1), None);
    }

    #[test]
    fn replay_2603_checked_rem_euclid_min_neg1() {
        assert_eq!(i8::MIN.checked_rem_euclid(-1), None);
        assert_eq!(spec_2603_checked_rem_euclid_old_i8(i8::MIN, -1), Some(0));
        assert_eq!(spec_2603_checked_rem_euclid_new_i8(i8::MIN, -1), None);
    }

    #[test]
    fn exhaustive_i8_signed_div_rem_specs_match_std() {
        for a in i8::MIN..=i8::MAX {
            for b in i8::MIN..=i8::MAX {
                if b == 0 || (a == i8::MIN && b == -1) {
                    continue;
                }
                assert_eq!((a / b) as i64, super::spec_rust_div(a as i64, b as i64));
                assert_eq!((a % b) as i64, super::spec_rust_rem(a as i64, b as i64));
            }
        }
    }

    #[test]
    fn exhaustive_i8_new_specs_match_std() {
        // Exhaustive 256*256 concrete check that the NEW specs match std.
        for lhs in i8::MIN..=i8::MAX {
            for rhs in i8::MIN..=i8::MAX {
                assert_eq!(spec_2603_checked_rem_new_i8(lhs, rhs), lhs.checked_rem(rhs));
                assert_eq!(
                    spec_2603_checked_rem_euclid_new_i8(lhs, rhs),
                    lhs.checked_rem_euclid(rhs)
                );
            }
        }
    }

    #[test]
    fn exhaustive_i8_old_specs_have_a_counterexample() {
        // The OLD specs must disagree with std for at least one input.
        let mut rem_bad = false;
        let mut euclid_bad = false;
        for lhs in i8::MIN..=i8::MAX {
            for rhs in i8::MIN..=i8::MAX {
                if spec_2603_checked_rem_old_i8(lhs, rhs) != lhs.checked_rem(rhs) {
                    rem_bad = true;
                }
                if spec_2603_checked_rem_euclid_old_i8(lhs, rhs) != lhs.checked_rem_euclid(rhs) {
                    euclid_bad = true;
                }
            }
        }
        assert!(rem_bad, "OLD checked_rem spec should be falsifiable");
        assert!(
            euclid_bad,
            "OLD checked_rem_euclid spec should be falsifiable"
        );
    }
}

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// All these tests are marked as #[ignore] unless Verus is compiled with `--features singular`
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    simple_1 verus_code! {
        proof fn test(x: int, y: int, z:int, m:int) by(integer_ring)
          requires (x-y) % m == 0, m != 0,
          ensures (x*z- y*z) % m == 0
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    simple_2 verus_code! {
        proof fn test(x: int, y: int, z:int) by(integer_ring)
            ensures
                (x+y+z)*(x+y+z) == x*x + y*y + z*z + 2*(x*y + y*z + z*x)
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mont_mul_1 verus_code! {
        proof fn test(a:int, s:int, R:int, M:int, RR:int, R_INV:int) by(integer_ring)
            requires
                M != 0,
                (a * R - RR * s) % M == 0,
                (R_INV * R - 1) % M == 0,
                (RR - R * R % M) == 0,
            ensures
                (a - s*R) % M == 0
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mont_mul_2 verus_code! {
        proof fn test(p2_full: int, BASE: int, ui: int, m0: int, m0d: int, p1_lh: int, p1_full: int) by(integer_ring)
            requires
                BASE != 0,
                p2_full == ui * m0 + p1_lh,
                (p1_full - p1_lh) % BASE == 0,
                (m0d * m0 - (BASE-1)) % BASE == 0,
                (ui - p1_full * m0d) % BASE == 0,
            ensures
                p2_full % BASE == 0
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    wide_mul verus_code! {
        proof fn test (
            B: int,
            p0: int, p1: int, p2: int, p3: int,
            p4: int, p5: int, p6: int, p7: int,
            p8: int, p9: int, p10: int, p11: int,
            p12: int, p13: int, p14: int, p15: int,
            x: int, x_0: int, x_1: int, x_2: int, x_3: int,
            y: int, y_0: int, y_1: int,y_2: int, y_3: int) by(integer_ring)

            requires
                x == x_0 + x_1 * B + x_2 * B * B + x_3 * B * B * B,
                y == y_0 + y_1 * B + y_2 * B * B + y_3 * B * B * B,
                p0 == x_0 * y_0,
                p1 == x_1 * y_0,
                p2 == x_0 * y_1,
                p3 == x_2 * y_0,
                p4 == x_1 * y_1,
                p5 == x_0 * y_2,
                p6 == x_3 * y_0,
                p7 == x_2 * y_1,
                p8 == x_1 * y_2,
                p9 == x_0 * y_3,
                p10 == x_3 * y_1,
                p11 == x_2 * y_2,
                p12 == x_1 * y_3,
                p13 == x_3 * y_2,
                p14 == x_2 * y_3,
                p15 == x_3 * y_3,
            ensures
                x * y == p0 + (p1 + p2) * B + (p3 + p4 + p5) * B * B + (p6 + p7 + p8 + p9) * B * B * B + (p10 + p11 + p12) * B * B * B * B + (p13 + p14) * B * B * B * B * B + p15 * B * B * B * B * B * B

        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    uninterpreted_function verus_code! {
        spec fn square(a:int) -> int{
            a*a
        }
        spec fn quad(a:int) -> int{
            a*a*a*a
        }
        proof fn test(x:int, y:int, m:int) by(integer_ring)
            requires
                m != 0,
                (square(x) - square(y)) % m == 0,
                square(x) == x*x,
                square(y) == y*y,
                quad(x) == x*x*x*x,
                quad(y) == y*y*y*y,
            ensures (quad(x) - quad(y)) % m == 0
        {}
    } => Ok(())
}

// Failing test cases
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    simple_fail_1 verus_code! {
        proof fn test(x: int, y: int, z:int, m:int) by(integer_ring)
            requires
                m != 0,
                (x-y) % m == 0
            ensures (x*z + y*z) % m == 0 //FAILS
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    simple_fail_2 verus_code! {
        proof fn test(x: int, y: int, z:int) by(integer_ring)
            ensures
                (x+y+z)*(x+y+z) == x*x + y*y + z + 2*(x*y + y*z + z*x) // FAILS
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    wide_mul_fail verus_code! {
        proof fn test(
            B: int,
            p0: int, p1: int, p2: int, p3: int,
            p4: int, p5: int, p6: int, p7: int,
            p8: int, p9: int, p10: int, p11: int,
            p12: int, p13: int, p14: int, p15: int,
            x: int, x_0: int, x_1: int, x_2: int, x_3: int,
            y: int, y_0: int, y_1: int,y_2: int, y_3: int) by(integer_ring)

            requires
                x == x_0 + x_1 * B + x_2 * B * B + x_3 * B * B * B,
                y == y_0 + y_1 * B + y_2 * B * B + y_3 * B * B * B,
                p0 == x_0 * y_0,
                p1 == x_1 * y_0,
                p2 == x_0 * y_1,
                p3 == x_2 * y_0,
                p4 == x_1 * y_1,
                p5 == x_0 * y_2,
                p6 == x_3 * y_0,
                p7 == x_2 * y_2,   // originally  p7 == x_2 * y_1
                p8 == x_1 * y_2,
                p9 == x_0 * y_3,
                p10 == x_3 * y_1,
                p11 == x_2 * y_2,
                p12 == x_1 * y_3,
                p13 == x_3 * y_2,
                p14 == x_2 * y_3,
                p15 == x_3 * y_3,
            ensures x * y == p0 + (p1 + p2) * B + (p3 + p4 + p5) * B * B + (p6 + p7 + p8 + p9) * B * B * B + (p10 + p11 + p12) * B * B * B * B + (p13 + p14) * B * B * B * B * B + p15 * B * B * B * B * B * B // FAILS
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    type_fail verus_code! {
        proof fn test(x: u32, y: u32, z:u32, m:int) by(integer_ring) // FAILS (not supported)
            requires
              m != 0,
              (x-y) % m == 0
            ensures
              (x*z - y*z) % m == 0
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    reserved_keyword verus_code! {
        proof fn test(singular_tmp_1 : int, y: int, z:int, m:int) by(integer_ring)
            requires (singular_tmp_1 - y) % m == 0, m != 0,
            ensures (singular_tmp_1 * z- y*z) % m == 0
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    div_by_zero_fail verus_code! {
        proof fn may_div_zero(x : int) by(integer_ring)
            requires x != 0
            ensures x % x == 0
        {}

        proof fn div_by_zero_fails() {
            let a = 0int;
            may_div_zero(a); // FAILS , `x` shouldn't be zero
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    missing_nonzero_divisor verus_code! {
        proof fn may_div_zero(x : int) by(integer_ring)
            ensures x % x == 0
        {}
    } => Err(err) => assert_vir_error_msg(err, "integer_ring: this lemma must have `x != 0` as a precondition")
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    literal_divisor_ok verus_code! {
        proof fn lit(x : int) by(integer_ring)
            ensures (x * 4) % 4 == 0
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mod_zero_via_trait_impl verus_code! {
        // Callers of a trait method see the trait's spec (ordinary `%`), not `singular_mod`,
        // so an `integer_ring` impl must not be able to prove facts about `x % 0`.
        trait T { proof fn f(x: int) ensures x % 0 == x; }
        struct S;
        impl T for S { proof fn f(x: int) by(integer_ring) {} }
    } => Err(err) => assert_vir_error_msg(err, "integer_ring: this lemma must have `0 != 0` as a precondition")
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mul_mod_noop verus_code! {
        pub proof fn test(x: int, y: int, m: int) by(integer_ring)
            requires m != 0,
            ensures
                ((x % m) * y) % m == (x * y) % m,
                (x * (y % m)) % m == (x * y) % m,
                ((x % m) * (y % m)) % m == (x * y) % m
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mul_mod_noop_fail_1 verus_code! {
        pub proof fn test(x: int, y: int, m: int) by(integer_ring)
            requires m != 0,
            ensures
                ((x % m) * y) % m == (x * y) % m,
                ((x % m) * (y % m)) % m == (x) % m, // FAILS
                (x * (y % m)) % m == (x * y) % m
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mul_mod_noop_fail_2 verus_code! {
        pub proof fn test(x: int, y: int, m: int) by(integer_ring)
            requires m != 0,
            ensures
                ((x % m) * y) % m == (x * y) % m,
                ((x % m) * (y % m)) % m == (x) % m, // FAILS
                (x * (y % m)) % m == (x) % m // also FAILS (but should not report this, since we stop at the first failure)
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    gt_not_supported verus_code! {
        proof fn test(x: int, y: int, z:int, m:int) by(integer_ring)
            requires (x-y) % m > 0  //FAILS (not supported)
            ensures (x*z + y*z) % m == 0
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    lt_not_supported verus_code! {
        proof fn test(x: int, y: int, z:int, m:int) by(integer_ring)
            requires (x-y) % m == 0
            ensures (x*z + y*z) % m < 0 //FAILS (not supported)
        {}
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    warnings verus_code! {
        pub proof fn foo(x: int, y:int, d:int, small_x:int, small_y:int, tmp1:int, tmp2:int) by(integer_ring)
            requires
                (d + 1) != 0,
                small_x == x % d,
                small_y == y % d,
                tmp1 == (small_y - small_x) % d,
                tmp2 == (y - x) % d,
            ensures
                (tmp1 - tmp2) % d == 0
        {}
    } => Err(err) => {
        assert_eq!(err.errors.len(), 1);
        assert!(err.errors[0].message.contains("integer_ring: this lemma must have `d != 0` as a precondition, since this expression is used as a divisor"));
        assert!(err.warnings.iter().any(|w| w.message.contains("integer_ring: this precondition is superfluous and has no impact on the `integer_ring` decision procedure")));
    }
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    unary_minus_fail_1 verus_code! {
        proof fn bad(x: int) by(integer_ring)
            ensures
                x * (i8::MIN as int) == x * 128 // FAILS
        { }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    unary_minus_ok verus_code! {
        proof fn bad(x: int) by(integer_ring)
            ensures
                x * (i8::MIN as int) + 64 * x + 64 * x == 0
        { }
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    overflow_bad1_issue3181 verus_code! {
        #[verifier::integer_ring]
        proof fn bad()
            ensures
                65536int * 65536int == 0, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    overflow_bad2_issue3181 verus_code! {
        #[verifier::integer_ring]
        proof fn bad2(x: int)
            ensures
                x * (2147483647int + 1int) == x * (0int - 2147483648int), // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    overflow_good_issue3181 verus_code! {
        #[verifier::integer_ring]
        proof fn good()
            ensures
                65536int * 65536int == 4294967296,
        {
        }
    } => Ok(())
}

// A goal `g` with a modulus `m` is proved when `g` is in the ideal of the requires plus `m`.
// These are false, but `c * g` is in that ideal for a constant `c`, so they would be "proved"
// if Singular's reduction ever scaled the goal by a constant (pseudo-division).
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mod_scaled_goal_bad1 verus_code! {
        proof fn bad(x: int) by(integer_ring)
            ensures
                x % 2 == 0, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mod_scaled_goal_bad2 verus_code! {
        proof fn bad(x: int) by(integer_ring)
            ensures
                (2 * x) % 4 == 0, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    mod_scaled_goal_bad3 verus_code! {
        proof fn bad(x: int, y: int) by(integer_ring)
            requires
                2 * x == 2 * y + 6,
            ensures
                (x - y) % 6 == 0, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

// Singular's Groebner basis computation blows up on this lemma (unbounded time and memory).
// Every hypothesis defines a variable (e.g. `p0` in the first one), so eliminating those
// variables before calling Singular proves it immediately; `rlimit(1)` (200ms) checks that.
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_rows verus_code! {
        #[verifier::rlimit(1)]
        proof fn rows(
            p0: int, p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int,
            x1: int, x2: int, x3: int, x4: int, y2: int, y3: int, y4: int, y5: int,
            z3: int, z4: int, z5: int, z6: int,
            a: int, b0: int, b1: int, b2: int, b3: int, r: int,
        ) by(integer_ring)
            requires
                p0 + x1 * r + x2 * r * r + x3 * r * r * r + x4 * r * r * r * r == b0 * a,
                p1 + y2 * r + y3 * r * r + y4 * r * r * r + y5 * r * r * r * r
                    == x1 + x2 * r + x3 * r * r + x4 * r * r * r + b1 * a,
                p2 + z3 * r + z4 * r * r + z5 * r * r * r + z6 * r * r * r * r
                    == y2 + y3 * r + y4 * r * r + y5 * r * r * r + b2 * a,
                p3 + p4 * r + p5 * r * r + p6 * r * r * r + p7 * r * r * r * r
                    == z3 + z4 * r + z5 * r * r + z6 * r * r * r + b3 * a,
            ensures
                p0 + p1 * r + p2 * r * r + p3 * r * r * r
                    + (p4 + p5 * r + p6 * r * r + p7 * r * r * r) * (r * r * r * r)
                    == a * (b0 + b1 * r + b2 * r * r + b3 * r * r * r),
        {
        }
    } => Ok(())
}

// The same lemma with every hypothesis doubled: no variable has coefficient ±1, so nothing can
// be eliminated, and Singular's Groebner basis computation blows up. It must be stopped by the
// time limit derived from the rlimit. (Over Z, the goal is not in the ideal anyway: only twice
// the goal is.)
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    time_limit verus_code! {
        #[verifier::rlimit(1)]
        proof fn rows(
            p0: int, p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int,
            x1: int, x2: int, x3: int, x4: int, y2: int, y3: int, y4: int, y5: int,
            z3: int, z4: int, z5: int, z6: int,
            a: int, b0: int, b1: int, b2: int, b3: int, r: int,
        ) by(integer_ring)
            requires
                2 * (p0 + x1 * r + x2 * r * r + x3 * r * r * r + x4 * r * r * r * r) == 2 * (b0 * a),
                2 * (p1 + y2 * r + y3 * r * r + y4 * r * r * r + y5 * r * r * r * r)
                    == 2 * (x1 + x2 * r + x3 * r * r + x4 * r * r * r + b1 * a),
                2 * (p2 + z3 * r + z4 * r * r + z5 * r * r * r + z6 * r * r * r * r)
                    == 2 * (y2 + y3 * r + y4 * r * r + y5 * r * r * r + b2 * a),
                2 * (p3 + p4 * r + p5 * r * r + p6 * r * r * r + p7 * r * r * r * r)
                    == 2 * (z3 + z4 * r + z5 * r * r + z6 * r * r * r + b3 * a),
            ensures
                p0 + p1 * r + p2 * r * r + p3 * r * r * r
                    + (p4 + p5 * r + p6 * r * r + p7 * r * r * r) * (r * r * r * r)
                    == a * (b0 + b1 * r + b2 * r * r + b3 * r * r * r),
        {
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 1);
        assert!(err.errors[0].message.contains("integer_ring: Singular did not finish within the time limit (200ms)"));
    }
}

// Carry propagation across limbs, from veri-titan's OTBN RSA proofs; elimination removes every
// hypothesis, so this is decided without Singular
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_carry_chain verus_code! {
        #[verifier::rlimit(1)]
        proof fn carry(
            B: int, p0: int, p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int,
            p8: int, p9: int, p10: int, p11: int, p12: int, p13: int, p14: int, p15: int,
            r0: int, r1: int, r2: int, r3: int, lh_r0: int, lh_r1: int, lh_r2: int, lh_r3: int,
            uh_r0: int, uh_r1: int, uh_r2: int, uh_r3: int, wacc: int, t2: int, u2: int,
        ) by(integer_ring)
            requires
                r0 == p0 + (p1 + p2) * B,
                r1 == uh_r0 + p3 + p4 + p5 + (p6 + p7 + p8 + p9) * B,
                r2 == uh_r1 + p10 + p11 + p12 + (p13 + p14) * B,
                r3 == uh_r2 + p15,
                r0 == lh_r0 + uh_r0 * B * B,
                r1 == lh_r1 + uh_r1 * B * B,
                r2 == lh_r2 + uh_r2 * B * B,
                r3 == lh_r3 + uh_r3 * B * B,
                wacc == uh_r3,
                t2 == lh_r0 + lh_r1 * B * B,
                u2 == lh_r2 + lh_r3 * B * B,
            ensures
                t2 + u2 * B * B * B * B + wacc * B * B * B * B * B * B * B * B
                    == p0 + (p1 + p2) * B + (p3 + p4 + p5) * B * B + (p6 + p7 + p8 + p9) * B * B * B
                    + (p10 + p11 + p12) * B * B * B * B + (p13 + p14) * B * B * B * B * B
                    + p15 * B * B * B * B * B * B,
        {
        }
    } => Ok(())
}

// 5-limb multiplication mod 2^255 - 19 with a symbolic radix, as in fiat-crypto
// (Singular alone does not finish within a minute on this)
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_mul_25519 verus_code! {
        #[verifier::rlimit(1)]
        proof fn mul_25519(
            A: int, B: int, Bv: int, a0: int, a1: int, a2: int, a3: int, a4: int,
            b0: int, b1: int, b2: int, b3: int, b4: int,
            c0: int, c1: int, c2: int, c3: int, c4: int,
        ) by(integer_ring)
            requires
                c0 == a0 * b0 + 19 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1),
                c1 == a0 * b1 + a1 * b0 + 19 * (a2 * b4 + a3 * b3 + a4 * b2),
                c2 == a0 * b2 + a1 * b1 + a2 * b0 + 19 * (a3 * b4 + a4 * b3),
                c3 == a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 19 * (a4 * b4),
                c4 == a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
                A == a0 + a1 * B + a2 * B * B + a3 * B * B * B + a4 * B * B * B * B,
                Bv == b0 + b1 * B + b2 * B * B + b3 * B * B * B + b4 * B * B * B * B,
                B * B * B * B * B - 19 != 0,
            ensures
                (A * Bv) % (B * B * B * B * B - 19)
                    == (c0 + c1 * B + c2 * B * B + c3 * B * B * B + c4 * B * B * B * B) % (B * B * B * B * B - 19),
        {
        }
    } => Ok(())
}

// After substituting `lsv3`, the second hypothesis becomes `w - 12289 * v - k * m`; `v` has
// coefficient 12289 there, so only `w` may be eliminated (not `v := w / 12289`)
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_non_unit_coefficient verus_code! {
        proof fn test(lsv3: int, v: int, w: int, m: int) by(integer_ring)
            requires
                (lsv3 - 3 * v * 4096) % m == 0,
                (w - (lsv3 + v)) % m == 0,
                m != 0,
            ensures
                (w - 12289 * v) % m == 0,
        {
        }
    } => Ok(())
}

// `2 * x == 2 * y` implies `x == y` for integers, but `x - y` is not in the ideal generated by
// `2 * x - 2 * y` over Z[x], so `integer_ring` must not prove it (in particular, `x` must not be
// eliminated by dividing by 2)
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_requires_unit_coefficient verus_code! {
        proof fn test(x: int, y: int) by(integer_ring)
            requires
                2 * x == 2 * y,
            ensures
                x == y, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

// Every hypothesis is eliminated, so these are decided without Singular
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_all_fails verus_code! {
        proof fn test(x: int, y: int, z: int) by(integer_ring)
            requires
                y == x + 1,
                z == y * y,
            ensures
                z == x * x + 2 * x + 1,
                z == x * x + 1, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

// Several `ensures`, some decided without Singular and some sent to the same Singular process.
// (With a constant modulus, the modulus stays in the ideal, so the query goes to Singular.)
test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_multiple_ensures verus_code! {
        proof fn test(x: int, y: int, z: int) by(integer_ring)
            requires
                (x - y) % 7 == 0,
                z == x + 1,
            ensures
                (x * x - y * y) % 7 == 0,
                z * z == x * x + 2 * x + 1,
                (x * x * x - y * y * y) % 7 == 0,
                (z * y - y * y - y) % 7 == 0,
        {
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test]
    #[cfg_attr(not(feature = "singular"), ignore)]
    eliminate_multiple_ensures_fails verus_code! {
        proof fn test(x: int, y: int, z: int) by(integer_ring)
            requires
                (x - y) % 7 == 0,
                z == x + 1,
            ensures
                (x * x - y * y) % 7 == 0,
                z * z == x * x + 2 * x + 1,
                (x * x - y) % 7 == 0, // FAILS
        {
        }
    } => Err(err) => assert_one_fails(err)
}

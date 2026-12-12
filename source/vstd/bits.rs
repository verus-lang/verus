//! Properties of bitwise operators.
use super::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use super::arithmetic::power::pow;
#[cfg(verus_keep_ghost)]
use super::arithmetic::power2::{
    pow2,
    is_pow2,
    lemma_pow2_unfold,
    lemma_pow2_adds,
    lemma_pow2_pos,
    lemma2_to64,
    lemma_pow2_strictly_increases,
};
#[cfg(verus_keep_ghost)]
use super::arithmetic::div_mod::{
    lemma_div_by_multiple,
    lemma_div_denominator,
    lemma_div_is_ordered,
    lemma_mod_breakdown,
    lemma_mod_multiples_vanish,
    lemma_remainder_lower,
};
#[cfg(verus_keep_ghost)]
use super::arithmetic::mul::{
    lemma_mul_inequality,
    lemma_mul_is_commutative,
    lemma_mul_is_associative,
};
#[cfg(verus_keep_ghost)]
use super::calc_macro::*;

/// Proof that the max value of each unsigned integer type is 2^BITS - 1.
pub proof fn lemma_unsigned_int_max_is_pow2_minus_1()
    ensures
        (u8::MAX as nat) == pow2(u8::BITS as nat) - 1,
        (u16::MAX as nat) == pow2(u16::BITS as nat) - 1,
        (u32::MAX as nat) == pow2(u32::BITS as nat) - 1,
        (u64::MAX as nat) == pow2(u64::BITS as nat) - 1,
        (u128::MAX as nat) == pow2(u128::BITS as nat) - 1,
{
    assert(0x100 == pow2(8)) by (compute);
    assert(0x1_0000 == pow2(16)) by (compute);
    assert(0x1_0000_0000 == pow2(32)) by (compute);
    assert(0x1_0000_0000_0000_0000 == pow2(64)) by (compute);
    assert(0x1_0000_0000_0000_0000_0000_0000_0000_0000 == pow2(128)) by (compute);
}

/// The number of 1 bits in the binary representation of `n`.
pub open spec fn nat_count_ones(n: nat) -> nat
    decreases n,
{
    if n < 2 {
        n
    } else {
        n % 2 + nat_count_ones(n / 2)
    }
}

/// Proof that a number less than `2^k` has at most `k` 1 bits,
/// and it has zero 1 bits if and only if it is 0.
pub proof fn lemma_nat_count_ones_bound(n: nat, k: nat)
    requires
        n < pow2(k),
    ensures
        nat_count_ones(n) <= k,
        n == 0 <==> nat_count_ones(n) == 0,
    decreases n,
{
    if n != 0 {
        lemma2_to64();
        assert(k > 0);
        lemma_pow2_unfold(k);
        lemma_nat_count_ones_bound(n / 2, (k - 1) as nat);
    }
}

/// Proof that a positive number has at least one 1 bit.
pub proof fn lemma_nat_count_ones_pos(n: nat)
    requires
        n >= 1,
    ensures
        nat_count_ones(n) >= 1,
    decreases n,
{
    if n >= 2 {
        lemma_nat_count_ones_pos(n / 2);
    }
}

/// Proof that `n` has exactly one 1 bit if and only if `n` is a power of 2.
pub broadcast proof fn lemma_nat_count_ones_is_pow2(n: nat)
    ensures
        #![trigger nat_count_ones(n)]
        #![trigger is_pow2(n as int)]
        nat_count_ones(n) == 1 <==> is_pow2(n as int),
    decreases n,
{
    reveal(is_pow2);
    if n >= 2 {
        assert((n / 2) as int == (n as int) / 2);
        lemma_nat_count_ones_is_pow2(n / 2);
        if n % 2 == 1 {
            lemma_nat_count_ones_pos(n / 2);
        }
    }
}

} // verus!
// Proofs that casts between signed and unsigned integers preserve value modulo word size.
macro_rules! lemma_signedness_casts_preserve_mod {
    ($name_signed_to_unsigned:ident, $name_unsigned_to_signed:ident, $iN:ty, $uN:ty, $range:expr) => {
        #[cfg(verus_keep_ghost)]
        verus! {
        #[doc = "Proof that casting from "]
        #[doc = stringify!($iN)]
        #[doc = " to "]
        #[doc = stringify!($uN)]
        #[doc = " preserves value modulo 2^n."]
        pub broadcast proof fn $name_signed_to_unsigned(s: $iN)
            ensures
                #[trigger] (s as $uN) as int % $range == s as int % $range
        {
            assert(s >= 0 ==> s as $uN == s as int);
            assert(s < 0  ==> s as $uN == $range + (s as int)) by (bit_vector);
        }

        #[doc = "Proof that casting from "]
        #[doc = stringify!($uN)]
        #[doc = " to "]
        #[doc = stringify!($iN)]
        #[doc = " preserves value modulo 2^n."]
        pub broadcast proof fn $name_unsigned_to_signed(u: $uN)
            ensures
                #[trigger] (u as $iN) as int % $range == u as int % $range
        {
            assert(u < $range/2 ==> u as $iN == u as int);
            assert(u >= $range/2 ==> u as $iN == -(($range - u) as int)) by (bit_vector);
        }
        }
    };
}

lemma_signedness_casts_preserve_mod!(
    lemma_cast_i8_to_u8_preserves_mod,
    lemma_cast_u8_to_i8_preserves_mod,
    i8,
    u8,
    0x100int
);
lemma_signedness_casts_preserve_mod!(
    lemma_cast_i16_to_u16_preserves_mod,
    lemma_cast_u16_to_i16_preserves_mod,
    i16,
    u16,
    0x1_0000int
);
lemma_signedness_casts_preserve_mod!(
    lemma_cast_i32_to_u32_preserves_mod,
    lemma_cast_u32_to_i32_preserves_mod,
    i32,
    u32,
    0x1_0000_0000int
);
lemma_signedness_casts_preserve_mod!(
    lemma_cast_i64_to_u64_preserves_mod,
    lemma_cast_u64_to_i64_preserves_mod,
    i64,
    u64,
    0x1_0000_0000_0000_0000int
);

// Proofs that shift right is equivalent to division by power of 2.
macro_rules! lemma_shr_is_div {
    ($name:ident, $uN:ty) => {
        #[cfg(verus_keep_ghost)]
        verus! {
        #[doc = "Proof that for x and n of type "]
        #[doc = stringify!($uN)]
        #[doc = ", shifting x right by n is equivalent to division of x by 2^n."]
        pub broadcast proof fn $name(x: $uN, shift: $uN)
            requires
                0 <= shift < <$uN>::BITS,
            ensures
                #[trigger] (x >> shift) == x as nat / pow2(shift as nat),
            decreases shift,
        {
            // Step by 4 to reduce recursion depth (divisor 16 fits in all unsigned types).
            reveal(pow);
            if shift == 0 {
                assert(x >> 0 == x) by (bit_vector);
                assert(pow2(0) == 1) by (compute_only);
            } else if shift == 1 {
                assert(x >> 1 == x / 2) by (bit_vector);
                assert(pow2(1) == 2) by (compute_only);
            } else if shift == 2 {
                assert(x >> 2 == x / 4) by (bit_vector);
                assert(pow2(2) == 4) by (compute_only);
            } else if shift == 3 {
                assert(x >> 3 == x / 8) by (bit_vector);
                assert(pow2(3) == 8) by (compute_only);
            } else {
                assert(x >> shift == (x >> (sub(shift, 4) as $uN)) / 16) by (bit_vector)
                    requires
                        4 <= shift < <$uN>::BITS,
                ;
                calc!{ (==)
                    (x >> shift) as nat;
                        {}
                    ((x >> (sub(shift, 4) as $uN)) / 16) as nat;
                        { $name(x, (shift - 4) as $uN); }
                    (x as nat / pow2((shift - 4) as nat)) / 16;
                        {
                            lemma_pow2_pos((shift - 4) as nat);
                            lemma2_to64();
                            assert(pow2(4) == 16) by (compute_only);
                            lemma_div_denominator(x as int, pow2((shift - 4) as nat) as int, 16);
                        }
                    x as nat / (pow2((shift - 4) as nat) * pow2(4));
                        {
                            lemma_pow2_adds((shift - 4) as nat, 4);
                        }
                    x as nat / pow2(shift as nat);
                }
            }
        }
        }
    };
}

lemma_shr_is_div!(lemma_u128_shr_is_div, u128);
lemma_shr_is_div!(lemma_u64_shr_is_div, u64);
lemma_shr_is_div!(lemma_u32_shr_is_div, u32);
lemma_shr_is_div!(lemma_u16_shr_is_div, u16);
lemma_shr_is_div!(lemma_u8_shr_is_div, u8);
lemma_shr_is_div!(lemma_usize_shr_is_div, usize);

// Proofs of when a power of 2 fits in an unsigned type.
macro_rules! lemma_pow2_no_overflow {
    ($name:ident, $uN:ty) => {
        #[cfg(verus_keep_ghost)]
        verus! {
        #[doc = "Proof that 2^n does not overflow "]
        #[doc = stringify!($uN)]
        #[doc = " for an exponent n."]
        pub broadcast proof fn $name(n: nat)
            requires
                0 <= n < <$uN>::BITS,
            ensures
                0 < #[trigger] pow2(n) < <$uN>::MAX,
        {
            lemma_pow2_pos(n);
            lemma_unsigned_int_max_is_pow2_minus_1();
            lemma_pow2_unfold(<$uN>::BITS as nat);
            if n < <$uN>::BITS - 1 {
                lemma_pow2_strictly_increases(n, (<$uN>::BITS - 1) as nat);
            }
        }
        }
    };
}

lemma_pow2_no_overflow!(lemma_u128_pow2_no_overflow, u128);
lemma_pow2_no_overflow!(lemma_u64_pow2_no_overflow, u64);
lemma_pow2_no_overflow!(lemma_u32_pow2_no_overflow, u32);
lemma_pow2_no_overflow!(lemma_u16_pow2_no_overflow, u16);
lemma_pow2_no_overflow!(lemma_u8_pow2_no_overflow, u8);
lemma_pow2_no_overflow!(lemma_usize_pow2_no_overflow, usize);

// Proofs that shift left is equivalent to multiplication by power of 2.
macro_rules! lemma_shl_is_mul {
    ($name:ident, $no_overflow:ident, $uN:ty) => {
        #[cfg(verus_keep_ghost)]
        verus! {
        #[doc = "Proof that for x and n of type "]
        #[doc = stringify!($uN)]
        #[doc = ", shifting x left by n is equivalent to multiplication of x by 2^n (provided no overflow)."]
        pub broadcast proof fn $name(x: $uN, shift: $uN)
            requires
                0 <= shift < <$uN>::BITS,
                x * pow2(shift as nat) <= <$uN>::MAX,
            ensures
                #[trigger] (x << shift) == x * pow2(shift as nat),
            decreases shift,
        {
            // Step by 4 to reduce the cost of the bit_vector query, as in lemma_shr_is_div.
            $no_overflow(shift as nat);
            reveal(pow);
            if shift == 0 {
                assert(x << 0 == x) by (bit_vector);
                assert(pow2(0) == 1) by (compute_only);
                super::arithmetic::mul::lemma_mul_basics(x as int);
            } else if shift == 1 {
                assert(x << 1 == mul(x, 2)) by (bit_vector);
                assert(pow2(1) == 2) by (compute_only);
            } else if shift == 2 {
                assert(x << 2 == mul(x, 4)) by (bit_vector);
                assert(pow2(2) == 4) by (compute_only);
            } else if shift == 3 {
                assert(x << 3 == mul(x, 8)) by (bit_vector);
                assert(pow2(3) == 8) by (compute_only);
            } else {
                assert(x << shift == mul(x << ((sub(shift, 4)) as $uN), 16)) by (bit_vector)
                    requires
                        4 <= shift < <$uN>::BITS,
                ;
                assert(pow2(4) == 16) by (compute_only);
                assert((x << (sub(shift, 4) as $uN)) == x * pow2(sub(shift, 4) as nat)) by {
                    lemma_pow2_strictly_increases((shift - 4) as nat, shift as nat);
                    lemma_mul_inequality(
                        pow2((shift - 4) as nat) as int,
                        pow2(shift as nat) as int,
                        x as int,
                    );
                    lemma_mul_is_commutative(x as int, pow2((shift - 4) as nat) as int);
                    lemma_mul_is_commutative(x as int, pow2(shift as nat) as int);
                    $name(x, (shift - 4) as $uN);
                }
                calc!{ (==)
                    ((x << (sub(shift, 4) as $uN)) * 16);
                        {}
                    ((x * pow2(sub(shift, 4) as nat)) * 16);
                        {
                            lemma_mul_is_associative(x as int, pow2(sub(shift, 4) as nat) as int, 16);
                        }
                    x * ((pow2(sub(shift, 4) as nat)) * 16);
                        {
                            lemma_pow2_adds((shift - 4) as nat, 4);
                        }
                    x * pow2(shift as nat);
                }
            }
        }
        }
    };
}

lemma_shl_is_mul!(lemma_u128_shl_is_mul, lemma_u128_pow2_no_overflow, u128);
lemma_shl_is_mul!(lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow, u64);
lemma_shl_is_mul!(lemma_u32_shl_is_mul, lemma_u32_pow2_no_overflow, u32);
lemma_shl_is_mul!(lemma_u16_shl_is_mul, lemma_u16_pow2_no_overflow, u16);
lemma_shl_is_mul!(lemma_u8_shl_is_mul, lemma_u8_pow2_no_overflow, u8);
lemma_shl_is_mul!(lemma_usize_shl_is_mul, lemma_usize_pow2_no_overflow, usize);

macro_rules! lemma_mul_pow2_le_max_iff_max_shr {
    ($name:ident, $shr_is_div:ident, $uN:ty) => {
        #[cfg(verus_keep_ghost)]
        verus! {
        #[doc = "Proof that for x, n and max of type "]
        #[doc = stringify!($uN)]
        #[doc = ", multiplication of x by 2^n is less than or equal to max if and only if x is less than or equal to shifting max right by n."]
        pub proof fn $name(x: $uN, shift: $uN, max: $uN)
        requires
            0 <= shift < <$uN>::BITS,
        ensures
            x * pow2(shift as nat) <= max <==> x <= (max >> shift),
    {
        assert(max >> shift == max as nat / pow2(shift as nat)) by {
            $shr_is_div(max, shift as $uN);
        };

        lemma_pow2_pos(shift as nat);

        if x * pow2(shift as nat) <= max {
            assert(x <= (max as nat) / pow2(shift as nat)) by {
                lemma_div_is_ordered(x as int * pow2(shift as nat) as int, max as int, pow2(shift as nat) as int);
                lemma_div_by_multiple(x as int, pow2(shift as nat) as int);
            };
        }
        if x <= (max >> shift) {
            assert(x * pow2(shift as nat) <= max as nat) by {
                lemma_mul_inequality(x as int, max as int / pow2(shift as nat) as int,  pow2(shift as nat) as int);
                lemma_remainder_lower(max as int, pow2(shift as nat) as int);
                lemma_mul_is_commutative(max as int / pow2(shift as nat) as int,  pow2(shift as nat) as int);
            };
        }
    }
    }
    };
}

lemma_mul_pow2_le_max_iff_max_shr!(
    lemma_u128_mul_pow2_le_max_iff_max_shr,
    lemma_u128_shr_is_div,
    u128
);
lemma_mul_pow2_le_max_iff_max_shr!(
    lemma_u64_mul_pow2_le_max_iff_max_shr,
    lemma_u64_shr_is_div,
    u64
);
lemma_mul_pow2_le_max_iff_max_shr!(
    lemma_u32_mul_pow2_le_max_iff_max_shr,
    lemma_u32_shr_is_div,
    u32
);
lemma_mul_pow2_le_max_iff_max_shr!(
    lemma_u16_mul_pow2_le_max_iff_max_shr,
    lemma_u16_shr_is_div,
    u16
);
lemma_mul_pow2_le_max_iff_max_shr!(lemma_u8_mul_pow2_le_max_iff_max_shr, lemma_u8_shr_is_div, u8);
lemma_mul_pow2_le_max_iff_max_shr!(
    lemma_usize_mul_pow2_le_max_iff_max_shr,
    lemma_usize_shr_is_div,
    usize
);

verus! {

/// Mask with low n bits set.
pub open spec fn low_bits_mask(n: nat) -> nat {
    (pow2(n) - 1) as nat
}

/// Proof relating the n-bit mask to a function of the (n-1)-bit mask.
pub broadcast proof fn lemma_low_bits_mask_unfold(n: nat)
    requires
        n > 0,
    ensures
        #[trigger] low_bits_mask(n) == 2 * low_bits_mask((n - 1) as nat) + 1,
{
    calc! {
        (==)
        low_bits_mask(n); {}
        (pow2(n) - 1) as nat; {
            lemma_pow2_unfold(n);
        }
        (2 * pow2((n - 1) as nat) - 1) as nat; {}
        (2 * (pow2((n - 1) as nat) - 1) + 1) as nat; {
            lemma_pow2_pos((n - 1) as nat);
        }
        (2 * low_bits_mask((n - 1) as nat) + 1) as nat;
    }
}

/// Proof that low_bits_mask(n) is odd.
pub broadcast proof fn lemma_low_bits_mask_is_odd(n: nat)
    requires
        n > 0,
    ensures
        #[trigger] (low_bits_mask(n) % 2) == 1,
{
    calc! {
        (==)
        low_bits_mask(n) % 2; {
            lemma_low_bits_mask_unfold(n);
        }
        (2 * low_bits_mask((n - 1) as nat) + 1) % 2; {
            lemma_mod_multiples_vanish(low_bits_mask((n - 1) as nat) as int, 1, 2);
        }
        1nat % 2;
    }
}

/// Proof that dividing the low n bit mask by 2 gives the low n-1 bit mask.
pub broadcast proof fn lemma_low_bits_mask_div2(n: nat)
    requires
        n > 0,
    ensures
        #[trigger] (low_bits_mask(n) / 2) == low_bits_mask((n - 1) as nat),
{
    lemma_low_bits_mask_unfold(n);
}

/// Proof establishing the concrete values of all masks of bit sizes from 0 to
/// 32, and 64.
pub proof fn lemma_low_bits_mask_values()
    ensures
        low_bits_mask(0) == 0x0,
        low_bits_mask(1) == 0x1,
        low_bits_mask(2) == 0x3,
        low_bits_mask(3) == 0x7,
        low_bits_mask(4) == 0xf,
        low_bits_mask(5) == 0x1f,
        low_bits_mask(6) == 0x3f,
        low_bits_mask(7) == 0x7f,
        low_bits_mask(8) == 0xff,
        low_bits_mask(9) == 0x1ff,
        low_bits_mask(10) == 0x3ff,
        low_bits_mask(11) == 0x7ff,
        low_bits_mask(12) == 0xfff,
        low_bits_mask(13) == 0x1fff,
        low_bits_mask(14) == 0x3fff,
        low_bits_mask(15) == 0x7fff,
        low_bits_mask(16) == 0xffff,
        low_bits_mask(17) == 0x1ffff,
        low_bits_mask(18) == 0x3ffff,
        low_bits_mask(19) == 0x7ffff,
        low_bits_mask(20) == 0xfffff,
        low_bits_mask(21) == 0x1fffff,
        low_bits_mask(22) == 0x3fffff,
        low_bits_mask(23) == 0x7fffff,
        low_bits_mask(24) == 0xffffff,
        low_bits_mask(25) == 0x1ffffff,
        low_bits_mask(26) == 0x3ffffff,
        low_bits_mask(27) == 0x7ffffff,
        low_bits_mask(28) == 0xfffffff,
        low_bits_mask(29) == 0x1fffffff,
        low_bits_mask(30) == 0x3fffffff,
        low_bits_mask(31) == 0x7fffffff,
        low_bits_mask(32) == 0xffffffff,
        low_bits_mask(64) == 0xffffffffffffffff,
{
    #[verusfmt::skip]
    assert(
        low_bits_mask(0) == 0x0 &&
        low_bits_mask(1) == 0x1 &&
        low_bits_mask(2) == 0x3 &&
        low_bits_mask(3) == 0x7 &&
        low_bits_mask(4) == 0xf &&
        low_bits_mask(5) == 0x1f &&
        low_bits_mask(6) == 0x3f &&
        low_bits_mask(7) == 0x7f &&
        low_bits_mask(8) == 0xff &&
        low_bits_mask(9) == 0x1ff &&
        low_bits_mask(10) == 0x3ff &&
        low_bits_mask(11) == 0x7ff &&
        low_bits_mask(12) == 0xfff &&
        low_bits_mask(13) == 0x1fff &&
        low_bits_mask(14) == 0x3fff &&
        low_bits_mask(15) == 0x7fff &&
        low_bits_mask(16) == 0xffff &&
        low_bits_mask(17) == 0x1ffff &&
        low_bits_mask(18) == 0x3ffff &&
        low_bits_mask(19) == 0x7ffff &&
        low_bits_mask(20) == 0xfffff &&
        low_bits_mask(21) == 0x1fffff &&
        low_bits_mask(22) == 0x3fffff &&
        low_bits_mask(23) == 0x7fffff &&
        low_bits_mask(24) == 0xffffff &&
        low_bits_mask(25) == 0x1ffffff &&
        low_bits_mask(26) == 0x3ffffff &&
        low_bits_mask(27) == 0x7ffffff &&
        low_bits_mask(28) == 0xfffffff &&
        low_bits_mask(29) == 0x1fffffff &&
        low_bits_mask(30) == 0x3fffffff &&
        low_bits_mask(31) == 0x7fffffff &&
        low_bits_mask(32) == 0xffffffff &&
        low_bits_mask(64) == 0xffffffffffffffff
    ) by (compute_only);
}

} // verus!
// Proofs that and with mask is equivalent to modulo with power of two.
macro_rules! lemma_low_bits_mask_is_mod {
    ($name:ident, $and_split_low_bit:ident, $no_overflow:ident, $uN:ty) => {
        #[cfg(verus_keep_ghost)]
        verus! {
        #[doc = "Proof that for natural n and x of type "]
        #[doc = stringify!($uN)]
        #[doc = ", and with the low n-bit mask is equivalent to modulo 2^n."]
        pub broadcast proof fn $name(x: $uN, n: nat)
            requires
                n < <$uN>::BITS,
            ensures
                #[trigger] (x & (low_bits_mask(n) as $uN)) == x % (pow2(n) as $uN),
            decreases n,
        {
            // Bounds.
            $no_overflow(n);
            lemma_pow2_pos(n);

            // Inductive proof.
            if n == 0 {
                assert(low_bits_mask(0) == 0) by (compute_only);
                assert(x & 0 == 0) by (bit_vector);
                assert(pow2(0) == 1) by (compute_only);
                assert(x % 1 == 0);
            } else {
                lemma_pow2_unfold(n);
                assert((x % 2) == ((x % 2) & 1)) by (bit_vector);
                calc!{ (==)
                    x % (pow2(n) as $uN);
                        {}
                    x % ((2 * pow2((n-1) as nat)) as $uN);
                        {
                            lemma_pow2_pos((n-1) as nat);
                            lemma_mod_breakdown(x as int, 2, pow2((n-1) as nat) as int);
                        }
                    add(mul(2, (x / 2) % (pow2((n-1) as nat) as $uN)), x % 2);
                        {
                            $name(x/2, (n-1) as nat);
                        }
                    add(mul(2, (x / 2) & (low_bits_mask((n-1) as nat) as $uN)), x % 2);
                        {
                            lemma_low_bits_mask_div2(n);
                        }
                    add(mul(2, (x / 2) & (low_bits_mask(n) as $uN / 2)), x % 2);
                        {
                            lemma_low_bits_mask_is_odd(n);
                        }
                    add(mul(2, (x / 2) & (low_bits_mask(n) as $uN / 2)), (x % 2) & ((low_bits_mask(n) as $uN) % 2));
                        {
                            $and_split_low_bit(x as $uN, low_bits_mask(n) as $uN);
                        }
                    x & (low_bits_mask(n) as $uN);
                }
            }
        }

        // Helper lemma breaking a bitwise-and operation into the low bit and the rest.
        proof fn $and_split_low_bit(x: $uN, m: $uN)
            by (bit_vector)
            ensures
                x & m == add(mul(((x / 2) & (m / 2)), 2), (x % 2) & (m % 2)),
        {
        }
        }
    };
}

lemma_low_bits_mask_is_mod!(
    lemma_u128_low_bits_mask_is_mod,
    lemma_u128_and_split_low_bit,
    lemma_u128_pow2_no_overflow,
    u128
);
lemma_low_bits_mask_is_mod!(
    lemma_u64_low_bits_mask_is_mod,
    lemma_u64_and_split_low_bit,
    lemma_u64_pow2_no_overflow,
    u64
);
lemma_low_bits_mask_is_mod!(
    lemma_u32_low_bits_mask_is_mod,
    lemma_u32_and_split_low_bit,
    lemma_u32_pow2_no_overflow,
    u32
);
lemma_low_bits_mask_is_mod!(
    lemma_u16_low_bits_mask_is_mod,
    lemma_u16_and_split_low_bit,
    lemma_u16_pow2_no_overflow,
    u16
);
lemma_low_bits_mask_is_mod!(
    lemma_u8_low_bits_mask_is_mod,
    lemma_u8_and_split_low_bit,
    lemma_u8_pow2_no_overflow,
    u8
);
lemma_low_bits_mask_is_mod!(
    lemma_usize_low_bits_mask_is_mod,
    lemma_usize_and_split_low_bit,
    lemma_usize_pow2_no_overflow,
    usize
);

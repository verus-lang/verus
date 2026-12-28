//! Properties of floating point values.
use super::prelude::*;

verus! {

pub trait FloatBitsProperties: Sized {
    type Bits;

    spec fn to_bits_spec(&self) -> Self::Bits;

    // All bits except sign bit
    spec fn to_bits_abs_spec(&self) -> Self::Bits;

    // Sign bit is true (may apply to zero, subnormal, normal, infinite, NaN)
    spec fn is_sign_negative_spec(&self) -> bool;

    // Sign bit is false (may apply to zero, subnormal, normal, infinite, NaN)
    spec fn is_sign_positive_spec(&self) -> bool;

    // Zero, subnormal, or normal (not infinite, not NaN)
    spec fn is_finite_spec(&self) -> bool;

    // Positive or negative infinity (not zero, not subnormal, not normal, not NaN)
    spec fn is_infinite_spec(&self) -> bool;

    // A NaN value (not zero, not subnormal, not normal, not infinity)
    spec fn is_nan_spec(&self) -> bool;

    // Pure-integer IEEE-754 equality (+0.0 == -0.0; NaN is unequal to all values)
    spec fn eq_bits_spec(&self, other: Self) -> bool;

    // Pure-integer IEEE-754 inequality (negation of `eq_bits_spec`; NaN != NaN is true)
    spec fn ne_bits_spec(&self, other: Self) -> bool;

    // Pure-integer IEEE-754 strict less-than
    spec fn lt_bits_spec(&self, other: Self) -> bool;

    // Pure-integer IEEE-754 less-than-or-equal
    spec fn le_bits_spec(&self, other: Self) -> bool;

    // Pure-integer IEEE-754 strict greater-than
    spec fn gt_bits_spec(&self, other: Self) -> bool;

    // Pure-integer IEEE-754 greater-than-or-equal
    spec fn ge_bits_spec(&self, other: Self) -> bool;
}

impl FloatBitsProperties for f32 {
    type Bits = u32;

    open spec fn to_bits_spec(&self) -> u32 {
        f32_to_bits(*self)
    }

    open spec fn to_bits_abs_spec(&self) -> u32 {
        let bits = self.to_bits_spec();
        if bits >= 0x8000_0000 {
            (bits - 0x8000_0000) as u32
        } else {
            bits
        }
    }

    // Sign bit is true (may apply to zero, subnormal, normal, infinite, NaN)
    open spec fn is_sign_negative_spec(&self) -> bool {
        self.to_bits_spec() >= 0x8000_0000
    }

    open spec fn is_sign_positive_spec(&self) -> bool {
        !self.is_sign_negative_spec()
    }

    open spec fn is_finite_spec(&self) -> bool {
        self.to_bits_abs_spec() < 0x7f80_0000
    }

    open spec fn is_infinite_spec(&self) -> bool {
        self.to_bits_abs_spec() == 0x7f80_0000
    }

    open spec fn is_nan_spec(&self) -> bool {
        self.to_bits_abs_spec() > 0x7f80_0000
    }

    open spec fn eq_bits_spec(&self, other: f32) -> bool {
        let a: int = if self.is_sign_negative_spec() {
            -(self.to_bits_abs_spec() as int)
        } else {
            self.to_bits_abs_spec() as int
        };
        let b: int = if other.is_sign_negative_spec() {
            -(other.to_bits_abs_spec() as int)
        } else {
            other.to_bits_abs_spec() as int
        };
        !self.is_nan_spec() && !other.is_nan_spec() && a == b
    }

    open spec fn ne_bits_spec(&self, other: f32) -> bool {
        !self.eq_bits_spec(other)
    }

    open spec fn lt_bits_spec(&self, other: f32) -> bool {
        let a: int = if self.is_sign_negative_spec() {
            -(self.to_bits_abs_spec() as int)
        } else {
            self.to_bits_abs_spec() as int
        };
        let b: int = if other.is_sign_negative_spec() {
            -(other.to_bits_abs_spec() as int)
        } else {
            other.to_bits_abs_spec() as int
        };
        !self.is_nan_spec() && !other.is_nan_spec() && a < b
    }

    open spec fn le_bits_spec(&self, other: f32) -> bool {
        self.lt_bits_spec(other) || self.eq_bits_spec(other)
    }

    open spec fn gt_bits_spec(&self, other: f32) -> bool {
        other.lt_bits_spec(*self)
    }

    open spec fn ge_bits_spec(&self, other: f32) -> bool {
        other.le_bits_spec(*self)
    }
}

impl FloatBitsProperties for f64 {
    type Bits = u64;

    open spec fn to_bits_spec(&self) -> u64 {
        f64_to_bits(*self)
    }

    open spec fn to_bits_abs_spec(&self) -> u64 {
        let bits = self.to_bits_spec();
        if bits >= 0x8000_0000_0000_0000 {
            (bits - 0x8000_0000_0000_0000) as u64
        } else {
            bits
        }
    }

    // Sign bit is true (may apply to zero, subnormal, normal, infinite, NaN)
    open spec fn is_sign_negative_spec(&self) -> bool {
        self.to_bits_spec() >= 0x8000_0000_0000_0000
    }

    open spec fn is_sign_positive_spec(&self) -> bool {
        !self.is_sign_negative_spec()
    }

    open spec fn is_finite_spec(&self) -> bool {
        self.to_bits_abs_spec() < 0x7ff0_0000_0000_0000
    }

    open spec fn is_infinite_spec(&self) -> bool {
        self.to_bits_abs_spec() == 0x7ff0_0000_0000_0000
    }

    open spec fn is_nan_spec(&self) -> bool {
        self.to_bits_abs_spec() > 0x7ff0_0000_0000_0000
    }

    open spec fn eq_bits_spec(&self, other: f64) -> bool {
        let a: int = if self.is_sign_negative_spec() {
            -(self.to_bits_abs_spec() as int)
        } else {
            self.to_bits_abs_spec() as int
        };
        let b: int = if other.is_sign_negative_spec() {
            -(other.to_bits_abs_spec() as int)
        } else {
            other.to_bits_abs_spec() as int
        };
        !self.is_nan_spec() && !other.is_nan_spec() && a == b
    }

    open spec fn ne_bits_spec(&self, other: f64) -> bool {
        !self.eq_bits_spec(other)
    }

    open spec fn lt_bits_spec(&self, other: f64) -> bool {
        let a: int = if self.is_sign_negative_spec() {
            -(self.to_bits_abs_spec() as int)
        } else {
            self.to_bits_abs_spec() as int
        };
        let b: int = if other.is_sign_negative_spec() {
            -(other.to_bits_abs_spec() as int)
        } else {
            other.to_bits_abs_spec() as int
        };
        !self.is_nan_spec() && !other.is_nan_spec() && a < b
    }

    open spec fn le_bits_spec(&self, other: f64) -> bool {
        self.lt_bits_spec(other) || self.eq_bits_spec(other)
    }

    open spec fn gt_bits_spec(&self, other: f64) -> bool {
        other.lt_bits_spec(*self)
    }

    open spec fn ge_bits_spec(&self, other: f64) -> bool {
        other.le_bits_spec(*self)
    }
}

pub assume_specification[ <f32 as Clone>::clone ](f: &f32) -> (res: f32)
    ensures
        res == f,
;

pub assume_specification[ <f64 as Clone>::clone ](f: &f64) -> (res: f64)
    ensures
        res == f,
;

// f32 constants
pub assume_specification[ f32::INFINITY ] -> f32
    returns
        spec_literal_decimal::<f32>("inf"),
;

pub assume_specification[ f32::NEG_INFINITY ] -> f32
    returns
        spec_literal_decimal::<f32>("-inf"),
;

pub assume_specification[ f32::MAX ] -> f32
    returns
        spec_literal_decimal::<f32>("3.40282347e+38"),
;

pub assume_specification[ f32::MIN ] -> f32
    returns
        spec_literal_decimal::<f32>("-3.40282347e+38"),
;

pub assume_specification[ f32::MIN_POSITIVE ] -> f32
    returns
        spec_literal_decimal::<f32>("1.17549435e-38"),
;

pub assume_specification[ f32::EPSILON ] -> f32
    returns
        spec_literal_decimal::<f32>("1.19209290e-07"),
;

// Rust does not guarantee a specific NaN sign or payload (RFC 3514),
// so `f32::NAN` is specified only as an exec constant satisfying `is_nan_spec()`.
pub assume_specification[ f32::NAN ] -> (res: f32)
    ensures
        res.is_nan_spec(),
;

// f64 constants
pub assume_specification[ f64::INFINITY ] -> f64
    returns
        spec_literal_decimal::<f64>("inf"),
;

pub assume_specification[ f64::NEG_INFINITY ] -> f64
    returns
        spec_literal_decimal::<f64>("-inf"),
;

pub assume_specification[ f64::MAX ] -> f64
    returns
        spec_literal_decimal::<f64>("1.7976931348623157e+308"),
;

pub assume_specification[ f64::MIN ] -> f64
    returns
        spec_literal_decimal::<f64>("-1.7976931348623157e+308"),
;

pub assume_specification[ f64::MIN_POSITIVE ] -> f64
    returns
        spec_literal_decimal::<f64>("2.2250738585072014e-308"),
;

pub assume_specification[ f64::EPSILON ] -> f64
    returns
        spec_literal_decimal::<f64>("2.2204460492503131e-16"),
;

// Rust does not guarantee a specific NaN sign or payload (RFC 3514),
// so `f64::NAN` is specified only as an exec constant satisfying `is_nan_spec()`.
pub assume_specification[ f64::NAN ] -> (res: f64)
    ensures
        res.is_nan_spec(),
;

// f32 bit-inspection and conversion methods
#[verifier::allow_in_spec]
pub assume_specification[ f32::is_finite ](f: f32) -> bool
    returns
        f.is_finite_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f32::is_infinite ](f: f32) -> bool
    returns
        f.is_infinite_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f32::is_nan ](f: f32) -> bool
    returns
        f.is_nan_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f32::is_sign_negative ](f: f32) -> bool
    returns
        f.is_sign_negative_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f32::is_sign_positive ](f: f32) -> bool
    returns
        f.is_sign_positive_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f32::to_bits ](f: f32) -> u32
    returns
        f.to_bits_spec(),
    opens_invariants none
    no_unwind
;

pub assume_specification[ f32::from_bits ](v: u32) -> (res: f32)
    ensures
        res.to_bits_spec() == v,
    opens_invariants none
    no_unwind
;

pub assume_specification[ f32::abs ](f: f32) -> (res: f32)
    ensures
        res.to_bits_spec() == f.to_bits_abs_spec(),
    opens_invariants none
    no_unwind
;

// f64 bit-inspection and conversion methods
#[verifier::allow_in_spec]
pub assume_specification[ f64::is_finite ](f: f64) -> bool
    returns
        f.is_finite_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f64::is_infinite ](f: f64) -> bool
    returns
        f.is_infinite_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f64::is_nan ](f: f64) -> bool
    returns
        f.is_nan_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f64::is_sign_negative ](f: f64) -> bool
    returns
        f.is_sign_negative_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f64::is_sign_positive ](f: f64) -> bool
    returns
        f.is_sign_positive_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::allow_in_spec]
pub assume_specification[ f64::to_bits ](f: f64) -> u64
    returns
        f.to_bits_spec(),
    opens_invariants none
    no_unwind
;

pub assume_specification[ f64::from_bits ](v: u64) -> (res: f64)
    ensures
        res.to_bits_spec() == v,
    opens_invariants none
    no_unwind
;

pub assume_specification[ f64::abs ](f: f64) -> (res: f64)
    ensures
        res.to_bits_spec() == f.to_bits_abs_spec(),
    opens_invariants none
    no_unwind
;

#[verifier::external_trait_specification]
pub trait ExIeeeFloatCast<To> {
    type ExternalTraitSpecificationFor: IeeeFloatCast<To>;
}

// deterministic IEEE cast
#[verifier::inline]
pub open spec fn ieee_float_cast<From: Copy + IeeeFloatCast<To>, To>(from: From) -> To {
    from.ieee_cast()
}

// (possibly) non-deterministic Rust cast
pub uninterp spec fn float_cast_spec<From, To>(from: From, to: To) -> bool;

// Used only for internal Verus translation of "as" operator;
// this is not meant to be called directly by user code,
// and it is not actually compiled to executable code
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
#[verifier::external_body]
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::vstd::float::float_cast")]
#[verifier::when_used_as_spec(ieee_float_cast)]
pub fn float_cast<From: Copy + IeeeFloatCast<To>, To>(from: From) -> (to: To)
    ensures
        float_cast_spec(from, to),
    opens_invariants none
    no_unwind
{
    unimplemented!{}
}

} // verus!

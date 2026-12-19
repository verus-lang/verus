// Deliberately wrong specifications. vstd_spec_check.py fails unless SpecCheck refutes each of
// them in every mode it runs, which shows that the harnesses check what they claim to.
#![allow(unused_imports)]
use verus_spec_check::*;
use vstd::prelude::*;

verus! {

// wrong when `x + y` overflows
#[vcheck(mode = "proptest")]
pub assume_specification[u8::checked_add](x: u8, y: u8) -> (r: Option<u8>)
    ensures
        r.is_some(),
;

// wrong when `y > x`, where the result saturates at 0
#[vcheck(mode = "proptest")]
pub assume_specification[u32::saturating_sub](x: u32, y: u32) -> (r: u32)
    ensures
        r == x - y,
;

} // verus!

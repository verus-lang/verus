#[cfg(feature = "alloc")]
pub mod alloc;

pub mod array;
#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub mod atomic;
#[cfg(not(verus_verify_core))]
pub mod bits;
pub mod borrow;
#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub mod char;
pub mod clone;
pub mod cmp;
pub mod control_flow;
pub mod convert;
pub mod core;
pub mod default;
pub mod fmt;
pub mod iter;
pub mod manually_drop;
pub mod maybe_uninit;
pub mod ops;
pub mod pin;
#[cfg(not(verus_verify_core))] // verified in rustlib
pub mod ptr;

#[cfg(feature = "std")]
pub mod process;

#[cfg(feature = "alloc")]
pub mod btree;
#[cfg(all(feature = "alloc", feature = "std"))]
pub mod hash;

pub mod num;
pub mod option;
pub mod range;
pub mod result;

pub mod slice;
#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub mod task;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub mod vec;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub mod vecdeque;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub mod smart_ptrs;

#[cfg(not(verus_verify_core))] // partly verified in rustlib: only `get`
pub mod nonzero;

// This struct is a hack that exists purely to create
// a rustdoc page dedicated to 'assume_specification' specs
pub struct VstdSpecsForRustStdLib;

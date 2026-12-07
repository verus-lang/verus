//! Tools and reasoning principles for [raw pointers](https://doc.rust-lang.org/std/primitive.pointer.html).
//! The tools here are meant to address "real Rust pointers, including all their subtleties on the Rust Abstract Machine,
//! to the largest extent that is reasonable."
//!
//! For a gentler introduction to some of the concepts here, see [`PPtr`](crate::simple_pptr), which uses a much-simplified pointer model.
//!
//! ### Pointer model
//!
//! A pointer consists of an address (`ptr.addr()` or `ptr as usize`), a provenance `ptr@.provenance`,
//! and metadata `ptr@.metadata` (which is trivial except for pointers to non-sized types).
//! Note that in spec code, pointer equality requires *all 3* to be equal, whereas runtime equality (eq)
//! only compares addresses and metadata.
//!
//! `*mut T` vs. `*const T` do not have any semantic difference and Verus treats them as the same;
//! they can be seamlessly cast to and fro.
mod abstract_bytes;
mod points_to_collections;
mod points_to_model;
mod points_to_ops;
mod points_to_structs;
mod ptr_model;
mod ptr_specs;
mod ptr_verified_specs;

pub use abstract_bytes::*;
pub use points_to_collections::*;
pub use points_to_model::*;
pub use points_to_ops::*;
pub use points_to_structs::*;
pub use ptr_model::*;
pub use ptr_specs::*;
pub use ptr_verified_specs::*;

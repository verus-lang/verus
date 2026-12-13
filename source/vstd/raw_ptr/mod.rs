//! Tools and reasoning principles for [raw pointers](https://doc.rust-lang.org/std/primitive.pointer.html).
//! The tools here are meant to address "real Rust pointers, including all their subtleties on the Rust Abstract Machine,
//! to the largest extent that is reasonable."
//!
//! For a gentler introduction to some of the concepts here, see [`PPtr`](crate::simple_pptr), which uses a much-simplified pointer model.
//!
//! ### Pointer model
//!
//! A pointer's model consists of an address (`ptr.addr()` or `ptr as usize`), a provenance `ptr@.provenance`,
//! metadata `ptr@.metadata` (which is trivial except for pointers to non-sized types),
//! and a flag `ptr@.is_real`.
//! Note that in spec code, pointer equality requires *all 4* to be equal, whereas runtime equality (eq)
//! only compares addresses and metadata.
//!
//! `is_real` marks a pointer to the real address space,
//! as opposed to the pointer of a tracked reference to a made-up value.
//! Executable operations that make pointers make real ones,
//! and operations that derive a pointer from another (casts, offsets) keep the flag.
//!
//! `*mut T` vs. `*const T` do not have any semantic difference and Verus treats them as the same;
//! they can be seamlessly cast to and fro.
//!
//! ### Permissions
//!
//! Accessing memory through a raw pointer requires a tracked permission for that memory.
//! Memory holds [`AbstractByte`]s: each is uninitialized, or initialized with an optional provenance.
//! Each permission gives access to some memory and tracks what that memory holds:
//!
//! - [`PointsToByte`]: permission for one byte at a `*mut u8` pointer.
//! - [`PointsToUntyped`]: permission for a contiguous range of bytes at a `*mut [u8]` pointer.
//! - [`PointsTo<T>`](PointsTo): permission for the bytes and possibly-valid value of type `T` at a `*mut T` pointer aligned to `T`.
//! - [`PointsToUnaligned<T>`](PointsToUnaligned): like `PointsTo<T>`, but does not require alignment to `T`.
//! - [`SeqPointsTo<T, PointsTo<T>>`](SeqPointsTo): `PointsTo<T>` permissions for a contiguous sequence of values of type `T`,
//!   starting at an aligned `*mut T` pointer.
//!   Unlike a `PointsTo<[T]>`, whose value is the whole slice, each element can be valid or empty on its own.
//! - [`PointsToRaw`]: an arbitrary (not necessarily contiguous) set of addresses in one allocation,
//!   with that allocation's provenance and the abstract byte at each address.
//! - `Tracked(r): Tracked<&T>`: shared, read-only permission for a valid value of type `T`
//!   at the pointer `shared_ref_ptr(shadow_data(r))`.
//! - `Tracked(r): Tracked<&mut T>`: unique permission to read and write a valid value of type `T`
//!   at the pointer `mut_ref_ptr(r)`.
//!
//! Well-formedness is an explicit `wf()` on each `PointsTo` permission, not a type invariant.
//! Every well-formed permission is for a real pointer.
// Trusted files (the pointer model, the permission structs and their axioms):
// `ptr_model`, `ptr_specs`, `abstract_bytes`, `points_to_model` and `points_to_structs`.
// Trusted functions are stated over a permission's parts (`PointsToUntyped`, `TypedValue<T>`),
// related by the trusted spec fns `pt_parts_wf*`.
//
// Verified files: `points_to_ops`, `ptr_verified_specs` and `points_to_collections`.
// They use the permission structs only through the trusted files' accessors and field primitives,
// and nothing in the trusted files depends on them.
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

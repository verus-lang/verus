//! Bridge between vstd and [verus-spec-check](https://github.com/verus-lang/verus-spec-check),
//! for vstd's own Verus SpecCheck tests. See `source/vstd_spec_check/README.md`.
//!
//! With the `spec-check` feature, `verus!` hands each labeled item list in vstd to
//! [`vcheck_preprocess!`], the engine's preprocessing pass, instead of stripping the labels.
//! Only `source/vstd_spec_check/test`, which builds these sources with the verus-spec-check
//! dependencies, defines that feature.
//!
//! The generated harnesses refer to `::verus_spec_check_vstd_ext`, which a standalone
//! verus-spec-check project depends on. That crate re-exports the published vstd's
//! `contrib::exec_spec`, whose types and traits are distinct from this vstd's, so
//! `vstd_spec_check` points those paths here instead. The exception is the tracked-permission
//! support (`resource` and `exec_mem_contents_from_option`), which the harnesses take from the
//! real crate (a dependency of `source/vstd_spec_check/test`). Its guards are generic over the handle and are handed
//! vstd's own constructors, so they only see the published vstd's `ExecMemContents`.
#![allow(unused_imports)]

pub use super::exec_spec::*;

/// Permission contracts are evaluated on the published vstd's `ExecMemContents` (the type
/// `resource` works with), through that vstd's `ExecSpecMemContents` trait.
pub use verus_spec_check_vstd_ext::ExecSpecMemContents as _;

pub use vstd_spec_check::{
    vcheck_preprocess, verus_spec_check_unverified, verus_spec_check_verified,
};

# Plan: `rustc_nonnull_optimization_guaranteed` (PR 11)

Replaces the workaround in `source/rust_verify/src/attributes.rs`
(`"rustc_nonnull_optimization_guaranteed"` in `RUSTC_ATTRS_OK_TO_IGNORE`, marked `TODO: support this`).
Goal: allow the attribute only in specific circumstances,
the ones rustlib needs.
Toolchain: Rust 1.100 only (branch `verify-rustlib-update-1.100.0`).
To-do entry: `MERGE_TODO.md`, Verus side, item 6.

## Where rustlib uses it

In `verified-1.100.0`, all on `#[repr(transparent)]` structs with one non-ZST field:
- `core/src/ptr/non_null.rs`: `NonNull<T>`
- `core/src/num/nonzero.rs`: `NonZero<T>` (field `T::NonZeroInner`; has a `// TODO: actually support this attribute` comment)
- `std/src/os/fd/owned.rs`: `BorrowedFd`, `OwnedFd`
- `std/src/os/solid/io.rs`: two handle types
- `std/src/os/windows/io/socket.rs`: two socket types

Only the two core ones matter: rustlib verifies only core and alloc, and the `std/src/os/` files aren't in `verus!`.

## Step 0 findings (done, 2026-12-04)

Tested with the built `source/target-verus/release/verus` (test files in the scratchpad, not kept).

1. **The allow-list entry is dead code in 1.100.**
   rustc 1.100 parses the attribute into `AttributeKind::RustcNonnullOptimizationGuaranteed`,
   so it reaches Verus as `Attribute::Parsed`.
   `RUSTC_ATTRS_OK_TO_IGNORE` is consulted only for `Attribute::Unparsed` (`attr_to_tree`).
2. **Parsed `rustc_*` attributes skip Verus's check entirely.**
   `attr_is_unsupported` lists every `Rustc*` `AttributeKind` as safe,
   under the comment "rustc attrs are checked separately",
   but the separate check (`attr_to_tree` → `Attr::UnsupportedRustcAttr`) only sees unparsed attributes.
   Evidence: with no flags, Verus accepts
   - `#[rustc_nonnull_optimization_guaranteed]` on a plain `struct Misuse { x: u32 }` (no `repr(transparent)`, no niche), and
   - `#[rustc_nounwind]` on a function, though it is on the "require additional consideration" list and not in `RUSTC_ATTRS_OK_TO_IGNORE`.
3. **`rustc_layout_scalar_valid_range_start` / `_end` no longer exist in rustc 1.100**
   ("cannot find attribute"), and rustlib's `verified-1.100.0` doesn't use them, so they need no handling.
4. Verus already enables `#![feature(rustc_attrs)]`, so tests must not enable it again (`duplicate_features` error).

Open: is any `rustc_*` attribute still unparsed in 1.100?
If not, the unparsed path, `RUSTC_ATTRS_OK_TO_IGNORE` and `Attr::UnsupportedRustcAttr` only matter for attributes rustc itself would reject.

## Upstream status (checked 2026-12-04)

- `main` (Rust 1.100.1) has the same gap: the same "rustc attrs are checked separately" arm,
  with `RustcNounwind` and `RustcNonnullOptimizationGuaranteed` listed as safe.
  Probably since the Rust 1.100 upgrade (#3470), when rustc started parsing these attributes (unconfirmed).
- Not reported: no issue or PR mentions it.
  Closest: #3184 (unsafe attributes accepted without a check), closed by #3379 (2026-11-16),
  which covers Rust's unsafe attributes (`no_mangle`, `link_section`, ...) but not internal `rustc_*` ones;
  and #3381 (the `assume_unsupported_attributes` escape hatch).
- Soundness: **unsound** (found 2026-12-04, with the built binary; separate from PR 11).
  - `#[rustc_allocator]` on an exec fn (no feature flag needed; passes `--no-cheating`):
    LLVM treats the call as a removable allocation,
    so at `-C opt-level=3` a call whose result is unused is deleted with its side effects,
    which Verus proved happen.
    Example: `fn my_alloc(c: &mut u32) -> *mut u8 ensures *final(c) == *old(c) + 1`,
    then `runtime_assert(c == 1)` after an unused call verifies but fails at run time.
    `rustc_deallocator`, `rustc_reallocator` and `rustc_allocator_zeroed` probably behave the same (untested).
  - `#[rustc_intrinsic]` (needs `#![feature(intrinsics)]`, which Verus accepts even with `--no-cheating`):
    rustc compiles calls to the built-in intrinsic, but Verus verifies the fallback body.
  - Harmless: `rustc_nounwind` (rustc 1.100 aborts instead of unwinding),
    `rustc_inherit_overflow_checks` (Verus still checks overflow),
    `rustc_coinductive` and `rustc_specialization_trait` (Verus's trait-conflict check rejects the impls they'd allow).
    `rustc_reservation_impl` and `rustc_unsafe_specialization_marker` no longer exist in rustc 1.100.

## Design

PR 11 covers only this attribute.
The general gap (other parsed `rustc_*` attributes) is handled separately (see "Upstream status").

1. **Check it where the item and crate are known.**
   `forbid_unsafe_attributes` (`attributes.rs`) already runs on every Verus-aware item
   (`rust_to_vir.rs`, `crate_items` loop), with `ctxt` and the item's `OwnerId`.
   There, handle `Attribute::Parsed(AttributeKind::RustcNonnullOptimizationGuaranteed)` before the `attr_is_unsupported` call,
   and take `RustcNonnullOptimizationGuaranteed` out of `attr_is_unsupported`'s "safe" arm
   (so it's reported if the special case is ever bypassed).
2. **Allow it only on core's `NonNull` and `NonZero`.** Both must hold:
   - the crate is the real core: `ctxt.crate_name == CrateId::Core`
     (identified by its `sized` lang item, as in #3574 and PR 7b; `--is-core` alone isn't enough), and
   - the item is one of the two types, identified by the marker each already carries in core 1.100:
     `NonNull` by its lang item (`#[lang = "non_null"]`; upstream 1.100 has no `NonNull` diagnostic item),
     `NonZero` by its diagnostic item (`#[rustc_diagnostic_item = "NonZero"]`).
     Lang items and diagnostic items are unique in the crate graph, so this pins the exact types.
   Otherwise the usual "Verus does not currently support the attribute" error,
   with a note saying where it is allowed.
   A "any `repr(transparent)` struct in core" rule was rejected:
   core has many transparent types where the promise would be false (`Wrapping`, `Saturating`, `ManuallyDrop`, ...).
   std's uses (`std/src/os/`) are not covered: rustlib verifies only core and alloc,
   those files aren't in `verus!`, and `CrateId` has no `Std`.
3. **Why gate it.**
   The attribute promises that `Option<Self>` is the same size as `Self`, with `None` stored as 0 or null.
   A spec that assumes this promise should be able to rely on it,
   so the attribute is allowed only where the promise is true: core's `NonNull` and `NonZero`.
4. **Tests** (`rust_verify_test`, new or in an existing attributes test file):
   - rejected in an ordinary crate, on a `repr(transparent)` struct;
   - rejected with `--is-core` in a phony core crate
     (like `shadowed_names.rs`'s `extern_crate_self_as_core_is_core_phony`).
   The accepted case needs the real core, so the rustlib core build covers it.
5. **Cleanup:** remove the `RUSTC_ATTRS_OK_TO_IGNORE` entry and its TODO,
   and rustlib's `TODO: actually support this attribute` in `nonzero.rs`.
   Rebuild vstd, rustlib core and alloc.

## Decisions

- Allowed only in `CrateId::Core`, and only on `NonNull` and `NonZero` (decided 2026-12-04).
- Code changes wait until the user says to start.

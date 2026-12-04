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
2. **Parsed `rustc_*` attributes skip Verus's check entirely,**
   so today Verus accepts `#[rustc_nonnull_optimization_guaranteed]` on any struct.
   This general gap, and the soundness bugs it causes, are written up in `RUSTC_ATTRS_SOUNDNESS.md`.
3. **`rustc_layout_scalar_valid_range_start` / `_end` no longer exist in rustc 1.100**
   ("cannot find attribute"), and rustlib's `verified-1.100.0` doesn't use them, so they need no handling.
4. Verus already enables `#![feature(rustc_attrs)]`, so tests must not enable it again (`duplicate_features` error).

## Design

PR 11 covers only this attribute.
The general gap (other parsed `rustc_*` attributes) is handled separately (see `RUSTC_ATTRS_SOUNDNESS.md`).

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
   The attribute promises that a value of `Self` is never 0 (or null),
   so `Option<Self>` can store `None` as 0 and be the same size as `Self`.
   A spec that assumes this promise should be able to rely on it,
   so the attribute is allowed only where the promise is true: core's `NonNull` and `NonZero`.
4. **Tests** (`rust_verify_test/tests/unsafe.rs`, next to the `no_mangle` tests):
   rejected in an ordinary crate, on a `repr(transparent)` struct.
   No phony-core (`--is-core`) test:
   its struct is checked only if it's Verus-aware, which needs the whole vstd in the test (as in `core_special_setup.rs`),
   and the crate check is the same `CrateId::Core` test PR 7b already covers with a phony-core test.
   The accepted case needs the real core, so the rustlib core build covers it.
5. **Cleanup:** remove the `RUSTC_ATTRS_OK_TO_IGNORE` entry and its TODO,
   and rustlib's `TODO: actually support this attribute` in `nonzero.rs`.
   Rebuild vstd, rustlib core and alloc.

## Decisions

- Allowed only in `CrateId::Core`, and only on `NonNull` and `NonZero` (decided 2026-12-04).

## Status

- Implemented on `verify-rustlib-update-1.100.0` (2026-12-04);
  next: copy onto a PR branch from `main` and run the Verus tests there.

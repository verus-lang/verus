# Soundness gap: parsed `rustc_*` attributes skip Verus's check

Found 2026-12-04, while planning PR 11 (`rustc_nonnull_optimization_guaranteed`, see `NONNULL_OPT_PLAN.md`).
Toolchain: Rust 1.100.

## The gap

Previously, `rustc_*` attributes were `Attribute::Unparsed` because they were raw tokens;
now rustc has `AttributeKind` variants for them and Verus treats them as `Attribute::Parsed`.
In the earlier iteration, all rustc `Attribute::Parsed` were marked as safe
because Verus assumed that they were handled by a separate check.
However, that separate check was only over `Unparsed` attributes.
So Verus accepts parsed `rustc_*` attributes anywhere.
Evidence: Verus accepts
- `#[rustc_nonnull_optimization_guaranteed]` on a plain `struct Misuse { x: u32 }` (no `repr(transparent)`, no niche), and
- `#[rustc_nounwind]` on a function, though it is on the "require additional consideration" list and not in `RUSTC_ATTRS_OK_TO_IGNORE`.

Open: is any `rustc_*` attribute still unparsed in 1.100?
If not, the unparsed path, `RUSTC_ATTRS_OK_TO_IGNORE` and `Attr::UnsupportedRustcAttr` only matter for attributes rustc itself would reject.

## Why it's unsound

Two of these attributes make the compiled program differ from the one Verus verifies.
Verus's logic stays consistent (neither lets you prove `false`),
but a property Verus proves about the program need not hold when it runs.
Both examples below verify with 0 errors under `--no-cheating` (the flag isn't needed; it shows the gap gets past it),
then panic at run time.
A false runtime fact like these could just as well justify an unchecked pointer access through vstd's raw-pointer API.

### `#[rustc_allocator]`

LLVM treats a call to the function as a removable allocation,
so at `-C opt-level=3` a call whose result is unused is deleted with its side effects,
which Verus proved happen.
No feature flag is needed.
`#[inline(never)]` is needed: otherwise the call is inlined first and survives.

```rust
use vstd::pervasive::runtime_assert;
use vstd::prelude::*;

verus! {

#[rustc_allocator]
#[inline(never)]
fn my_alloc(c: &mut u32) -> (r: *mut u8)
    requires *old(c) < 100,
    ensures *final(c) == *old(c) + 1,
{
    *c = *c + 1;
    core::ptr::null_mut()
}

fn main() {
    let mut c: u32 = 0;
    let _ = my_alloc(&mut c);
    assert(c == 1);
    runtime_assert(c == 1);  // panics: the call was deleted
}

} // verus!
```

```sh
verus alloc_bug.rs --compile -o alloc_bug -C opt-level=3
./alloc_bug
```

`rustc_deallocator`, `rustc_reallocator` and `rustc_allocator_zeroed` probably behave the same (untested).

### `#[rustc_intrinsic]`

rustc compiles calls to its built-in intrinsic,
but Verus verifies the body written in the source (which rustc treats as a fallback).
Needs `#![feature(intrinsics)]`, which Verus accepts even with `--no-cheating`.

```rust
#![feature(intrinsics)]
use vstd::pervasive::runtime_assert;
use vstd::prelude::*;

verus! {

#[rustc_intrinsic]
pub const fn ctpop<T: Copy>(x: T) -> (r: u32)
    ensures r == 0,
{
    0
}

fn main() {
    let r = ctpop(1u8);
    assert(r == 0);
    runtime_assert(r == 0);  // panics: the real ctpop(1u8) is 1
}

} // verus!
```

```sh
verus intrinsic_bug.rs --compile -o intrinsic_bug
./intrinsic_bug
```

### Harmless ones checked

- `rustc_nounwind`: rustc 1.100 aborts instead of unwinding.
- `rustc_inherit_overflow_checks`: Verus still checks overflow.
- `rustc_coinductive`, `rustc_specialization_trait`: Verus's trait-conflict check rejects the impls they'd allow.
- `rustc_reservation_impl`, `rustc_unsafe_specialization_marker`: no longer exist in rustc 1.100.
- `rustc_layout_scalar_valid_range_start` / `_end`: no longer exist in rustc 1.100.

## Upstream status (checked 2026-12-04)

- `main` (Rust 1.100.1) has the same gap: the same "rustc attrs are checked separately" arm,
  with `RustcNounwind` and `RustcNonnullOptimizationGuaranteed` listed as safe.
  Probably since the Rust 1.100 upgrade (#3470), when rustc started parsing these attributes (unconfirmed).
- Not reported: no issue or PR mentions it.
  Closest: #3184 (unsafe attributes accepted without a check), closed by #3379 (2026-11-16),
  which covers Rust's unsafe attributes (`no_mangle`, `link_section`, ...) but not internal `rustc_*` ones;
  and #3381 (the `assume_unsupported_attributes` escape hatch).
- The Verus playground can show that the examples verify, but probably not the panic (as far as we know it doesn't build or run code),
  and only if it runs a Verus built on Rust 1.100.

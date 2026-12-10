# Native raw pointers vs. the `raw_ptr/` overhaul and rustlib

This compares branch `native-raw-ptrs` (at `a4dd338da`, 2026-12-08) with
the raw-pointer overhaul on `verify-rustlib` (at `681182c1a`)
and with the raw-pointer code in rustlib (`verified-1.100.0`).
It covers two questions:

1. Would native raw-pointer dereferences support the raw-pointer code in rustlib?
2. Can native raw pointers be built on the overhauled `PointsTo`?

## Summary

- **rustlib:** native derefs fit most of the places where rustlib dereferences raw pointers.
  The main limitation is that only a `PointsTo` can serve as the permission.
  A few other cases need a small rewrite of the original code.
- **Overhaul:** compatible, given a thin vstd adapter layer and one design decision.
  The decision is how a native write updates the permission's bytes.
  The compiler-side merge conflicts are routine.

## 1. rustlib's raw pointer patterns

Verified rustlib code contains no raw derefs today.
Each of the original `*p`, `&*p`, `&mut *p` and `(*p).f = v` was rewritten into a call to
`ptr_shr_ref` (about 20 sites) or `ptr_mut_ref_join` (about 26 sites).
Calls such as `ptr::read`, `ptr::write` and `copy_nonoverlapping` are function calls, not derefs,
so native derefs don't affect them.

Native derefs support:
- copy reads, assignment, and `&` / `&mut` borrows;
- field projections, nested raw derefs, and array and slice indexing;
- a permission that is a `PointsTo<T>`, a `&` or `&mut` to one, `Tracked<..>`, `Option<..>` or `Box<..>`.

Permissions held in a `Map` or `Seq` work once they are bound to a local with `#[verifier::permission("p")]`.

### Limitation: only a `PointsTo` can be the permission

About 15 sites dereference a raw pointer using a tracked reference at that pointer as the permission
(`mut_ref_ptr(perm) == ptr`), not a `PointsTo`. For example:
- rustlib `core/src/slice/index.rs`, `output_ptr_mut_ref`:
  the permission is an element of a tracked `&mut [T]` subrange.
- rustlib `core/src/ptr/non_null.rs`, `as_mut_verus` (upstream `&mut *self.as_ptr()`):
  the permission is a `Tracked<&mut T>`.

Under native derefs, these sites would need a `PointsTo`.
A shared reference can be converted with `shr_ref_points_to`.
For a `&mut T`, I found only `mut_ref_to_shr_points_to`, which produces a shared `&PointsTo<T>`,
so there may be no way to get a `&mut PointsTo<T>`.

### Extension: the pointer must be a variable or field

The permission is matched by the pointer's syntax (a local or a field path),
so a pointer returned by a method call doesn't match.
Nearly every rustlib site gets its pointer that way,
e.g. `(*node.as_ptr()).next = self.head` in `alloc/src/collections/linked_list.rs`.
Each site needs `let p = node.as_ptr();` first, which is a smaller `CHANGED` edit than today's.
Matching such pointers too would be a nice extension, but it isn't required.

### Two-phase borrows need a small rewrite

A method call that auto-borrows its receiver as `&mut` creates a two-phase borrow.
Native derefs reject two-phase borrows through a raw deref.
Verified rustlib code has no such call.
Unverified rustlib code has a few, for example:
- `alloc/src/string.rs`, `Drain::drop`: `(*self.string).as_mut_vec()`, where `string: *mut String`.
- `alloc/src/collections/btree/node.rs`: `(*leaf).parent_idx.write(...)`.

Verifying `Drain` or `BTree` with native derefs would need a small `CHANGED` rewrite at each such call:
bind the `&mut` borrow first.

```rust
// original: let self_vec = (*self.string).as_mut_vec();
let s = &mut *self.string;
let self_vec = s.as_mut_vec();
```

Methods that auto-borrow as `&self` don't create a two-phase borrow,
so calls such as `(*inner).strong.get()` in `rc.rs` and the atomics in `sync.rs` are fine.

### Pointer facts on the resulting reference

`ptr_shr_ref` and `ptr_mut_ref_join` ensure the resulting reference is at the raw pointer, up to tag:
`ptr_eq_up_to_tag(ptr, shared_ref_ptr(shadow_data(v)))` and
`ptr_mut_eq_up_to_tag(ptr, mut_ref_ptr(v))`.
Native `&*p` / `&mut *p` don't provide these facts; they are the only pointer facts missing.
rustlib doesn't depend on them today:
with both ensures removed, rustlib core and alloc still verify with no errors.

## 2. Compatibility with the `raw_ptr/` overhaul

### Merge conflicts

Merging `native-raw-ptrs` into `verify-rustlib` conflicts in twelve compiler files.
The conflicts are mechanical, e.g.:
- both branches add a `UnaryOp` variant (`ShadowData` / `ShadowAddrOf` vs. `PointsToContents`);
- `ExprX::BorrowMut` has a different number of arguments on `verify-rustlib`.

`source/vstd/raw_ptr.rs` is a modify/delete conflict:
`native-raw-ptrs` edits the old file, which `verify-rustlib` replaced with `source/vstd/raw_ptr/`.
The vstd changes need to be ported into `raw_ptr/` by hand.

### Hard-coded vstd paths

The compiler refers to these items by path:
- `vstd::raw_ptr::PointsTo`;
- `vstd::raw_ptr::{points_to_ptr, points_to_init, points_to_contents, points_to_update_contents}`.

In the overhaul, `PointsTo` is defined in `raw_ptr::points_to_structs`.
The `pub use` in `raw_ptr/mod.rs` doesn't change the path Verus uses internally.
As a result, a `#[verifier::permission]` annotation would be rejected,
and `get_points_to_typ_arg` would panic.
The fix is either to define these items directly in `raw_ptr/mod.rs` or to update the paths in the compiler.

### Permission model

Native derefs model a `PointsTo` as four uninterpreted spec functions and one axiom:
- a pointer (`points_to_ptr`);
- an init flag (`points_to_init`);
- contents (`points_to_contents`);
- an update function (`points_to_update_contents`).

The overhaul's `PointsTo` is a struct holding the untyped bytes, a `TypedValue<T>` and the pointer metadata.
In the overhaul, `wf()` (alignment, non-null, bytes decode to the value) is separate from `is_valid()`.

The four functions map onto the overhaul as follows:

| Native | Overhaul |
|---|---|
| `points_to_ptr(p)` | `p.ptr()` |
| `points_to_init(p)` | `p.wf() && p.is_valid()` |
| `points_to_contents(p)` | `p.typed_value()`'s value |
| `points_to_update_contents(p, v)` | needs a new axiom (below) |

`points_to_init` must include `wf()`.
Native derefs check only that the pointers are equal and that the permission is init,
and in the overhaul `wf()` is what provides alignment, non-null, and "bytes decode to the value".

For slices, native derefs take the length from the contents' sequence,
while the overhaul takes it from the pointer metadata.
The two agree under `wf()`.

### Writes must update the bytes (design decision)

A native write `*p = v` becomes `perm = points_to_update_contents(perm, v)`.
The current axiom specifies only the result's pointer, init flag and contents.
In the overhaul, a write must also change the bytes to an encoding of `v`;
otherwise `wf()` no longer holds after any native write.
This needs a new trusted axiom: the updated permission is `wf()` and its bytes decode to `v`.
It also needs a decision on which bytes the result has (padding, and provenance for pointer values).

### `borrow` / `borrow_mut` (resolvable)

For borrow checking, the MIR builder emits calls to one pair of functions generic over a single `T: ?Sized`:
`fn(&PointsTo<T>) -> &T` and `fn(&mut PointsTo<T>) -> &mut T`.
The overhaul has no matching pair:
- `borrow_ref` and `borrow_mut` exist only for `Sized` `T`, with separate slice versions;
- the inherent `borrow` that `native-raw-ptrs` adds would clash with the trait method `PTValueOps::borrow`.

The overhaul needs a new pair over `T: ?Sized` with no trait bound,
since a `PTValueOps` bound might not hold for every `T` the builder uses.
These would likely be axioms, which adds to the trusted list in `TYPED_POINTS_TO_APPROVED.md`.

### Already compatible

- `Ghost<A: ?Sized>` in `builtin`.
- `shared_reference_tie`.
- The `#[verifier::permission("...")]` attribute.

# Panic in `decoration_for_datatype` after #3559 (trait extension elimination)

## Symptom

Verifying rustlib's `core` panics while encoding module `core::num::nonzero`:

```
thread '<unnamed>' panicked at vir/src/sst_to_air.rs:517:
called `Option::unwrap()` on a `None` value
```

The panic is `ctx.datatype_map.get(dt).unwrap()` in `decoration_for_datatype`,
reached from `func_decl_to_air` → `typ_invariant` → `typ_to_ids`.
The function being encoded is `core::mem::alignment::impl&%17::to_inner_tracked`,
and the missing datatype is `core::mem::alignment::AlignmentEnum`.

## Cause

Introduced by #3559 (bc50ad6c6, "Eliminate trait extensions before recursion-checking").
Found by bisecting `main` merged into the rustlib branch:
the merge with e4a5fba3f (its parent) verifies `num::nonzero` with 0 errors,
and the merge with bc50ad6c6 panics.

#3559 doesn't contain the bug itself.
It creates new functions that expose an existing gap in pruning (`prune.rs`):
a module can reach a trait method impl whose signature mentions a datatype that isn't visible to the module.
Pruning leaves such datatypes out of the module's `datatype_map`,
so encoding the method's signature panics.

## The chain of reachability

The relevant rustlib code (all in `core::mem::alignment`):

```rust
pub struct Alignment { _inner_repr_trick: AlignmentEnum }
enum AlignmentEnum { ... }  // private to mem::alignment

impl TransparentTypeRepresentation<AlignmentEnum> for Alignment {   // impl&%17
    proof fn to_inner_tracked(tracked v: &Self) -> (tracked i: AlignmentEnum) { ... }
    ...
}

const impl From<Alignment> for NonZero<usize> { ... }   // impl&%4, no FromSpecImpl
```

`TransparentTypeRepresentation` is in vstd's `type_representation.rs`
(only on the `verify-rustlib` branches);
`to_inner_tracked` is declared as `proof fn to_inner_tracked(tracked v: &Self) -> (tracked i: Inner)`.

1. **#3559 adds an uninterpreted method to every impl of an extended trait.**
   `eliminate_trait_extensions` (`vir/src/trait_extensions.rs`) merges `FromSpec` into `From`.
   For every impl of `From` with no matching `FromSpecImpl` impl,
   it synthesizes `extension_uninterp%<impl>%%%<method>` functions.
   For `impl From<Alignment> for NonZero<usize>`, this gives
   `core::mem::alignment::extension_uninterp%impl&%4%%%obeys_from_spec`,
   a `TraitMethodImpl` with `trait_typ_args = [NonZero<usize>, Alignment]`.
   Before #3559, the blanket impl `impl<A: From<T>> FromSpec<T> for A` covered such impls,
   and there was no per-impl function.

2. **`num::nonzero` reaches that function through its self type alone.**
   Pruning reaches trait method impls through `method_map`,
   which is keyed by `(self type, trait method)` (`reached_methods`, `prune.rs`).
   `num::nonzero` reaches both `NonZero<usize>` and `From::obeys_from_spec`,
   so it reaches the uninterpreted function,
   and through its trait type arguments and bounds, the type `Alignment`.

3. **`Alignment` then pulls in `to_inner_tracked`, through the same rule.**
   `num::nonzero` already reaches the trait method declaration
   `TransparentTypeRepresentation::to_inner_tracked`
   (`NonZero`'s own `TypeRepresentation` impl calls it).
   With `Alignment` reached, `method_map` yields `impl&%17::to_inner_tracked`.
   `method_map` ignores the other trait type argument, `AlignmentEnum`.
   (`reach_trait_impl` does check that every trait type argument is reached,
   so the impl `impl&%17` itself is *not* reached; only its method is.)

4. **Encoding the method panics.**
   `AlignmentEnum` isn't visible to `num::nonzero`,
   so pruning drops it from the module's datatypes (the `is_vis` check over `krate.datatypes` in `prune.rs`).
   `func_decl_to_air` emits a typing invariant for the named return value `i`.
   Its type is boxed `AlignmentEnum` (trait method returns are poly),
   so `typ_invariant` calls `expr_has_typ` → `typ_to_ids`,
   which needs the datatype's decoration and finds no `datatype_map` entry.

Before #3559, `num::nonzero` reached nothing from `mem::alignment`.
After it, the module also reaches `Alignment`'s `View`, `PartialEq`, `PartialOrd`, `Ord`, `From` and `TypeRepresentation` impls,
and many `std_specs::ops` impls (`DivSpec`, `RemSpec`, ...) it didn't reach before.
So #3559 also makes pruning noticeably less precise,
apart from the panic.

## The underlying gap

The panic needs only:
- a trait method impl whose signature mentions a datatype private to another module,
  through a trait type argument other than `Self` (here, `Inner = AlignmentEnum`), and
- a module that reaches both the impl's self type and the trait method declaration.

Rust allows this (a private type as a type argument of a public trait in an impl),
so the gap predates #3559:
any module that reached both `Alignment` and `TransparentTypeRepresentation::to_inner_tracked` would have panicked.
#3559 just made `Alignment` reachable from `num::nonzero`.

## Possible fixes

Any one of these should avoid the panic; the first two also address the general gap.

- **Make `method_map` match `reach_trait_impl`:**
  reach a method impl only when all of its `trait_typ_args` are reached, not just the self type
  (or only when its impl is reached).
  This would also stop step 2,
  since `num::nonzero` doesn't otherwise reach `Alignment`.
- **Tolerate datatypes that are reached but not visible:**
  keep invisible datatypes in `datatype_map` as abstract (no variants),
  as pruning already does for visible non-transparent ones,
  so that `decoration_for_datatype` and `datatype_is_transparent` find an entry.
- **Narrow #3559's uninterpreted methods:**
  only synthesize `extension_uninterp%...` methods where needed,
  or make them reachable only through their impl,
  so that they don't drag in the impl's other type arguments.
  This restores the pre-#3559 reachability but leaves the gap.

## Reproducing

On verus branch `verify-rustlib-update-1.100.0` (where `type_representation.rs` exists),
with rustlib's `verify-rustlib` port (branch `update-1.100.0`)
and its `verus-sym/verus` symlink pointing at that Verus tree,
from the rustlib root:

```
RUSTC_BOOTSTRAP=1 ./verus-sym/verus/source/target-verus/release/verus \
  --crate-type=lib --edition 2024 verified-1.100.0/core/src/lib.rs \
  --target=x86_64-apple-darwin -C target-feature=+sse2 \
  --is-core --crate-name core --verify-module num::nonzero
```

This panics within seconds.
It leaves out `--no-cheating`, which doesn't allow `--verify-module`.
Adding `--log-all` writes `t%num__t%nonzero-poly.vir`,
where the uninterpreted `obeys_from_spec` function and the `Alignment` impls appear.

There is no small standalone test yet.
A test would probably need, in one module,
a public trait with a type parameter, a private enum,
an impl of the trait whose type argument is the private enum,
and an impl of an extended trait (e.g. `From`) for a type owned by a second module;
the second module would then use its own type and call the first trait's method.
This shape is a guess and hasn't been tried.

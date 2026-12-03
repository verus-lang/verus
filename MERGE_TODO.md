# Remaining work on `verify-rustlib`

Covers both repos:
verus (branch `verify-rustlib`) and rustlib (`main`, and `port-raw-ptr-final`, which is behind `main`).

`verify-rustlib` goes into `main` as a series of PRs.
Only the high-priority items need to be done before then;
the rest are for later.

## Verus side

### High priority (before the PRs into `main`)

4. **Port exec_spec's `mem_contents.rs` to `TypedValue`** (`vstd/contrib/exec_spec/`, commented out in `mod.rs`),
   and re-enable its three `#[ignore]`d tests
   (`exec_spec_verified.rs`'s `test_exec_spec_mem_contents` and `test_exec_spec_pptr_permissions`,
   and `exec_spec_unverified.rs`'s `test_exec_spec_unverified_misc_forms`;
   marked `TODO(raw-ptr-final)`).
6. **Keep the unsafe-attributes workaround** (`rust_verify/src/attributes.rs`, `RUSTC_ATTRS_OK_TO_IGNORE`) **out of `main`.**
   Since Rust 1.100, rustlib uses only `rustc_nonnull_optimization_guaranteed`
   (`core/src/num/nonzero.rs`, `core/src/ptr/non_null.rs`, and `std/src/os/`);
   so the workaround allows only that one
   (`rustc_layout_scalar_valid_range_start` / `_end` are gone from core; `NonNull` now uses a pattern type).
7. **Bring `verify-rustlib` and rustlib in line with the opened PRs** (3, 4, 5 and 6a–c stay as they are):
   take each PR's version of its files, update the callers of 6b's and 6c's renamed and dropped functions
   (both repos; listed in `diff.md` under PRs 8 and 9),
   and fix rustlib's `grow_amortized` (`alloc/src/raw_vec/mod.rs`) for 6b's weaker `spec_from_from_spec`,
   which now also requires `obeys_from_spec()`
   (`FromSpecImpl<TryReserveErrorKind> for TryReserveError`'s is `closed`; making it `open` or adding a lemma is a spec change, so propose it first).
   Details: `diff.md`, "Bring verify-rustlib in line with the opened PRs".
   Also `pr-vstd-misc-lemmas`: its review (`f90e60a33`) renamed `utf8.rs`'s
   `is_char_boundary_split` → `lemma_is_char_boundary_prefix` and `valid_utf8_subrange` → `lemma_valid_utf8_subrange`;
   this branch's vstd still has the old names.
   rustlib has no direct calls to either (as of 2026-12-01), but check its uses of `group_utf8_lib` and rebuild.
8. **Large `usize` / `isize` enum discriminants** (`rust_verify/src/rust_to_vir_expr.rs`, `expr_cast_enum_int_to_vir`; PR 7a in `diff.md`):
   main's #2770 rejects `enum as usize` casts with discriminants above `u32::MAX` (and `isize` ones outside the `i32` range);
   for the Rust 1.100 update this is allowed whenever `--is-core` is set (rustlib's 64-bit `AlignmentEnum`, `core/src/mem/alignment.rs`).
   Decided (2026-11-25, revised 2026-12-01): allow them whenever the crate declares a 64-bit `usize`
   (`global size_of usize == 8`, i.e. `ctxt.arch_word_bits == Some(Exactly(64))`), with or without `--is-core`,
   for both `usize` and `isize`.
   rustc truncates discriminants to the target's `usize` / `isize`,
   so a `usize` value above `u32::MAX` (or an `isize` one outside the `i32` range) already implies a 64-bit target;
   the declaration makes Verus's `usize` / `isize` model agree.
   The declaration, not the target, is the check that matters:
   a crate declaring 32 bits would get a value outside `usize` / `isize`'s range (a contradiction),
   and an undeclared crate (`Either32Or64`) could prove `usize` is 64-bit in a proof meant to hold for both widths.
   Background: #2767 → #2770; #2783 (the `isize` arm used the host's width) → #3373 (Daniel, merged),
   which reads the target's width from `tcx.data_layout`. Cite these in the 7a PR description.
   `arch_word_bits` is set by `process_const_early` before any body is converted.
   Implemented with tests in worktree `/Users/estang/verus-pr7` (branch `pr-is-core-discriminants`).
   Separate gap: `global size_of usize == N` is checked against the target only with `--compile` (item 13).
9. **File a Verus issue for the closure-cast bug that `digit_to_int` works around** (`vstd/endian.rs`).
   Since #2908, a closure that returns `d as int` for a generic `d: B` (`B: Integer`)
   loses the fact that the result is an `int`, so `endian.rs` writes `|i, d| digit_to_int(d)` instead.
   Link the issue from the TODO on `digit_to_int`, and remove `digit_to_int` once the bug is fixed.

### Later

10. **`ptr_specs.rs` TODOs:**
    - Remove `spec_ptr_addr`'s `rustc_diagnostic_item` once Travis's fix for the diagnostic item conflict is in.
    - Merge `mut_ref_from_parts` and `mut_ref_from_parts_slice` into one axiom over `T: ?Sized`
      (and `ref_from_parts` / `ref_to_parts` with their `_slice` versions, through a generic `pt_parts_wf`).
      Blocked: Verus doesn't know that a `&mut [T]`'s final length equals its current length.
11. **`SeqPointsTo` covariance:** `ptr: Ghost<*mut [T]>` makes it invariant in `T`.
    Options: a covariant ghost wrapper `CovariantPtr<T>` with two inverse axioms with `*mut T`,
    or separate ghost fields for the address, provenance and length.
    rustlib's `RawVec` / `Vec` covariance depends on this.
12. **Merge `verify-rustlib` into `verify-rustlib-refactor`**:
    take `verify-rustlib`'s side at the `TODO(verify-rustlib-transmute-v2)` spots,
    and drop the `SharedReference` parts of `TRUSTED_REVIEW.md` and `TODO.md` (`SharedReference` is deleted).
13. **(Potential upstream PR or issue) Check `global size_of usize` / `isize` against the target during verification**
    (`rust_verify/src/rust_to_vir_global.rs`, `process_const_early`):
    the declared size is checked against the target only by the static assertion the macro emits with `--compile`
    (`builtin_macros/src/syntax.rs`), so plain verification trusts it.
    Fix: compare it with `tcx.data_layout.pointer_size()` and reject a mismatch.
    Precedent: #3373 (Daniel, merged) already reads the target's width this way for `isize` discriminants.
    With this fix, item 8's condition would match the target exactly.
    This changes main's behavior: tests like `test_set_to_32` (`rust_verify_test/tests/layout.rs`) declare 32 bits on a 64-bit host,
    and would need a 32-bit `--target` (and that target's std).
    Ask main's maintainers whether declaring a width other than the host's without `--target` is intended.
    Not needed for item 8 or for rustlib, whose declaration is cfg'd by `target_pointer_width`.
14. **(Potential upstream PR or issue) Call-graph ordering gap for trait method impls** (`vir/src/recursion.rs`, `expand_call_graph`):
    a proof or exec fn `f` in `impl T for D` gets its `requires` / `ensures` from `T`,
    and these can mention `D: T`'s own spec functions, including ones `D` inherits from `T`'s default bodies (`default%...`).
    `f` has an edge only to `TraitReqEns(D: T, false)`, which has no out-edges,
    so nothing orders those definitions before `f`'s query; when the SCC walk reaches `f` first (through the `D: T` node),
    the query can't unfold them and the trivial proof fails.
    Proposed fix: for a non-spec `f`, add `f --> TraitReqEns(D: T, true)` (spec functions can't call proof functions, so no new cycle;
    for exec `f`, check that a spec function using `call_ensures` on `f` doesn't now form one, or limit the edge to proof fns).
    Add the reproducer below to `rust_verify_test/tests/traits.rs`.
    Once fixed, remove the workaround asserts in vstd's `impl_type_representation_for_scalar_range_repr` (`type_representation.rs`)
    and rustlib's `valid_scalar_range_repr` (`core/src/num/niche_types.rs`); see `MERGE_DECISIONS.md` follow-up 5.
    Reproducer (fails: `postcondition not satisfied`; it verifies without `uses_s`):
    ```rust
    pub trait T {
        spec fn depends() -> bool;
        spec fn no_dep(x: int) -> bool;
        open spec fn enc(x: int, s: int) -> bool {
            if Self::depends() { s == x } else { Self::no_dep(x) }
        }
        proof fn lemma(x: int, s1: int, s2: int)
            requires !Self::depends(),
            ensures Self::enc(x, s1) == Self::enc(x, s2);
    }
    spec fn uses_t<A: T>() -> bool { true }
    // reaches `S::lemma` through the `S: T` node before `S`'s `default%enc`
    spec fn uses_s() -> bool { uses_t::<S>() }
    pub struct S;
    impl T for S {
        open spec fn depends() -> bool { false }
        open spec fn no_dep(x: int) -> bool { x > 0 }
        proof fn lemma(x: int, s1: int, s2: int) {}
    }
    ```
15. **(On hold) Trust core's embedded vstd by attribute instead of by name**:
    under `--is-core --no-cheating`, any top-level module named `vstd` or `verus_builtin` is trusted
    (#2568: `target_is_trusted` in `no_cheating.rs`, `assumptions_allowed` in `well_formed.rs`).
    Marking rustlib core's `mod vstd` / `mod verus_builtin` `#[verus::trusted]` would let those special cases be deleted,
    but then a snapshot of rustlib's trusted code would include all of vstd, which is mostly noise.
16. **Rename `utf8.rs`'s lemmas to vstd's `lemma_` convention**
    (e.g. `valid_utf8_split`, `decode_utf8_split`, `encode_utf8_concat`, `char_is_scalar`, `is_char_boundary_iff_is_leading_byte`, `is_ascii_chars_concat`,
    and the private `encode_decode_width_*` helpers),
    as `pr-vstd-misc-lemmas` already did for `lemma_is_char_boundary_prefix` and `lemma_valid_utf8_subrange`.
    `utf8.rs` is on `main`, so this renames public vstd API (an upstream PR);
    update the callers in rustlib (`core/src/str/`, `core/src/slice/ascii.rs`, `core/src/num/mod.rs`, `std/src/sys/os_str/mod.rs`)
    and keep `group_utf8_lib`'s members in step.
17. **Decide on the iterator examples and `Option::into_iter` spec** (from 37cd71da7):
    `examples/hillel.rs`, `examples/iterator-clients.rs`, `examples/knights_tour.rs`,
    and `std_specs/option.rs`'s `ExIntoIter`, `into_iter_opt` and `Option::into_iter` spec (used by `iterator-clients.rs`'s `option_into_iter`; rustlib doesn't use it).
    A small standalone PR, or drop.
    `hillel.rs` and `iterator-clients.rs` don't verify (`MERGE_DECISIONS.md` follow-up 10);
    `option_into_iter` still calls `axiom_spec_into_iter`, which this branch's `option.rs` no longer has.

## rustlib side

### Comprehensive review (not part of the version port)

1. **Cfg out all of vstd's `assume_specification`s in the rustlib build**:
   get rustlib to the point where every `assume_specification` (and external type/trait spec) that vstd builds under `verus_verify_core`
   can be gated with `#[cfg(not(verus_verify_core))]`,
   so that rustlib's own specs (verified, or trusted in rustlib) are the only specs for core items.
   For each one still built, add the spec in rustlib (verify it, or mark it `#[verus::trusted]`) and gate vstd's.
   Already gated during the Rust 1.100 update: `std_specs::{nonzero, bits, char, ptr}` (whole modules)
   and the `core::cmp::{min, max, min_by, max_by, min_by_key, max_by_key}` specs in `std_specs/cmp.rs`.
20. **Fill the gaps left by the vstd specs gated out under `verus_verify_core`** (compared 2026-12-03, rustlib `update-1.100.0`).
    Nothing in rustlib contradicts vstd, but many gated vstd specs have no rustlib replacement,
    usually because the function is outside `verus!` in rustlib, so verified code can't call it.
    - **No rustlib spec:**
      - Integers: every signed `wrapping_*` / `rotate_*` / `checked_*`;
        unsigned `wrapping_add_signed`, `wrapping_shl` / `_shr`, `rotate_*`, `checked_add_signed`, `checked_next_multiple_of`,
        `checked_div` / `_rem` (and `_euclid`), `saturating_*`;
        `leading` / `trailing_zeros`, `leading` / `trailing_ones`, `reverse_bits`, `group_bits_axioms`, `count_ones`' bound lemmas;
        `from_le_bytes`.
      - `char`: every method except `is_ascii_whitespace`, and vstd's `is_ascii_*` / `to_ascii_*` spec fns.
      - `NonZero`: `new`, `new_unchecked`, `clone`, the cmp / bitor / from spec impls,
        `nonzero_from_primitive` and its axioms, and `NonZero<char>`.
      - Pointers: `ptr::null`, `null_mut`, `with_addr`;
        `ptr_ref`, `ptr_mut_ref` and `mut_ref_to_shr_points_to` for `T` and `[T]` (rustlib has only the `str` versions).
      - Slices: `first` / `last` (and `_mut`), every `split_*`, `contains`, `starts_with` / `ends_with`, `reverse`, `swap`, `rotate_*`,
        `copy_from_slice` / `copy_within`, `chunks`, `sort_unstable*`, `get_unchecked(_mut)`, slice `==`, array indexing,
        and indexing slices and `str` by `RangeFull`, `RangeInclusive`, `RangeToInclusive` (and `str` by `(Bound, Bound)`).
      - `cmp`: `min`, `min_by`, `max_by`, `min_by_key`, `max_by_key`.
      - `str`: `is_empty`, `is_ascii` (and its lemmas), `split_at` (only `split_at_checked` is specified), `==`, `DeepView`,
        and the string-literal axioms (`strslice_*` counts chars; rustlib's view is bytes).
      - alloc: none of vstd's alloc specs are built in rustlib (core builds vstd without `feature = "alloc"`),
        and rustlib's alloc has no replacements:
        `String` (all of it), `str::to_owned`, `to_string`, `VecDeque` indexing, `String`'s `Borrow`, `fmt::format`.
      - `AllocatorClone` (outside `verus!` in `core/src/alloc/mod.rs`).
    - **Weaker in rustlib:**
      `<[T]>::get_mut` and `str`'s `get_mut` don't say the slice is unchanged on `None`;
      `str`'s `index_mut` doesn't fix the substring's final length;
      `NonNull::new` / `new_unchecked` also require `nonnull_transmutable`;
      non-null and non-zero facts come only from `use_type_invariant`, not a broadcast axiom;
      `Vec` indexing also requires `wf()`; `Deref` (item 21).
    - **Same meaning, missing attributes:**
      no `allow_in_spec` / `when_used_as_spec` on `checked_add` / `_sub` / `_mul`, `wrapping_*`, `is_multiple_of`, `count_ones`,
      `<[T]>::len`, `str::len`, `is_char_boundary`, `size_of` / `align_of`, `NonNull::as_ptr`, `NonZero::get`, `Option::ok_or`;
      no `opens_invariants none` on almost all of these and on `read_verus` / `write_verus`, and often no `no_unwind`.
      `wrapping_*` and `count_ones` are opaque without `group_intrinsics_arith_axioms`, which isn't in vstd's default group.
    - **Different API:** vstd's `allocate` / `deallocate` vs `Allocator for Global`
      (vstd gives exactly `size` bytes and never fails; rustlib allows size 0 and has a looser `deallocate` precondition).
    - Also: vstd's `arithmetic::overflow` seems to need only `checked_add` / `checked_mul`, which rustlib specifies,
      so it may not need its gate.
21. **`Deref` / `DerefMut` require `deref_req` / `deref_mut_req`** (rustlib `core/src/ops/deref.rs`, trusted):
    rustlib's trait spec is an `external_trait_extension` (`DerefSpec via DerefSpecImpl`)
    whose `deref` requires `self.deref_req()` and ensures `self.deref_ens(out)`; vstd's (gated out) has neither.
    A type without a `DerefSpecImpl` impl gets an uninterpreted `deref_req`, so calls to its `deref` can't be verified,
    and an `assume_specification` for an impl's `deref` can't drop the trait's requires.
    Only `Vec` implements `DerefSpecImpl` (`alloc/src/vec/mod.rs:4164`, `deref_req` is `wf()`).
    So vstd's ungated `<ManuallyDrop<T> as Deref>::deref` spec (`std_specs/manually_drop.rs`) is unusable in rustlib,
    as are explicit and auto-deref calls through `ManuallyDrop` and other core `Deref` types (`Pin`, `cell::Ref` / `RefMut`, ...).
    Built-in derefs of `&T`, `&mut T` and `Box` don't go through the trait and aren't affected.
    Fix: give each such type a `DerefSpecImpl` (e.g. `ManuallyDrop`: `deref_req` true, `deref_ens` `out == self.view_ref()`),
    or give the extension a default of `deref_req() == true` if Verus supports defaults there.
    This blocks item 16 (`Vec::into_iter` reads through a `ManuallyDrop`).
19. **Review the differences from the library** for the Rust 1.100 update (rustlib branch `update-1.100.0`):
    go through `diff -r library-1.100.0 verified-1.100.0`
    and undo changes that aren't needed (code that can match upstream again,
    workarounds Verus no longer needs, comments that describe version history instead of a difference from the library).

### Lower priority (not part of the port)

9. **Bring `port-raw-ptr-final` up to date with `main`.**
10. **Verify `read_unaligned` and `MaybeUninit`** (on hold since 2026-11-02).
    `read_unaligned_verus` (`core/src/ptr/mod.rs`) is still `external_body`.
    The design is in `TODO.md` on verus's `verify-rustlib-refactor`:
    one new trusted function (`as_mut_ptr_verus`),
    a verified `uninit` and `assume_init_verus`,
    and `CopyPointsToUnaligned::tracked_pt_untyped` / `into_typed_value`.
11. **Specify `grow_zeroed_verus` and `shrink_verus`** (`core/src/alloc/mod.rs`); they're `requires false`.
12. **Verify `addr`**:
    give rustlib's `addr` a spec and `when_used_as_spec(spec_addr)`,
    or rewrite its spec uses (`NonNull::inv` / `to_nat`, `RawVecInner::ptr_properties` / `extra_properties`) as `ptr@.addr`.
13. **Verify the axiomatized `Box` functions** (`Box::new_in`, `from_raw_in_untyped_with_typed_value`,
    `into_non_null_with_allocator_untyped_with_typed_value`) down to the allocator and raw-pointer specs.
    Blocked on Verus treating `Box` specially.
14. **Reorganize `specs/` and `proofs/`**: trusted items in `specs/`, helper proofs in `proofs/`.
15. **Covariance:**
    - `RawVec<T>` / `Vec<T>`, after verus item 11.
    - `LinkedList<T>` and its `IntoIter`:
      `LinkedListGhost::ptrs` is a `Seq<*mut Node<T>>`; use `*const Node<T>` or `NonNull<Node<T>>`,
      then restore std's `assert_covariance` check at the end of `linked_list.rs`.
16. **Bring `Vec::into_iter` closer to upstream** (rustlib `alloc/src/vec/mod.rs`):
    upstream's order and single `unsafe` block, reading through `me` (the `ManuallyDrop`),
    and the `IntoIter { .. }` literal instead of `IntoIter::new_verified`;
    only taking the permission before `ManuallyDrop::new` and `read_alloc` would stay `CHANGED`.
    Needs specs for `ManuallyDrop::new` and its `Deref` (`core/src/mem/manually_drop.rs` has none),
    and a way to prove `IntoIter::wf()` (closed in `into_iter.rs`) from `vec/mod.rs`.
17. **Strengthen `next_code_point` / `next_code_point_reverse`'s `produces` postconditions** (rustlib `core/src/str/validations.rs`):
    besides `produces()` losing exactly the consumed items,
    state that the consumed items were produced (`old.produces().take(k)` all true for `next_code_point`,
    the last `k` entries for `next_code_point_reverse`, where `k` is the number of bytes consumed),
    as main's own `next` / `all` specs do.
    Needed only if `Chars::next` / `next_back` (`core/src/str/iter.rs`, outside `verus!`) get specs built on these.
18. **Specify `array::IntoIter`** (not urgent: no verified caller needs it yet;
    vstd's `std_specs/array.rs` declares it as the opaque `external_body` type `ExArrayIntoIter`, in main's vstd too).
    Specify it there, as vstd does for Vec's `IntoIter` (`std_specs/vec.rs`):
    an uninterpreted `array_into_iter_elts` for `peek` / `peek_back`,
    `IteratorSpecImpl` / `DoubleEndedIteratorSpecImpl` (laws true, `produces()` all true),
    and an `assume_specification` for `<[T; N] as IntoIterator>::into_iter`
    (`remaining() == a@`, `decrease() is Some`), which also gives main's vstd `for` loops over arrays.
    These are new trusted specs in main's vstd, to call out in the PR.
    Then `Iterator::next_chunk`'s `Err(e)` case can state `IteratorSpec::remaining(&e) == old(self).remaining()`
    (through an uninterpreted `next_chunk_err_post` outside the trait if Verus reports a cyclic dependency, as with `map_post`).
    Verifying `array::IntoIter`'s `next` / `next_back` (over `PolymorphicIter<[MaybeUninit<T>; N]>`) is a larger, separate task.

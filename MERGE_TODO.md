# Remaining work on `verify-rustlib`

Covers both repos:
verus (branch `verify-rustlib`) and rustlib (`main`, and `port-raw-ptr-final`, which is behind `main`).

`verify-rustlib` goes into `main` as a series of PRs.
Only the high-priority items need to be done before then;
the rest are for later.

## Verus side

### High priority (before the PRs into `main`)

15. **`--is-core` with `--no-cheating`: trust core's embedded vstd by name, pinned**
    (plan and PR split: `IS_CORE_NO_CHEATING.md` §4):
    - vstd cfg-outs PR (branch `pr-vstd-cfg-outs`): cfg out, under `verus_verify_core`, vstd's specs for core items,
      except the spec-extension traits and their axioms and the specs rustlib can't verify yet (rustlib item 1 has the rule)
      (with rustlib item 1, which gives rustlib its own specs for whatever rustlib or vstd needs).
    - no-cheating PR (7c), with rustlib item 26:
      trust only the top-level `mod vstd` / `mod verus_builtin` in core's crate root;
      check that their source files are the vstd / builtin Verus was built from (canonical path or vargo hash)
      and that no `cfg` besides `verus_verify_core` changes them;
      under `--is-core`, a `verus::*` diagnostic item must be inside those modules
      (elsewhere under `--no-cheating`, on a trusted item);
      document the local items the embedded vstd depends on as trusted (list in `IS_CORE_NO_CHEATING.md` §4).
      Status (2026-12-12): implemented (path check, `--cfg` rejection, diagnostic-item rule) and tested,
      and brought over to `pr-is-core-no-cheating` as four commits (the last uncommitted; see `diff.md`),
      except the diagnostic-item rule outside `--is-core`:
      the test harness imports vstd whenever the test mentions `vstd::`, and vstd then defines the item too.
      `core_special_setup.rs`'s `test_is_core` passes on `pr-vstd-cfg-outs`, which declares the gated core items in the test.
    - Decide, after reviewing the list, which of those local items get trust annotations.
    The guide on `verify-rustlib-update-1.100.0` (`docs/guide/src/tcb.md`, "No-cheating mode") has a paragraph
    listing the command-line flags `--no-cheating` refuses (`rust_verify/src/config.rs`);
    it fits `pr-is-core-no-cheating`, which changes that list.
- **Align vstd's specs with rustlib's**: rustlib side, high-priority items 1 and 20.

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
    With this fix, the condition of #3643 (PR 7a, merged) for large discriminants (a declared 64-bit `usize`) would match the target exactly.
    This changes main's behavior: tests like `test_set_to_32` (`rust_verify_test/tests/layout.rs`) declare 32 bits on a 64-bit host,
    and would need a 32-bit `--target` (and that target's std).
    Ask main's maintainers whether declaring a width other than the host's without `--target` is intended.
    Not needed for PR 7a or for rustlib, whose declaration is cfg'd by `target_pointer_width`.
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
    and rustlib's `valid_scalar_range_repr` (`core/src/num/niche_types.rs`).
    They restate the postconditions in `encoding_exists`, `encoding_invertible`, `encoding_size`
    and `encoding_independent_of_shadow_data`,
    because the queries can come before the definitions of the impl's own spec functions,
    including the inherited default ones (`encode` / `decode`).
    They were added during the Rust 1.100 merge,
    when the new `advance_by` → `NonZero<usize>` path changed the order and `NonZeroUsizeInner` failed.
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
16. **Rename `utf8.rs`'s lemmas to vstd's `lemma_` convention**
    (e.g. `valid_utf8_split`, `decode_utf8_split`, `encode_utf8_concat`, `char_is_scalar`, `is_char_boundary_iff_is_leading_byte`, `is_ascii_chars_concat`,
    and the private `encode_decode_width_*` helpers),
    as #3614 (`pr-vstd-misc-lemmas`, merged) already did for `lemma_is_char_boundary_prefix` and `lemma_valid_utf8_subrange`.
    `utf8.rs` is on `main`, so this renames public vstd API (an upstream PR);
    update the callers in rustlib (`core/src/str/`, `core/src/slice/ascii.rs`, `core/src/num/mod.rs`, `std/src/sys/os_str/mod.rs`)
    and keep `group_utf8_lib`'s members in step.
17. **(Upstream issue) File an issue for the pruning panic from #3559**
    (`decoration_for_datatype`, `vir/src/sst_to_air.rs`, while encoding `num::nonzero`).
    `prune.rs` reaches a trait method impl by its self type alone (`method_map`),
    so a module can reach a method whose signature mentions a datatype it can't see;
    #3559's `extension_uninterp%...` methods made this happen for `AlignmentEnum`.
    Write-up with the reachability chain and fix options: `PRUNE_EXTENSION_PANIC.md` (verus repo root, untracked).
    A small standalone reproducer would help the issue (the write-up sketches an untried shape).
    Once Verus is fixed, make rustlib's `AlignmentEnum` private again (`core/src/mem/alignment.rs`, rustlib 77b6f40d).
18. **`--is-core --no-cheating`: items with built-in meaning are user source** (`IS_CORE_NO_CHEATING.md` §1, plan in §4).
    rustlib's exec code stays equal to upstream (enforced by a rustlib CI check, rustlib item 25),
    so Verus's models of those items are trusted as outside `--is-core`.
    What remains is specs Verus uses without checking them against the body,
    marked `#[verus::trusted(spec)]` in rustlib (rustlib item 26).
    Also: §1's to-checks (inserted panics proven unreachable; drop glue never calls code with an unchecked precondition).
    What `--no-cheating` with `--is-core` trusts, including the remaining gaps, is in `IS_CORE_NO_CHEATING.md` §4
    (the guide doesn't cover `--is-core`).
19. **Reviewing `tcb-extraction`: render trusted items generated by crate-local macros**
    (`IS_CORE_NO_CHEATING.md` §4, "Snapshot tool").
    `verus-trust-audit` stops with an error at any trusted item whose span comes from an expansion (`render_node`, `src/lib.rs`),
    so no snapshot is produced.
    Both rustlib (`is_power_of_two` / `to_ne_bytes` in `uint_impl!`) and vstd (`atomic.rs`, `std_specs/num.rs`) have such items,
    and vstd keeps its macros.
    The macros get marked `#[verus::trusted]` (which `--emit-trust-manifest` requires), so their full definitions are in the snapshot.
    Fix: render each such item as a reference to its macro's definition plus the invocation that produced it,
    from the manifest's `call_site` (recorded, but not read by the renderer; only the nearest invocation is recorded).
20. **Reconcile the branch's shadow-data compiler code with #2561** (not urgent).
    #2561 (`origin/shadow_data`) is authoritative (PR 3 in `diff.md`),
    and its 12-06 commits are on this branch (2026-12-15),
    but the branch still differs from it.
    For each item, adopt #2561's version or raise the branch's on #2561.
    - In the branch and `pr-shadow-data`, not in #2561:
      - Typed shadows (`vir/src/shadow_data.rs`: `ShadowFun`, `shadow_as`):
        a variable's shadow is used for a call argument, call destination, assignment or return
        only when its declared type matches (up to `Ghost` / `Tracked`);
        otherwise, e.g. for an implicit `&x` or `*x`, which SST lowers to a bare `Var(x)`, it gets a havoc.
      - `shadow_data` is rejected on async functions.
      - The return value's shadow is added once, shared by `outer_ret` and `inner_ret`.
        `pr-shadow-data` does this with an `extra_rets` field instead; the branch's version is in neither PR.
      - `sst_call_requires` / `sst_call_ensures` (`vir/src/sst_util.rs`) also leave the shadow parameters out of the parameter types
        (`take(n_orig_params)`); #2561 does this only for the arguments.
        Test: `shadow_data.rs`'s `test_call_ensures_after_call`.
    - In #2561 (and `pr-shadow-data`), not in the branch:
      - `vir/src/recursive_types.rs`: #2561 checks `ShadowData<T>`'s argument for well-foundedness;
        the branch (like `pr-shadow-data`) accepts it unconditionally.
      - `vir/src/sst_vars.rs`: `stm_get_assignment_shallow` reads from `stm_get_dest_shallow`;
        the branch keeps the older explicit `match`.

## rustlib side

### High priority: align vstd's specs with rustlib's

1. **Gate vstd's specs for core items in the rustlib build**:
   every `assume_specification`, external type spec and external trait spec that vstd builds under `verus_verify_core`
   is gated with `#[cfg(not(verus_verify_core))]`, except:
   - `std_specs`' spec-extension traits and the axioms about them, which rustlib uses rather than duplicating;
   - specs for `verus_builtin` items (`Tracked`, `Ghost`, `Integer`, `IeeeFloatCast`, `Structural`, the proof-fn traits);
   - specs that rustlib can't verify yet (or not easily) and that rustlib or vstd needs,
     which rustlib would only duplicate as trusted specs.
     Each stays in vstd with a comment saying why rustlib can't verify it yet
     (e.g. `verus!` can't parse a `const trait` / `const impl`,
     or vstd's view is uninterpreted and isn't connected to rustlib's fields).
   Where rustlib or vstd needs a gated spec, rustlib has its own (verified, or `#[verus::trusted]`), equivalent to vstd's.
   This is the rustlib PR that goes with the vstd cfg-outs PR (verus item 15; vstd branch `pr-vstd-cfg-outs`).
   `std_specs::{vec, vecdeque, smart_ptrs}` are gated as whole modules
   (vstd is built only inside rustlib's core, without `feature = "alloc"`, so they were never built there).
   `core_special_setup.rs`'s `test_is_core` stands in for rustlib by declaring the core items vstd still uses but no longer declares
   (with rustlib's recursive-type attributes);
   gating more of vstd may require adding more there.
20. **Bring rustlib's specs up to the vstd specs gated out under `verus_verify_core`**
    (from the comparison of 2026-12-11, `pr-vstd-cfg-outs` against rustlib `sync-specs`).
    Nothing in rustlib contradicts vstd; these are gaps.
    New trusted specs go on `sync-specs-verified`; each spec should be equivalent to vstd's.
    1. **Strengthen weaker specs:**
       - `<[T]>::get_mut` and `str`'s `get_mut` (`slice/mod.rs`, trait `get_mut` in `slice/index.rs`):
         ensure the slice is unchanged on `None`.
       - `index_mut` / `get_mut` by a range, for `[T]` and `str` (`specs/slice_index.rs` `index_mut_result_*`):
         fix the final subslice's length (and so the final slice's).
       - `cmp::max` (`cmp.rs`): ensure `call_ensures(T::max, (v1, v2), r)`, as vstd does, instead of restating the trait's ensures.
       - `size_of_val::<str>`: vstd's `verus_verify_core` `layout_of_str` (`layout.rs`) can state only the alignment,
         since vstd has no byte view of `str` there;
         state the size in rustlib, in terms of its byte view (with `size_of_val`'s spec, task 5).
       - `NonNull::new` / `new_unchecked`: see whether the `nonnull_transmutable` precondition can be dropped.
       - Non-null and non-zero facts: see whether a broadcast lemma can replace `use_type_invariant` for callers
         (vstd has `axiom_nonzero_is_not_zero` and a `NonNull` non-null axiom).
       - `Deref` / `DerefMut`: item 21.
    2. **Add missing attributes:**
       - `allow_in_spec` / `when_used_as_spec` on unsigned `checked_add` / `_sub` / `_mul`, `wrapping_*`, `is_multiple_of`,
         `count_ones`, `<[T]>::len` (`allow_in_spec` only), `str::len`, `is_char_boundary`, `as_bytes`, `size_of` / `align_of`,
         `NonNull::as_ptr`, `NonZero::get`, `Option::ok_or`, `char::is_ascii_whitespace`.
       - `opens_invariants none` on the integer methods, `<[T]>::len`, `str::len`, `as_bytes`, `NonNull`'s methods, `NonZero::get`;
         `no_unwind` on the integer methods, `<[T]>::len`, `str::len`, `as_bytes`, `NonNull::new`.
    3. **Make broadcast facts available by default:** `wrapping_*` and `count_ones` need `group_intrinsics_arith_axioms`,
       and slice / `str` indexing needs `group_slice_index_specs`; neither is in vstd's default group.
       Decide whether rustlib broadcasts them crate-wide or callers keep `broadcast use`.
    4. **Decide on the API differences** (align, or document the mapping for code moving from vstd):
       - `SliceIndex`: rustlib's `spec_start` / `spec_end`, `valid_indices`, `index_result`, `index_mut_result`
         vs vstd's `in_bounds`, `index_postcondition`, `index_mut_postcondition` (same meaning).
         Renaming vstd's would be a vstd API change, in its own PR.
       - `<[T]>::get_unchecked(_mut)`: no spec; rustlib has `get_unchecked(_mut)_verus`.
       - `ZeroablePrimitive`: `zero()` vs vstd's `is_zero()`; rustlib has no `NonZero<char>`.
       - vstd's `allocate` / `deallocate` vs `Allocator for Global`
         (vstd gives exactly `size` bytes and never fails; rustlib allows size 0 and has a looser `deallocate` precondition).
    5. **Add specs for functions outside `verus!`** (verified rustlib code can't call them yet).
       For each group, first check whether it's blocked (e.g. `verus!` can't parse a `const impl`):
       - Diverging functions: `panic`, `panic_fmt`, `assert_failed` (`requires false`); `AssertKind`.
       - Integers: every signed method; unsigned `wrapping_add_signed`, `wrapping_shl` / `_shr`, `rotate_*`,
         `checked_add_signed`, `checked_next_multiple_of`, `checked_div` / `_rem` (and `_euclid`), `saturating_*`,
         `leading` / `trailing_zeros` / `_ones`, `reverse_bits`, `from_le_bytes`; `group_bits_axioms` and `count_ones`' bound lemmas.
       - Primitive trait impls: `Clone`, `PartialEq` / `PartialOrd` / `Ord` and the arithmetic / bit / shift ops
         for integers, `bool`, `char` and floats; integer `From` / `TryFrom`;
         the blanket `TryInto::try_into` and `TryFrom` from `Into`.
       - `char`: every method except `is_ascii_whitespace`.
       - `NonZero`: `new`, `new_unchecked`, `clone`, the cmp / bitor / from spec impls, `nonzero_from_primitive` and its axioms.
       - `Option`: `take`, `as_slice`, `as_mut_slice`, `get_or_insert`, `clone` / `clone_from`, `eq` / `partial_cmp` / `cmp`, `Default`;
         `Result`: `unwrap_unchecked`, `clone` / `clone_from`.
       - `Clone` for `&T` and `[T; N]`; `Default` for primitives, `&str`, `PhantomData`, tuples.
       - `cmp`: `min`, `min_by`, `max_by`, `min_by_key`, `max_by_key`, and the `&A` comparison impls.
       - `core`: `Duration`, `AllocatorClone`, `bool::then`, `hint::must_use`, `size_of_val` / `align_of_val`.
       - `Pin` methods; `ManuallyDrop::into_inner` / `clone` / `deref` (with item 21); `MaybeUninit::write` / `array_assume_init`.
       - Slices: `is_empty`, `first` / `last` (and `_mut`), every `split_*`, `contains`, `starts_with` / `ends_with`, `reverse`, `swap`,
         `rotate_*`, `copy_from_slice` / `copy_within`, `chunks`, `sort_unstable*`, slice `==`;
         `SliceIndexSpecImpl` for `RangeFull`, `RangeInclusive`, `RangeToInclusive`.
       - Arrays: indexing, `as_slice`, the array / slice `PartialEq` impls, by-value `into_iter`.
       - `str`: `is_empty`, `is_ascii`, `split_at`, `==`, `DeepView`, the string-literal axioms (in terms of bytes),
         indexing by `RangeFull`, `RangeInclusive`, `RangeToInclusive`, `(Bound, Bound)`.
       - `core::sync::atomic` and `core::task`.
       - alloc (no vstd alloc spec is built in rustlib): `String`, `str::to_owned`, `to_string`, `VecDeque` indexing,
         `String`'s `Borrow`, `fmt::format`.
    Pointers (`ptr::null`, `null_mut`, `with_addr`, `ptr_ref`, `ptr_mut_ref`) stay vstd's until PR 8 brings `raw_ptr/`;
    compare them then.
26. **Mark unchecked specs on items with built-in meaning `#[verus::trusted(spec)]`** (`IS_CORE_NO_CHEATING.md` §4):
    raw-pointer `lt` / `le` / `gt` / `ge` in `core/src/ptr/const_ptr.rs` (done), whose bodies Verus checks as calls to themselves.
    (`mut_ptr.rs`'s have no specs, so nothing is assumed;
    `eq`'s specs for both pointer types are vstd's `assume_specification`s in `ptr_specs.rs`, kept under `verus_verify_core`
    and trusted with the embedded vstd.)
    Then audit §1's "not yet checked" rows (`PartialEq` / `Eq` / `PartialOrd` / `Ord`, `Vec`, `Debug`, `Hash`, `Default`, `Any`, slice `Sealed`)
    for other specs Verus uses unchecked.
    The local items the embedded vstd depends on are documented as trusted, not marked
    (list in `IS_CORE_NO_CHEATING.md` §4; verus item 15 decides later which get annotations).
    Goes with the no-cheating PR (7c, verus item 15).

### Comprehensive review (not part of the version port)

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
18. **Finish specifying `array::IntoIter`** (not urgent: no verified caller needs it yet).
    Main's #3648 (not yet on this branch) added most of it to `std_specs/array.rs`:
    `ExArrayIntoIter`, an uninterpreted `array_into_iter_elts`, `IteratorSpecImpl` with `peek`,
    and an `assume_specification` for `<[T; N] as IntoIterator>::into_iter`.
    It conflicts with PR 10 (`pr-vstd-iter-specs`), which also declares `ExArrayIntoIter`
    (with `reject_recursive_types(T)`; #3648 uses `accept_recursive_types(T)`):
    merge main into PR 10 and drop PR 10's copy, then take #3648's version here.
    Still missing: `DoubleEndedIteratorSpecImpl` (`peek_back`).
    Then `Iterator::next_chunk`'s `Err(e)` case can state `IteratorSpec::remaining(&e) == old(self).remaining()`
    (through an uninterpreted `next_chunk_err_post` outside the trait if Verus reports a cyclic dependency, as with `map_post`).
    Verifying `array::IntoIter`'s `next` / `next_back` (over `PolymorphicIter<[MaybeUninit<T>; N]>`) is a larger, separate task.
22. **Restore the realloc path in `Global::grow_verus`** (rustlib `alloc/src/alloc.rs`):
    it always does alloc + copy + dealloc,
    so every Vec growth copies and large Vecs lose in-place growth (the calloc path is back).
    Would need a trusted `realloc_verus`:
    it takes the old block's permission (the same requires as `dealloc_verus`) and a new size with the same alignment;
    on success it ensures a fresh global provenance with `alloc_len == orig_size == new_size`,
    the same alignment, bytes `0..min(old, new)` preserved and the rest uninit;
    on failure it consumes the permission (the block leaks, as with `grow_verus` today).
    `grow_verus` would call it when the alignments match, as upstream does.
    Its const branch would put `const_allocate` + copy + `const_deallocate` in trusted code.
23. **Check `Global`'s `const fn`s with a real build**:
    `make alloc` runs Verus without `--compile`,
    so rustc's const checking of the new `const fn`s on the `Allocator for Global` path hasn't been exercised.
24. **Remove the `is_null` workaround** (rustlib `core/src/ptr/const_ptr.rs`):
    `<*const T>::is_null` is `#[verus::trusted] #[verifier::external_body]  // workaround - const_eval_select`
    with `ensures result == (self@.addr == 0)`,
    and `<*const T>::addr`, `guaranteed_eq` and `ptr::null_mut` are `#[verus::trusted(spec)]` so its body is in the trusted closure.
    Verify it once Verus can handle `const_eval_select` (as for `align_const_eval_select` in `str/validations.rs`).
25. **CI check that exec code matches upstream** (`IS_CORE_NO_CHEATING.md` §4), as its own rustlib PR:
    compare the erased exec code Verus sees under `cfg(verus_verify_core)` with `library-1.100.0`,
    against a known hash of the upstream release.
    `--no-cheating` with `--is-core` relies on this for items with built-in meaning.
27. **`#[verus::trusted(spec)]` on every `pub fn`** (follow-up PR, not specific to `--is-core`).
28. **Fix the argument order in `tools/verify.sh`** (lines 38 and 44):
    `--is-core --crate-name --no-cheating core` reads as crate name `--no-cheating`;
    use `--is-core --crate-name core --no-cheating`.
21. **`Deref` / `DerefMut` require `deref_req` / `deref_mut_req`** (rustlib `core/src/ops/deref.rs`, trusted; not urgent):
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

# Remaining work on `verify-rustlib`

Covers both repos:
verus (branch `verify-rustlib`) and rustlib (`main`, and `port-raw-ptr-final`, which is behind `main`).

`verify-rustlib` goes into `main` as a series of PRs.
Only the high-priority items need to be done before then;
the rest are for later.

## Verus side

### High priority (before the PRs into `main`)

15. **`--is-core` with `--no-cheating`: trust core's embedded vstd by marker instead of by name**
    (plan and PR split: `IS_CORE_NO_CHEATING.md` §4):
    - vstd cfg-outs PR: cfg out, under `verus_verify_core`, every `assume_specification`, external type spec and external trait spec,
      keeping only `std_specs`' spec-extension traits and the axioms about them (e.g. `group_iter_axioms`)
      (with rustlib item 1, which gives rustlib its own specs for whatever rustlib or vstd needs).
    - no-cheating PR (7c), with rustlib item 26: remove `is_vstd_in_core` (`no_cheating.rs`);
      require every local item with a `verus::*` diagnostic item to be trusted, under every `--no-cheating` run
      (`trusted(spec)` suffices for a trait method without a default body);
      mark each remaining unchecked vstd item `#[cfg_attr(verus_verify_core, verus::trusted)]`,
      the macros that generate them `#[verus::trusted]`,
      and `verus_builtin` with one module-level marker.
      Under `--is-core`, a method of a trusted trait without its own trust attribute is only `trusted(spec)`
      (trusting a trait trusts its interface, not its default bodies);
      the `verus!` macro passes `cfg_attr(..., verus::trusted)` on to generated enum helpers and `global` lemmas.
      Beyond the original plan: vstd modules core doesn't use are cfg'd out under `verus_verify_core`
      (`atomic`, `atomic_ghost`, `cell`, `invariant`, `rwlock`, `shared`),
      and the closure error names the target item.
      Status (2026-12-10): rustlib core and alloc and vstd pass under `--is-core --no-cheating`;
      left: run the tests, verusfmt, review the marker diff.
    The guide on `verify-rustlib-update-1.100.0` (`docs/guide/src/tcb.md`, "No-cheating mode") has a paragraph
    listing the command-line flags `--no-cheating` refuses (`rust_verify/src/config.rs`);
    it fits `pr-is-core-no-cheating`, which changes that list.
- **Align vstd's specs with rustlib's**: rustlib side, high-priority items 1, 20 and 21.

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
    The docs of what `--no-cheating` with `--is-core` trusts are in the guide (`tcb.md`, "Verifying `core`"),
    including the remaining gaps: untrusted spec impls supplying functions that trusted axioms constrain,
    and exec bodies under trusted specs relying on rustlib's exec check (rustlib item 25).
19. **Reviewing `tcb-extraction`: render trusted items generated by crate-local macros**
    (`IS_CORE_NO_CHEATING.md` §4, "Snapshot tool").
    `verus-trust-audit` stops with an error at any trusted item whose span comes from an expansion (`render_node`, `src/lib.rs`),
    so no snapshot is produced.
    Both rustlib (`is_power_of_two` / `to_ne_bytes` in `uint_impl!`) and vstd (`atomic.rs`, `std_specs/num.rs`) have such items,
    and vstd keeps its macros.
    The macros get marked `#[verus::trusted]` (which `--emit-trust-manifest` requires), so their full definitions are in the snapshot.
    Fix: render each such item as a reference to its macro's definition plus the invocation that produced it,
    from the manifest's `call_site` (recorded, but not read by the renderer; only the nearest invocation is recorded).

## rustlib side

### High priority: align vstd's specs with rustlib's

1. **Cfg out all of vstd's `assume_specification`s in the rustlib build**:
   get rustlib to the point where every `assume_specification` (and external type/trait spec) that vstd builds under `verus_verify_core`
   can be gated with `#[cfg(not(verus_verify_core))]`,
   so that rustlib's own specs (verified, or trusted in rustlib) are the only specs for core items.
   For each one still built, add the spec in rustlib (verify it, or mark it `#[verus::trusted]`) and gate vstd's.
   rustlib's spec should be equivalent to vstd's.
   This is the rustlib PR that goes with the vstd cfg-outs PR (verus item 15).
   Already gated during the Rust 1.100 update: `std_specs::{nonzero, bits, char, ptr}` (whole modules)
   and the `core::cmp::{min, max, min_by, max_by, min_by_key, max_by_key}` specs in `std_specs/cmp.rs`.
   `core_special_setup.rs`'s `test_is_core` stands in for rustlib by declaring what the gating removes
   (`Option`, `Result`, `Deref` / `DerefMut`, `ZeroablePrimitive`, `NonZero` and its `View`, `Tracked`'s `Deref` impls);
   gating more of vstd may require adding more there.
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
26. **Mark unchecked specs on items with built-in meaning `#[verus::trusted(spec)]`** (`IS_CORE_NO_CHEATING.md` §4):
    raw-pointer `lt` / `le` / `gt` / `ge` (`core/src/ptr/const_ptr.rs`, `mut_ptr.rs`), whose bodies Verus checks as calls to themselves,
    and `eq` / `ne` once vstd's `ptr_specs.rs` specs are cfg'd out.
    Then audit §1's "not yet checked" rows (`PartialEq` / `Eq` / `PartialOrd` / `Ord`, `Vec`, `Debug`, `Hash`, `Default`, `Any`, slice `Sealed`)
    for other specs Verus uses unchecked.
    Also the trusted closure of the embedded vstd:
    core traits and types it reaches `#[verus::trusted]` (`Iterator`, `From`, `Fn`, ops traits, adapter types, ...; their methods are only `trusted(spec)`),
    functions it reaches `#[verus::trusted(spec)]` (`mem::swap`, `mem::forget`, slice `len`, `MaybeUninit::assume_init`,
    `RangeBounds::start_bound` / `end_bound`, `Into::into`, `TryInto::try_into`).
    A trusted claim about a specific default method (e.g. vstd's `map_postcondition` about `Iterator::map`) needs that method marked `trusted(spec)`.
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

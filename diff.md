Categories are from `git diff main...HEAD` after merging main at 6760bfc46 (2026-11-21).
Main has since moved on (to cc615f27c); see "Before building PR branches" below.

Update other vstd files from raw ptr overhaul (e.g., `MemContents` -> `TypedValue`):
- `examples/cells.rs`
- `examples/doubly_linked.rs`
- `examples/even_cell.rs`
- `examples/rfmig_script.rs`
- `examples/state_machines/tutorial/pcell_example.rs`
- `examples/statics.rs`
- `source/rust_verify_test/tests/cell_lib.rs`
- `source/rust_verify_test/tests/exec_spec_unverified.rs` (1 test `#[ignore]`d in PR 8's commit 2; ported in commit 3)
- `source/rust_verify_test/tests/exec_spec_verified.rs` (2 tests `#[ignore]`d in PR 8's commit 2; ported in commit 3)
- `source/rust_verify_test/tests/raw_ptrs.rs`
- `source/rust_verify_test/tests/syntax_attr.rs`
- `source/vstd/atomic.rs` (`from_ptr_*` specs: `is_init` -> `is_valid` + `wf()`; the cfgs go in "Add cfg")
- `source/vstd/cell.rs`
- `source/vstd/cell/pcell_maybe_uninit.rs`
- `source/vstd/contrib/exec_spec/mod.rs` (`mem_contents.rs` commented out in PR 8's commit 2; ported as `typed_value.rs` in commit 3)
- `source/vstd/simple_pptr.rs`
- `source/vstd/std_specs/alloc.rs`
- `source/vstd/std_specs/maybe_uninit.rs`

Iterator specs (`pr-vstd-iter-specs`; commits d6d7e5f5d and cd9411d0f's `VerusForLoopWrapper` part):
- `source/vstd/std_specs/iter.rs`:
  - `ExIterator`: trusted `count`, `last`, `next_chunk` and `__iterator_get_unchecked`
    (the last two under `cfg(verus_verify_core)`), and `ExTrustedRandomAccessNoCoerce` (under `cfg(verus_verify_core)`)
  - `VerusForLoopWrapper::next`: two new `ensures` (`iter_state_preserved!`, `decreases_to!` on `iter.decrease()`)
- `source/vstd/std_specs/array.rs`: `ExArrayIntoIter` (for `next_chunk`'s return type)

Miscellaneous:
- `source/builtin/src/lib.rs`:
  - Rearrange cfgs to apply `not(verus_verify_core)` to some of them.
  - Make `Tracked` and `Ghost` `?Sized`.
- `source/rust_verify_test/tests/core_special_setup.rs`
  - Add assume_specs in test for cfg'd out definitions
  - TODO: make sure they match rustlib defs

Cheat-checking:
- On main as of cc615f27c ("Add support for nuanced no-cheating policies", #2568),
  including `enum_synthesize.rs`, `syntax.rs` (with the bare-`vstd` loop-desugaring fix),
  `no_cheating.rs` and `assumptions_allowed` in `well_formed.rs`.
- At the next merge, take main's version of `well_formed.rs`'s cheat-checking code.
  This drops the branch-only exemption letting `assumptions_allowed` functions use
  `#[verifier::assume_compatibility_with_trait_spec]` under `--no-cheating` (unused in vstd and rustlib).

Shadow data
(original PR, PR adding proof support, my soundness fixes):
- `source/builtin/src/lib.rs`:
- `source/rust_verify/src/attributes.rs`
- `source/rust_verify/src/automatic_derive.rs` (`has_shadow_data`)
- `source/rust_verify/src/fn_call_to_vir.rs`
- `source/rust_verify/src/rust_to_vir_base.rs`
- `source/rust_verify/src/rust_to_vir_expr.rs`
- `source/rust_verify/src/rust_to_vir_func.rs`
- `source/rust_verify/src/trait_conflicts.rs`
- `source/rust_verify/src/verus_items.rs` (`ShadowData`)
- `source/rust_verify_test/tests/shadow_data.rs`
- `source/vir/src/ast.rs`
- `source/vir/src/ast_to_sst.rs`
- `source/vir/src/ast_to_sst_crate.rs`
- `source/vir/src/ast_to_sst_func.rs`
- `source/vir/src/ast_util.rs`
- `source/vir/src/bitvector_to_air.rs`
- `source/vir/src/context.rs`
- `source/vir/src/datatype_to_air.rs`
- `source/vir/src/def.rs`
- `source/vir/src/expand_errors.rs`
- `source/vir/src/heuristics.rs`
- `source/vir/src/interpreter.rs`
- `source/vir/src/lib.rs`
- `source/vir/src/modes.rs`
- `source/vir/src/patterns.rs`
- `source/vir/src/poly.rs`
- `source/vir/src/prelude.rs`
- `source/vir/src/printer.rs`
- `source/vir/src/prune.rs`
- `source/vir/src/recursion.rs`
- `source/vir/src/recursive_types.rs` (`Primitive::ShadowData`)
- `source/vir/src/resolution_types.rs`
- `source/vir/src/resolve_axioms.rs`
- `source/vir/src/shadow_data.rs`
- `source/vir/src/sst.rs`
- `source/vir/src/sst_elaborate.rs`
- `source/vir/src/sst_to_air.rs`
- `source/vir/src/sst_to_air_func.rs`
- `source/vir/src/sst_util.rs`
- `source/vir/src/sst_vars.rs`
- `source/vir/src/sst_visitor.rs`
- `source/vir/src/triggers.rs`
- `source/vir/src/triggers_auto.rs`
- `source/vstd/std_specs/iter.rs` (`cfg_attr(verus_verify_core, verifier::shadow_data)` on `next`)

Support for `mut_ref_ptr` and fix mut ref permissions
(should just be from those two commits):
- `source/builtin/src/lib.rs`
- `source/rust_verify/src/erase.rs` (`MutRefPtr`)
- `source/rust_verify/src/fn_call_to_vir.rs`
- `source/rust_verify/src/rust_to_vir_expr.rs`
- `source/rust_verify/src/verus_items.rs` (`SpecPtrAddr`, `MutRefPtr`)
- `source/rust_verify_test/tests/mut_refs_ptrs.rs`
- `source/vir/src/ast.rs`
- `source/vir/src/ast_simplify.rs`
- `source/vir/src/ast_to_sst.rs`
- `source/vir/src/ast_visitor.rs`
- `source/vir/src/bitvector_to_air.rs`
- `source/vir/src/closures.rs`
- `source/vir/src/def.rs`
- `source/vir/src/early_exit_cf.rs`
- `source/vir/src/heuristics.rs`
- `source/vir/src/interpreter.rs`
- `source/vir/src/modes.rs`
- `source/vir/src/patterns.rs`
- `source/vir/src/poly.rs`
- `source/vir/src/prelude.rs`
- `source/vir/src/prune.rs`
- `source/vir/src/resolution_inference.rs`
- `source/vir/src/sst_to_air.rs`
- `source/vir/src/sst_util.rs`
- `source/vir/src/triggers.rs`
- `source/vir/src/triggers_auto.rs`

Workaround (do NOT add to main):
- `source/rust_verify/src/attributes.rs`: `rustc_nonnull_optimization_guaranteed`
  and `rustc_layout_scalar_valid_range_start/end` in `RUSTC_ATTRS_OK_TO_IGNORE`

Delete `SharedReference`:
- `source/rust_verify/src/verus_items.rs`

TODO: update tests to match new raw_ptr
(mostly done in #3577; `mem_contents.rs` and the 3 ignored `exec_spec` tests are PR 8's commit 3)

Already on main after the merge:
- `source/rust_verify_test/tests/traits.rs`, `source/vir/src/traits.rs`
- iterator tests (`iterators.rs`, `loops.rs`, `seqs.rs`)
- `source/vstd/invariant.rs`, `source/vstd/cell/pcell.rs`
- `Seq::tracked_borrow_mut`

Unsure:
- `source/vstd/Cargo.lock`

Arithmetic:
- `source/vstd/arithmetic/div_mod.rs`
- `source/vstd/arithmetic/power2.rs`

Endian:
- `source/vstd/endian.rs`

Other proved lemmas:
- `source/vstd/bits.rs`: `nat_count_ones` (moved from `std_specs/bits.rs`; no re-export), `lemma_nat_count_ones_pos`, `lemma_nat_count_ones_is_pow2`
  (replaces verify-rustlib's per-type `count_ones` / `lemma_count_ones_is_pow2` / `group_count_ones_is_pow2` in `wrapping.rs`, which duplicated main's `nat_count_ones` from #3513)
- `source/vstd/utf8.rs`: `is_char_boundary_split`, `valid_utf8_subrange`
- `source/vstd/map.rs`: stronger ensures (`final(self).dom() == key_map.dom()`)
- `source/vstd/resource/impls/map.rs`: two asserts in a proof (from `mut_ref_ptr`, #2518; in PR 4, not 1)
- `source/vstd/resource/impls/seq.rs`: `GhostSubseq::agree_map` flaky-proof fix (main's code; in PR 4, not 1)

Add cfg:
- `source/vstd/atomic.rs`
- `source/vstd/laws_cmp.rs`
- `source/vstd/laws_eq.rs`
- `source/vstd/layout.rs` (only the cfgs; see "Layout axioms")
- `source/vstd/slice.rs` (cfgs, plus `axiom_slice_ext_equal` using `@.len()`)
- `source/vstd/seq.rs`, `source/vstd/set.rs` (`#[deprecated]` → `cfg_attr(not(verus_verify_core), deprecated(..))`; Rust 1.100 update)
- `source/vstd/std_specs/cmp.rs` (`min`, `max`, `min_by`, `max_by`, `min_by_key`, `max_by_key`; Rust 1.100 update)
- `source/vstd/std_specs/core.rs` (`Deref`, `Index`, `Option`, `Result`)
- `source/vstd/std_specs/mod.rs` (`char`, `ptr`, `nonzero`; `bits` is in PR 1c; Rust 1.100 update)
- `source/vstd/std_specs/option.rs`
- `source/vstd/std_specs/result.rs`
- `source/vstd/std_specs/slice.rs`
- `source/vstd/std_specs/vec.rs`
- `source/vstd/std_specs/vecdeque.rs`
- `source/vstd/vstd.rs` (`simple_pptr`, `group_nonzero_axioms`, `group_iter_axioms`; `group_bits_axioms` is in PR 1c)

`--is-core` compiler fixes (Rust 1.100 update, uncommitted):
- `source/rust_verify/src/rust_to_vir.rs`: allow `extern crate self as core;` in core (main's #3279 reserves `core` as an `extern crate` alias)
- `source/rust_verify/src/rust_to_vir_expr.rs`: allow `enum as usize` discriminants above `u32::MAX` (PR 7a)
- `source/rust_verify/src/config.rs`: allow `--no-cheating` with `--is-core` / `--is-stdlib-outside-of-core` (disallowed by #3392)

Layout axioms (`source/vstd/layout.rs`, beyond the cfgs):
- `layout_for_val_is_valid` takes `&V` instead of `Tracked<&V>` (API change)
- new axiom `layout_of_sized`
- `layout_of_str` (non-core) specifies `spec_size_of_val` from the bytes
- new axiom: a pointer to an unsized type is its metadata plus a `usize` ("unstable assumption")

New axioms outside raw_ptr:
- `source/vstd/std_specs/control_flow.rs`: `spec_from_from_spec` (`admit()`, in `group_control_flow_axioms`)
- `source/vstd/modes.rs`, `seq.rs`, `slice.rs`, `type_representation.rs`, `transmute.rs`, layout (above)
Delete before merge:
- `raw_ptr_old.rs`
- `raw_ptr_popl.rs`

# Proposed PR series into main (preliminary)

Build each PR branch from post-merge verify-rustlib (file subsets / cherry-picks).
`builtin/src/lib.rs` hunks are split by hand across PRs 2, 3, 4 and 5.

Before building PR branches: merge main again (cc615f27c or later).
Main's new commits include the no-cheating PR (#2568),
a shadow-variable closure fix (#3585), `CrateId`s robust to phony vstd/core/alloc (#3574)
and the `rustc_hir_typeck` fork, which may touch PRs 2 and 3.

Out of this series:
- Cheat-checking: on main (#2568); the branch-only exemption is dropped at the next merge.
- Iterator examples + `Option::into_iter` spec (37cd71da7): a small standalone PR, or drop (MERGE_TODO verus item 17).
  rustlib doesn't use the spec.
- Delete-before-merge files, `Cargo.lock` (probably drop).
  The workaround's replacement is PR 11.
- Branch-only docs: `diff.md`, `MERGE_TODO.md`, `MERGE_DECISIONS.md`, `ITER_NO_UNWIND.md`, `IS_CORE_NO_CHEATING.md`, `UPSTREAM_REPORTS.md`.

**Merged:** 1a, 6a, 6c, 7a, 7b.
**Opened as PRs:** 1b, 1c, 3, 4, 5, 6b, 7c, 10 (all reviewable).
Still to open: 2, 8, 9, 11.
verify-rustlib-update-1.100.0 and rustlib match all of these PRs' current versions as of 2026-12-04
(see "Bring verify-rustlib in line with the opened PRs" below).

1. Proved lemmas (three independent PRs):
   - 1a. Small lemmas (`pr-vstd-misc-lemmas`): `div_mod.rs`, `power2.rs`, `utf8.rs`, `map.rs`.
   - 1b. Endian (`pr-vstd-endian`): `endian.rs`.
   - 1c. `count_ones` (`pr-vstd-count-ones`): `nat_count_ones` moves to `bits.rs` (breaking path change), plus two lemmas.
     Also cfgs out `std_specs::bits` and `group_bits_axioms` under `verus_verify_core`,
     which the move makes possible, so PR 2 doesn't depend on 1c.
2. `verus_verify_core` cfgs: `builtin` crate-level feature cfg rearrangement and the "Add cfg" list,
   `core_special_setup.rs` (its `Option`/`Result`/`unwrap`/`len` specs, not its `Tracked` `Deref` impls).
   Also takes `option.rs`'s `#[cfg(not(verus_verify_core))]` on `Option::as_mut` (the other half of #2609; see 1a).
   Independent. Resolve the "match rustlib defs" TODO first.
   `Tracked`'s `Deref`/`DerefMut` cfgs and the test's matching impls go in 5, so 2 and 5 can merge in either order.
   Includes the Rust 1.100 update's cfgs (marked in the "Add cfg" list).
   Also resolve `slice_index_get`'s diagnostic item (commented out in #2634, reason unknown; `SliceIndexGet` is registered but unused):
   it's still commented out on verify-rustlib-update-1.100.0.
   Uncomment it there; if vstd and rustlib core build, PR 2 leaves it as on main, otherwise PR 2 carries the comment-out with a reason.
3. Shadow data (compiler): original PR + proof support + soundness fixes, plus `Iterator::next`'s `shadow_data` cfg_attr.
4. `mut_ref_ptr` + mut ref permission fix (compiler), plus `spec_ptr_addr` in main's `raw_ptr.rs`.
   Whichever of 3/4 lands second rebases (both add a `UnaryOp` variant to the same match arms).
5. `Tracked`/`Ghost: ?Sized` + `modes.rs` axioms (`tracked_ref`, `TrivialOwnership`, `tracked_from_spec`) + `Tracked`'s `Deref` cfgs.
6. vstd specs and axioms needed by 8 (three independent PRs):
   - 6a. Layout axioms (`pr-vstd-layout`): `layout.rs`.
   - 6b. Miscellaneous specs (`pr-vstd-misc-specs`): `control_flow.rs`, `std_specs/core.rs`, `option.rs`, `slice.rs`.
   - 6c. `Seq` borrows (`pr-vstd-seq-borrows`): `seq.rs`.
   Callers of 6b's and 6c's renamed and dropped functions are listed under 8 and 9.
7. `--is-core` compiler fixes (the list above), as three independent PRs, each with its tests,
   so each goes to the author of the rule it loosens.
   Each PR's branch is from main, with that change's commit
   (the combined working branch `pr-is-core-fixes` is deleted).
   - 7a. Large `usize` / `isize` enum discriminants with `global size_of usize == 8`,
     loosens #2770 (Travis): `rust_to_vir_expr.rs`, tests in `integers.rs`.
     In the description, cite #2767, #2783 and #3373 (which reads the target's width for `isize`),
     and explain why the check is the declaration rather than the target:
     rustc's truncation already implies a 64-bit target, and the declaration keeps the value consistent with Verus's `usize` / `isize`.
   - 7b. `extern crate self as core;` in the actual core crate (`CrateId::Core`, identified by its `sized` lang item, as in #3574), loosens #3279 (Daniel Schoepe): `rust_to_vir.rs`, tests in `shadowed_names.rs`.
   - 7c. `--no-cheating` with `--is-core` / `--is-stdlib-outside-of-core`, loosens #3392 (Bryan): `config.rs`, tests in `no_cheating.rs`.
     State why rustlib needs it.
8. Raw pointer overhaul, as one PR with three commits so tests never break (squash-merged, so commit 1 needn't build alone). After 3, 4, 5, 6a–c.
   - Commit 1 (the one reviewers look at): `raw_ptr/`, `SharedReference` deletion, `group_points_to_lemmas` in `vstd.rs`.
     - Excludes `type_representation_implements_encode_decode` and the two
       "borrow `[T]` as one bigger integer" functions in `points_to_ops.rs` (move to 9),
       so `abstract_bytes_encode`/`decode` are uninterpreted here.
       Also drop `points_to_ops.rs`'s `endian` imports (only those two functions use them),
       so 8 doesn't depend on 1b.
     - Prerequisite on verify-rustlib: move `AbstractByte` (+ methods) from `type_representation.rs` to `raw_ptr/abstract_bytes.rs`,
       with `pub use` in `type_representation.rs` so rustlib imports keep working.
   - Commit 2: downstream updates (`MemContents` → `TypedValue` list above: cells, `simple_pptr`, `atomic.rs`,
     `std_specs`, `exec_spec`, examples, tests),
     including main's tests ported to the new API (`atomic_lib.rs`, `std.rs`, `raw_ptrs.rs` `ptr_ref2_lifetime`)
     and the `examples/state_machines/dist_rwlock.rs` proof fix (fragile with the new `group_raw_ptr_axioms`).
     Leaves `exec_spec/mem_contents.rs` commented out in `mod.rs` and its 3 tests `#[ignore]`d (`TODO(raw-ptr-final)`).
   - Commit 3: exec_spec mirror of `TypedValue`:
     `vstd/contrib/exec_spec/mem_contents.rs` → `typed_value.rs` (`ExecMemContents` → `ExecTypedValue`) and its `mod.rs` entry,
     `builtin_macros/src/contrib/exec_spec.rs` (`TypedValue` type mapping, `Tracked(e)` compiles to `e`, error message),
     `docs/guide/src/exec_spec.md`, and the 3 tests un-ignored and ported
     (`exec_spec_verified.rs`'s `test_exec_spec_mem_contents` → `test_exec_spec_typed_value` and `test_exec_spec_pptr_permissions`,
     `exec_spec_unverified.rs`'s `test_exec_spec_unverified_misc_forms`).
   - Callers of 6b's and 6c's renames and removals (done on verify-rustlib-update-1.100.0;
     the `tracked_borrow` calls need `broadcast use group_slice_axioms`, since it requires `s.len()` rather than `s@.len()`):
     - `tracked_slice_index` (dropped) → main's `slice::tracked_borrow`: `raw_ptr/points_to_ops.rs` (2 calls).
     - `Seq::tracked_skip` (dropped; duplicates `tracked_split_at`) → `tracked_split_at`: `raw_ptr/points_to_ops.rs` (1 call).
     - `Seq::tracked_split_borrow_mut` → `tracked_borrow_mut_split` (matches `Map`/`IMap`):
       `raw_ptr/points_to_collections.rs` (3 calls), `raw_ptr/points_to_ops.rs` (1 call).
9. Type representation + transmute: `type_representation.rs`, `transmute.rs` (+ their `vstd.rs` modules), the bridging axiom,
   the two bigger-integer borrow functions (which also use `TrivialOwnership` from 5). After 8 and 1b:
   these and `type_representation.rs`'s `lemma_bytes_to_endian_digits` use 1b's `to_endian_from_digits`,
   `to_big_from_digits_single` and `digit_to_int`, which aren't on main.
   rustlib needs this before building against main.
   - Callers of 6b's renames and removals (done on verify-rustlib-update-1.100.0 and in rustlib):
     - `tracked_slice_index` (dropped) → main's `slice::tracked_borrow`: `type_representation.rs` (1 call).
     - rustlib: `Option::tracked_mut_borrow` → `tracked_borrow_mut` in `alloc/src/raw_vec/mod.rs` (1 call).
10. Iterator specs (`pr-vstd-iter-specs`): the "Iterator specs" list above. Independent.
    New trusted specs: `count`, `last`, `next_chunk`, `__iterator_get_unchecked`.
    Conflicts with main's #3648, which also declares `ExArrayIntoIter` (`accept_recursive_types(T)` vs this PR's `reject_recursive_types(T)`):
    merge main in and drop this PR's copy (`MERGE_TODO.md`, rustlib item 18).
    `Iterator::next`'s `shadow_data` cfg_attr stays in 3;
    without it, the `VerusForLoopWrapper::next` clauses only repeat what `(I::next).ensures` gives.
11. `rustc_nonnull_optimization_guaranteed` (compiler): replaces the workaround in `rust_verify/src/attributes.rs`,
    which puts the attribute in `RUSTC_ATTRS_OK_TO_IGNORE` and so allows it everywhere.
    Instead, special-case it so it's allowed only in specific circumstances
    (rustlib uses it on `NonNull`, `NonZero` and the `std/src/os/` handle types). Independent.

# Bring verify-rustlib in line with the opened PRs (done 2026-12-04)

verify-rustlib-update-1.100.0 and rustlib now match every PR's current version (1a–c, 3, 4, 5, 6a–c, 7a–c, 10),
one commit per PR; the merged ones (1a, 6a, 6c, 7a, 7b) come from their squash commits on main.
Where a file still differs from the PR, it's only by this branch's `verus_verify_core` cfgs (PR 2) or other PRs' hunks.
6b's weaker `spec_from_from_spec` (it also requires `obeys_from_spec()`) needed no rustlib change:
`grow_amortized` still verifies, although `TryReserveError`'s `obeys_from_spec` is `closed`.
When a PR changes in review, bring the change over the same way.

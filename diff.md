Categories are from `git diff origin/main...verify-rustlib-cfg-outs`
(verify-rustlib last merged main at c25b25177; main is now at afca7254c, 2026-12-11).

# PR status

**Merged:** 1a (#3614), 1b (#3615), 1c (#3616), 5 (#3597), 6a (#3593), 6b (#3594), 6c (#3595),
7a (#3643), 7b (#3621), 10 (#3652), 11 (#3675).
Also merged, outside the series: assume attributes on trusted fns under `--no-cheating` (#3677, `pr-no-cheating-assume-attrs`).
**Opened, not merged:** 3 (shadow data: #2561 is authoritative, `pr-shadow-data` defers to it), 4 (`pr-mut-ref-ptr`), 7c (`pr-is-core-no-cheating`).
**Still to open:** 2 (cfg-outs), 8, 9.

The rest of 7c (below) was brought over to `pr-is-core-no-cheating` on 2026-12-11/12,
adapted to its older base (no `attributes.rs` / `rust_to_vir_impl.rs` callers of `effective_trust` there yet;
they need `ctxt` after merging main, and the guide's refused-flags list needs main's `--no-check-drops`).
It's split into commits: trust in one place (52044af5c), the error message (c7e60d915),
the vstd / verus_builtin checks (025d4ddb5), and the `--cfg` ban (staged as uncommitted changes, 2026-12-12).
Built with 0 errors; `no_cheating`, `no_cheating_assumptions` and `core_special_setup` tests pass.
Design and the flag-vs-crate-ID decision: `IS_CORE_NO_CHEATING.md` §4–5.

At the next merge of main (afca7254c), main brings, besides the merged PRs:
- #3339 (specialization graph for default-method inheritance):
  touches `rust_to_vir_impl.rs`, `well_formed.rs`, `option.rs` (`clone_from` spec) and `std.rs`'s `clone_from` tests.
- #3642: a paragraph in `docs/guide/src/tcb.md` on macros that generate assumptions
  (keep it alongside 7c's paragraph).
- `vir/src/pin_new_unchecked.rs` is newer than PRs 3 and 4's bases:
  3 (`ReadKind::ImmutBor { .. }`) and 4 (`ExprX::BorrowMut(place, _)`) each need to update it when they merge main.

# Categories

Update other vstd files from raw ptr overhaul (e.g., `MemContents` -> `TypedValue`) (PR 8):
- `examples/cells.rs`
- `examples/doubly_linked.rs`
- `examples/even_cell.rs`
- `examples/rfmig_script.rs`
- `examples/state_machines/tutorial/pcell_example.rs`
- `examples/statics.rs`
- `source/docs/guide/src/reference-types.md` (`Provenance` link)
- `source/rust_verify_test/tests/cell_lib.rs`
- `source/rust_verify_test/tests/exec_spec_unverified.rs` (1 test `#[ignore]`d in PR 8's commit 2; ported in commit 3)
- `source/rust_verify_test/tests/exec_spec_verified.rs` (2 tests `#[ignore]`d in PR 8's commit 2; ported in commit 3)
- `source/rust_verify_test/tests/raw_ptrs.rs`
- `source/rust_verify_test/tests/syntax_attr.rs`
- `source/vstd/atomic.rs` (`from_ptr_*` specs: `is_init` -> `is_valid` + `wf()`; the cfgs go in "Add cfg")
- `source/vstd/cell.rs`
- `source/vstd/cell/pcell_maybe_uninit.rs`
- `source/vstd/contrib/exec_spec/mod.rs` (`mem_contents.rs` commented out in PR 8's commit 2; ported as `typed_value.rs` in commit 3)
- `source/vstd/raw_ptr/ptr_specs.rs`: the `addr` cfg and the comments on `eq`'s specs (from the cfg-outs commit 54a35e929)
- `source/vstd/simple_pptr.rs`
- `source/vstd/std_specs/alloc.rs`
- `source/vstd/std_specs/maybe_uninit.rs` (the cfgs go in "Add cfg")

`VerusForLoopWrapper::next`'s two new `ensures` (`iter_state_preserved!`, `decreases_to!` on `iter.decrease()`)
in `source/vstd/std_specs/iter.rs`:
not in #3652 (PR 10, merged), nor on any PR branch (added in cd9411d0f, which is only on verify-rustlib).
They go in a small iterator PR after #2561 (shadow data) merges, with `Iterator::next`'s `shadow_data` cfg_attr:
shadow-data functions get no `call_ensures` axioms, so in rustlib `(I::next).ensures` gives the caller nothing.

Miscellaneous (PR 2):
- `source/builtin/src/lib.rs`: rearrange cfgs to apply `not(verus_verify_core)` to some of them.
- `source/rust_verify_test/tests/core_special_setup.rs`
  - Add assume_specs in test for cfg'd out definitions
  - TODO: make sure they match rustlib defs

`--is-core` with `--no-cheating` (PR 7c; `IS_CORE_NO_CHEATING.md` §4):
- `source/rust_verify/src/config.rs`: allow `--is-core` / `--is-stdlib-outside-of-core` (on the PR branch);
  reject `--cfg` and `@file` arguments with `--is-core` (709400351, 584bc15cd)
- `source/rust_verify/src/context.rs`: `embedded_verus_modules` cache (7b6d320b3)
- `source/rust_verify/src/no_cheating.rs`:
  `is_vstd_in_core` (trust only the top-level `mod vstd` / `mod verus_builtin`, pinned to Verus's own source),
  `check_embedded_verus_modules`, `check_verus_diagnostic_items` (7b6d320b3);
  `effective_trust` takes the context instead of `tcx`, and trusts the embedded modules (from #3681)
- `source/rust_verify/src/no_cheating.rs`: the closure error names the untrusted item (861744174)
- callers of `effective_trust(ctxt, ..)`: `attributes.rs`, `rust_to_vir_adts.rs`, `rust_to_vir_func.rs`, `rust_to_vir_impl.rs`
- `source/vir/src/well_formed.rs`: `assumptions_allowed` drops the name-based `CrateId::Core` case
  (the embedded modules get `no_cheating_trusted` from `rust_verify` instead)
- `source/rust_verify_test/tests/no_cheating.rs`, `source/rust_verify_test/tests/common/mod.rs` (no `--cfg verus_no_vstd` with `--is-core`)
- `source/docs/guide/src/tcb.md`: the paragraph listing the flags `--no-cheating` refuses

Shadow data
(original PR, PR adding proof support, my soundness fixes) (PR 3):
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

Support for `mut_ref_ptr` and fix mut ref permissions
(should just be from those two commits) (PR 4):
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
- `source/vstd/resource/impls/map.rs`: two asserts in a proof
- `source/vstd/resource/impls/seq.rs`: `GhostSubseq::agree_map` flaky-proof fix (main's code)

Delete `SharedReference` (PR 8):
- `source/rust_verify/src/verus_items.rs`

TODO: update tests to match new raw_ptr
(mostly done in #3577; `mem_contents.rs` and the 3 ignored `exec_spec` tests are PR 8's commit 3)

Unsure:
- `source/vstd/Cargo.lock`

Add cfg (PR 2):
- `source/vstd/array.rs` (`as_slice`)
- `source/vstd/atomic.rs`
- `source/vstd/float.rs` (`clone` for `f32` / `f64`)
- `source/vstd/function.rs` (comment only: why it's all built under `verus_verify_core`)
- `source/vstd/laws_cmp.rs`
- `source/vstd/laws_eq.rs`
- `source/vstd/layout.rs` (`size_of`, `align_of`, `size_of_val`, `align_of_val`)
- `source/vstd/slice.rs` (`len`, `is_empty`, `SliceIndex`, plus `axiom_slice_ext_equal` using `@.len()`)
- `source/vstd/seq.rs`, `source/vstd/set.rs` (`#[deprecated]` → `cfg_attr(not(verus_verify_core), deprecated(..))`; Rust 1.100 update)
- `source/vstd/string.rs` (drops the `ExRange` import)
- `source/vstd/std_specs/`: `array.rs`, `borrow.rs`, `clone.rs`, `cmp.rs`, `control_flow.rs`, `convert.rs`, `core.rs`,
  `default.rs`, `fmt.rs`, `iter.rs` (adapter types; comments on the spec-extension traits and axioms kept),
  `manually_drop.rs`, `maybe_uninit.rs`, `num.rs`, `ops.rs`, `option.rs`, `pin.rs`, `range.rs`, `result.rs`,
  `slice.rs`, `vec.rs`, `vecdeque.rs`
- `source/vstd/std_specs/mod.rs` (`atomic`, `task`, `char`, `ptr`, `nonzero`)
- `source/vstd/vstd.rs` (`simple_pptr`, `group_nonzero_axioms`, `group_iter_axioms`)

New axioms outside raw_ptr (the rest merged with 5, 6a–c):
- `source/vstd/type_representation.rs`, `source/vstd/transmute.rs` (PR 9)

Delete before merge:
- `raw_ptr_old.rs`
- `raw_ptr_popl.rs`

Branch-only docs:
`diff.md`, `MERGE_TODO.md`, `MERGE_DECISIONS.md`, `ITER_NO_UNWIND.md`, `IS_CORE_NO_CHEATING.md`, `UPSTREAM_REPORTS.md`,
`CFG_OUTS_LOG.md`, `CFG_OUTS_SUMMARY.md`, `NATIVE_RAW_PTRS_COMPAT.md`, `NO_CHEATING_LOG.md`,
`PRUNE_EXTENSION_PANIC.md`, `RUSTC_ATTRS_SOUNDNESS.md`.

# PR series into main

Build each PR branch from verify-rustlib (file subsets / cherry-picks).
`builtin/src/lib.rs` hunks are split by hand across PRs 2, 3 and 4.

Out of this series:
- Iterator examples + `Option::into_iter` spec (37cd71da7): a small standalone PR, or drop (MERGE_TODO verus item 17).
  rustlib doesn't use the spec.
- Delete-before-merge files, `Cargo.lock` (probably drop).
- Branch-only docs (above).

1. Proved lemmas: 1a (#3614), 1b endian (#3615), 1c `count_ones` (#3616). Merged.
2. `verus_verify_core` cfg-outs (with rustlib's sync-specs PR; `IS_CORE_NO_CHEATING.md` §4):
   `builtin` crate-level feature cfg rearrangement and the "Add cfg" list,
   `core_special_setup.rs` (its `Option`/`Result`/`Deref`/`NonZero`/`unwrap`/`len` declarations).
   Cfgs out every `assume_specification`, external type spec and external trait spec under `verus_verify_core`,
   keeping only `std_specs`' spec-extension traits and their axioms.
   `raw_ptr/ptr_specs.rs`'s cfg goes in 8.
   Resolve the "match rustlib defs" TODO first;
   `core_special_setup.rs`'s `test_is_core` fails since the cfg-outs (MERGE_TODO verus item 15).
   Also resolve `slice_index_get`'s diagnostic item (commented out in #2634, reason unknown; `SliceIndexGet` is registered but unused):
   uncomment it; if vstd and rustlib core build, PR 2 leaves it as on main, otherwise PR 2 carries the comment-out with a reason.
3. Shadow data (compiler): #2561 is the authoritative PR; where it differs from `pr-shadow-data`, #2561's choices win.
   `pr-shadow-data` (original PR + proof support + soundness fixes) only feeds it.
   Followed by a small iterator PR (after #2561 merges):
   `Iterator::next`'s `shadow_data` cfg_attr and `VerusForLoopWrapper::next`'s two `ensures` (`std_specs/iter.rs`).
4. `mut_ref_ptr` + mut ref permission fix (compiler), plus `spec_ptr_addr` in main's `raw_ptr.rs`.
   Whichever of 3/4 lands second rebases (both add a `UnaryOp` variant to the same match arms).
5. `Tracked`/`Ghost: ?Sized` + `modes.rs` axioms (#3597). Merged.
6. vstd specs and axioms needed by 8: 6a layout (#3593), 6b misc specs (#3594), 6c `Seq` borrows (#3595). Merged.
   Callers of 6b's and 6c's renamed and dropped functions are listed under 8 and 9.
7. `--is-core` compiler fixes: 7a discriminants (#3643) and 7b `extern crate self as core` (#3621) merged.
   - 7c. `--no-cheating` with `--is-core` / `--is-stdlib-outside-of-core`, loosens #3392 (Bryan):
     the "`--is-core` with `--no-cheating`" list above.
     State why rustlib needs it.
     Goes with rustlib's built-in-specs PR (`trusted(spec)` on pointer comparison; rustlib item 26).
8. Raw pointer overhaul, as one PR with three commits so tests never break (squash-merged, so commit 1 needn't build alone). After 3 and 4.
   - Commit 1 (the one reviewers look at): `raw_ptr/`, `SharedReference` deletion, `group_points_to_lemmas` in `vstd.rs`.
     - Excludes `type_representation_implements_encode_decode` and the two
       "borrow `[T]` as one bigger integer" functions in `points_to_ops.rs` (move to 9),
       so `abstract_bytes_encode`/`decode` are uninterpreted here.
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
   - Callers of 6b's and 6c's renames and removals
     (the `tracked_borrow` calls need `broadcast use group_slice_axioms`, since it requires `s.len()` rather than `s@.len()`):
     - `tracked_slice_index` (dropped) → main's `slice::tracked_borrow`: `raw_ptr/points_to_ops.rs` (2 calls).
     - `Seq::tracked_skip` (dropped; duplicates `tracked_split_at`) → `tracked_split_at`: `raw_ptr/points_to_ops.rs` (1 call).
     - `Seq::tracked_split_borrow_mut` → `tracked_borrow_mut_split` (matches `Map`/`IMap`):
       `raw_ptr/points_to_collections.rs` (3 calls), `raw_ptr/points_to_ops.rs` (1 call).
9. Type representation + transmute: `type_representation.rs`, `transmute.rs` (+ their `vstd.rs` modules), the bridging axiom,
   the two bigger-integer borrow functions (which also use `TrivialOwnership` from 5). After 8.
   rustlib needs this before building against main.
   - Callers of 6b's renames and removals (done on verify-rustlib and in rustlib):
     - `tracked_slice_index` (dropped) → main's `slice::tracked_borrow`: `type_representation.rs` (1 call).
     - rustlib: `Option::tracked_mut_borrow` → `tracked_borrow_mut` in `alloc/src/raw_vec/mod.rs` (1 call).
10. Iterator specs (#3652). Merged, without `VerusForLoopWrapper::next`'s `ensures` (they follow #2561; see 3).
11. `rustc_nonnull_optimization_guaranteed` (#3675). Merged; the branch's workaround is gone.

verify-rustlib-update-1.100.0 (now merged into verify-rustlib, #3681) and rustlib matched every opened PR's version as of 2026-12-04,
7c was brought over on 2026-12-11.
When a PR changes in review, bring the change over the same way.

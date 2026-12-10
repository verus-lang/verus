# cfg-outs / sync-specs handoff (2026-12-07, session 3)

Previous note: /private/tmp/claude-503/s/085970910356/scratchpad/cfg_outs_log.md (conventions, earlier table).
Previous comparison: /private/tmp/claude-503/s/852574710402/scratchpad/spec_compare.md.
All changes uncommitted (verus `verify-rustlib-cfg-outs`, rustlib `sync-specs`).
Build: `/Users/estang/verus/source/tools/build-rustlib-core.sh` in background,
then grep -n -E "cannot use [a-z]+ |^error|^ *--> |panicked|missing trait" <output>.

## SESSION 5 (supersedes "SESSION 4 END STATE" below)
- Sweep done: no core spec left built in vstd under verus_verify_core except the KEPT list, extension traits,
  verus_builtin targets (ExInteger, ExSpecOrd, ExStructural, function.rs, ExIeeeFloatCast, Tracked/Ghost clone) and axiom groups.
  Files checked: every file with spec items; char/bits/ptr/nonzero/atomic/default/task are whole-module gated;
  process/hash/future need std; alloc-feature items aren't built (vstd is built once, inside core, without `alloc`).
  std_specs/slice.rs items at 47-415, 443-505, 683-975 sit in gated verus! blocks.
  raw_ptr_old.rs / raw_ptr_popl.rs not built.
- make alloc needed Option::map and ManuallyDrop::new:
  - Option::map: verified in verus_impl! (option.rs), vstd's spec with `a.unwrap()` -> `spec_unwrap(self)`; trusted(spec).
  - ManuallyDrop::new: trusted assume_spec in the struct's verus! block (manually_drop.rs), target trusted(spec).
    Not verifiable: `res@` goes through vstd's uninterp `view_ref`, unconnected to the now-transparent field (FLAG, like RangeInclusive).
- make core: 0 errors after these.
- make alloc then failed in raw_vec (4 errors, `X.into()` to TryReserveError): vstd's blanket `<T as Into<U>>::into`
  (call_ensures(U::from, ...)) was gated. Mentions From, and rustlib's blanket impl is a const impl -> UN-GATED in vstd
  with "Built under verus_verify_core too" comment (convert.rs). Add to KEPT list.
- verusfmt: vstd files already clean; rustlib formatted with --verus-only (intrinsics.rs, marker.rs, control_flow.rs, range.rs, option.rs);
  verusfmt panics on mem/maybe_uninit.rs (`union`), left as is.
- FINAL: make core 0 errors, make alloc 0 errors (after formatting).
- Deliverables + DECISIONS FOR USER: `CFG_OUTS_SUMMARY.md` (repo root).

## USER DIRECTION (this session)
- No `specs/std_specs/` directory in rustlib. Put the `verus!` macro directly around the real item.
  Moved the old dir to /private/tmp/claude-503/s/338879560606/scratchpad/rustlib_std_specs_removed (not deleted; removed from specs/mod.rs).
- Fallbacks used (FLAG to user):
  - `const trait` / `const impl` / `auto trait` can't be parsed by `verus!` (syn ItemTrait has no constness):
    external trait spec placed next to the trait in its own file (Clone, TrivialClone, FnOnce/FnMut/Fn, Freeze, Hash, Hasher).
  - Fns whose bodies can't be verified: trusted `assume_specification` next to the fn in its own file
    (mem::swap in mem/mod.rs; MaybeUninit new/uninit/assume_init/_ref/_mut in maybe_uninit.rs),
    NOT external_body (CLAUDE.md rule). Alternative: wrap with external_body.
  - Intrinsics without bodies stay in specs/intrinsics.rs (unreachable, cold_path; as `assume` already is).
- Types with derives can't be external_body inside verus! (derived impls read fields).
  So Pin, ManuallyDrop, Enumerate/Filter/Map/Rev/Skip/Take/Zip, TryFromIntError, IntErrorKind are transparent verified types
  (vstd's were external_body = opaque). Fields are private (Filter/Map `iter` is pub(crate)). Difference to report.
  MaybeUninit (union, derive(Copy) only) keeps external_body.
  Non-lang-item types not marked trusted (like Ordering); lang items keep trusted.

## Kept built in vstd (trust-closure rule), list for user
- ExArrayIntoIter (prev decision), fmt.rs except ExError (prev decision + ExArgument, rt::Argument::new_*/new_debug_noop/from_usize, arguments_new, same reason)
- NEW: ExIntoIterator + `<I as IntoIterator>::into_iter` (iter.rs): mention `Iterator`; marking Iterator trusted pulls all its default methods into the closure.
- verus_builtin targets: ExInteger, ExSpecOrd, ExStructural, function.rs, float.rs ExIeeeFloatCast(?)

## rustlib additions this session
fmt::Error in verus!; Result::unwrap verified in verus_impl! + spec_unwrap, unwrap_failed external_body requires false (Option precedent);
Pin/ManuallyDrop/MaybeUninit in verus!; MaybeUninit assume_specs; mem::swap assume_spec; ExFnOnce/ExFnMut/ExFn (function.rs), Fn/FnMut marked trusted;
ExClone, ExTrivialClone (clone.rs), TrivialClone trusted; Copy in verus! (needed: dyn compat check panics without Copy);
TryFromIntError + IntErrorKind in verus!; iterator adapters in verus!; Pointee in verus!; ExFreeze (marker.rs); ExHasher, ExHash (hash/mod.rs);
Option::spec_unwrap_or gets `where T: Destruct` (when_used_as_spec bound match).

## vstd gating this session
iter.rs ExMap/ExRev/ExSkip/ExTake/ExZip; un-gated ExIntoIterator + into_iter (comment added); comments on kept ExArrayIntoIter, fmt.rs.

## Also added after the list above
ExDestruct (marker.rs, next to Destruct), Tuple in verus! (marker.rs), ExThin (metadata.rs), Pin uses
reject_recursive_types_in_ground_variants(Ptr) (accept_recursive_types fails without external_body: difference to report).

## Session 4 progress
- Residual: rustlib ExResidual failed trust closure (TryType: Try -> Try, FromResidual, ControlFlow).
  Reverted; vstd ExResidual un-gated with comment (kept-in-vstd list, like ExIntoIterator).
- MetaSized wrapped in verus! (marker.rs): fixed Borrow/Iterator/RangeBounds lifetime errors.
- Pointee: verus! wrap gave lifetime errors (`<Self as Pointee>::Metadata: Freeze` in Thin dummy);
  switched to ExPointee external trait spec (with `+ Sized`) next to ExThin in metadata.rs.
  -> lifetime check passes; then 7 verification errors, all from `?` (Try specs gated).
- Try specs: `const impl`s, so trusted assume_specifications next to them (option.rs, result.rs, control_flow.rs).
  Exact signatures need `<_ as Try>::` projections, so marked Try, FromResidual, Residual `#[verus::trusted]`
  (trait decls, no default bodies; ControlFlow already trusted) -- FLAG. ExResidual moved back to rustlib (try_trait.rs), vstd gated.
  Target paths written `<X as ops::Try>::branch` (trait not in scope). Impl methods marked trusted(spec).
  Option::from_residual uses `is None` (vstd: is_none(), verified-not-trusted in rustlib) -- comparison note.
  Result::from_residual kept in vstd (mentions From; From untrusted, ExFrom has extension) -> kept-in-vstd list.
- BUILD: make core passes, 0 errors (session 4).
- num.rs: int clone/eq/ne/cmp/partial_cmp/lt/le/gt/ge gated; rustlib needs none (core passes). Note for table: no rustlib replacement.
- cmp.rs: gated ExEq, ExAssertParamIsEq, bool/char/f32/f64/&A impl specs. rustlib: ExEq (trusted ext spec next to Eq),
  AssertParamIsEq in verus! (transparent, accept_recursive_types(T), like AssertParamIsClone). core passes.
  The primitive impl specs got no rustlib replacement (unused in core).
- range.rs: gated 7 types, Range/RangeInclusive contains, RangeInclusive is_empty/new.
  rustlib range.rs: RangeFull/Range/RangeFrom/RangeTo/RangeInclusive/RangeToInclusive/Bound in verus! (transparent;
  vstd RangeInclusive was external_body; its uninterp view stays unconnected to fields -- FLAG), vstd recursion attrs kept.
  RangeInclusive marked trusted (Range already was). Trusted assume_specs for the 4 fns (targets trusted(spec)).
  KEPT in vstd: Range::next (Iterator), RangeBounds impl specs (RangeBounds default `contains` body) -- comments added.
  Removed unused `ExRange` imports in vstd string.rs, std_specs/slice.rs. core passes.
- borrow.rs: nothing (38/46 are alloc items; ExBorrow has extension).
- std_specs/slice.rs: gated unreachable_unchecked, ExIter, iter, ExIterMut, iter_mut. KEPT &[T] into_iter (IntoIterator) w/ comment.
  rustlib: hint::unreachable_unchecked verified in verus! (requires false; assert_unsafe_precondition commented out
  "TODO: add back in", rustlib precedent -- list it). Iter/IterMut in verus! external_body accept_recursive_types(T) trusted.
  iter/iter_mut trusted assume_specs after `impl<T> [T]` in slice/mod.rs (targets trusted(spec));
  `s.len()` -> `spec_slice_len(s)` (len untrusted) -- comparison note. core passes.
- Root files gated: float.rs f32/f64 clone, array.rs as_slice, slice.rs is_empty, layout.rs size_of_val/align_of_val,
  ptr_specs.rs *mut/*const eq, addr (macro). KEPT array.rs `&[T;N]` into_iter (IntoIterator) w/ comment.
  rustlib needed: addr (vstd uses `.addr()` in ptr_specs 721/740/748) -> trusted spec_addr + assume_spec in const_ptr.rs/mut_ptr.rs
  top verus! block; *mut addr marked trusted(spec) (const addr already was at HEAD).
  Raw ptr eq (NonNull::eq needs it): trusted assume_specs after the PartialEq impls, targets NOT marked trusted(spec)
  (user note). Tried verifying the impls: Verus reads body `*self == *other` as recursive call -> not possible.
  Build shows assume_spec targets don't need trusted(spec); but HEAD convention marks them (assume, const addr), so kept.
  core passes.

## SESSION 4 END STATE / NEXT STEPS (supersedes the older lists below)
- make core passes, 0 errors (after all gating above). `make alloc` NOT yet run.
- Next:
  1. Sweep for still-built core specs not yet reviewed: a per-file count of spec items was taken;
     check files not covered so far: std_specs/char.rs, nonzero.rs, bits.rs, ptr.rs, hash.rs (non-ext parts), atomic.rs,
     default.rs, task.rs, process.rs, alloc.rs, core.rs leftovers, option.rs/result.rs leftovers, convert.rs, ops.rs, iter.rs,
     bytes.rs, function.rs (verus_builtin, keep), future.rs, string.rs:112 (str::is_ascii: check its cfg).
     For each ungated core item: gate it; give rustlib its own (verus!-wrap, or a trusted spec next to the item) only if the build needs it.
  2. make alloc (`/Users/estang/verus/source/tools/build-rustlib-alloc.sh`).
  3. verusfmt changed vstd files; rustlib changed files with --verus-only.
  4. Deliverables: table of still-built specs + users (include the KEPT list and the axiom groups);
     change list with FLAGS (Try/FromResidual/Residual now trusted; RangeInclusive/range types transparent and RangeInclusive trusted;
     Iter/IterMut trusted external_body; unreachable_unchecked verified with the assert_unsafe_precondition call commented out;
     spec_slice_len and `is None` substitutions; ExPointee instead of verus!-wrapping Pointee);
     equivalence comparison (spec_compare.md + the new rustlib specs).

## CURRENT BUILD STATE (last build: VIR passes; lifetime-check errors). NEXT STEPS IN ORDER
1. Residual unknown (`T436_Residual`): add external trait spec next to `pub const trait Residual<O>: Sized`
   in rustlib core/src/ops/try_trait.rs (copy vstd control_flow.rs ExResidual), mark Residual `#[verus::trusted]`.
2. MetaSized: wrap `pub trait MetaSized: PointeeSized {}` (marker.rs:179, already trusted) in verus!
   (vstd ExMetaSized was gated; likely cause of the ?Sized blanket-impl lifetime errors:
   `T: Borrow<T>` at vstd borrow.rs:127/137, `&mut I: Iterator` at iter.rs:771, RangeBounds at range.rs:478).
3. Pointee Metadata bounds "not satisfied" in lifetime dummy: if still failing after 2, replace the verus! wrap of
   Pointee (metadata.rs) by vstd's external trait spec ExPtrPointee (explicit `+ Sized` bound) next to it.
4. If the Borrow/Iterator errors persist, check other gated core.rs traits (ExBorrow in core.rs, ExAllocator).
5. Then continue "Remaining to gate" below, building after each file.

## Remaining to gate (built under core, no features)
- num.rs: int clone/eq/ne/cmp/partial_cmp/lt/le/gt/ge (in macro)
- cmp.rs: ExEq, ExAssertParamIsEq, bool/char/f32/f64/&A impl specs (smart ptrs alloc-only)
- range.rs: types, contains/is_empty/new, Range::next, RangeBounds impls (keep RangeBoundsSpec extension + axioms)
- borrow.rs: line 38 trait, 46 type
- std_specs/slice.rs: unreachable_unchecked, ExIter, iter, &[T] into_iter, ExIterMut, iter_mut
- std_specs/array.rs: check remaining
- root: layout size_of_val/align_of_val; float clones; slice is_empty; array.rs (97, 123); ptr_specs eq x2, addr
- string.rs (51) check gating
- Axioms to list: group_pin_axioms, group_manually_drop_axioms, group_control_flow_axioms, group_range_axioms (+ any others)

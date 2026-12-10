# No-cheating PR (7c) + rustlib item 26: handoff log (2026-12-10)

Working on verus branch `verify-rustlib-cfg-outs` (user: split into PRs later), rustlib branch `sync-specs`. All uncommitted.
Plan: `IS_CORE_NO_CHEATING.md` §4.

## Done (verus)
- `no_cheating.rs`: removed `is_vstd_in_core`; new `check_verus_diagnostic_items` (local item with a
  `verus::vstd*` / `verus::verus_builtin*` diagnostic item must be full `Trusted`, every `--no-cheating` run;
  full trusted because such items with an fn_name get `CrateId::Vstd` paths and `is_vstd_path` allows assumptions);
  closure error now names the target (`def_path_str`).
- `well_formed.rs`: comment only.
- `builtin/src/lib.rs`: `#![cfg_attr(verus_verify_core, verus::trusted)]`.
- `state_machines_macros/src/to_token_stream.rs`: `tokenized_state_machine_vstd!` adds the same marker on its generated mod.
- ~640 `#[cfg_attr(verus_verify_core, verus::trusted)]` markers on vstd's unchecked items (from a survey run with checks disabled,
  hacks reverted). Markers in atomic.rs / invariant.rs / cell.rs / cell/pcell.rs were reverted because:
- User decision (2026-12-10): cfg out vstd modules core doesn't use, under `verus_verify_core`:
  atomic, atomic_ghost, cell, invariant, rwlock, shared (vstd.rs). tokens/multiset/resource stay (rustlib alloc_state_machine).
- Tests added in `rust_verify_test/tests/no_cheating.rs` (5 new, after `test_no_cheating_is_core_external_body`); not yet run.
- Guide `source/docs/guide/src/tcb.md`: new subsection "Verifying `core` (`--is-core`)".

## Done (rustlib)
- `core/src/ptr/const_ptr.rs`: `#[verus::trusted(spec)]` + `//` comment on `*const` lt/le/gt/ge.

## Problem being worked
With vstd checked for closure, rustlib core gave 3034 closure errors over 618 distinct targets
(~380 vstd spec-layer items: View::view, Seq ops, IteratorSpec, PTPhys...; ~240 core items: Iterator, Fn traits, ops traits,
atomics, MaybeUninit, UnsafeCell, Range/Bound, adapters, fmt traits). Biggest sources: std_specs/iter.rs, atomic.rs (now cfg'd out), range.rs.
Other options the user did NOT pick (yet): declaration-only references in the closure rule; mark everything; §3 hash approach.

## After the cfg-outs (latest run)
2436 closure errors, 372 distinct targets: 313 vstd items, 59 core items.
Core targets are now almost all trait/type declarations that std_specs' kept extension traits are about:
Iterator, IntoIterator, FromIterator, Sum, Step, iterator adapters (Enumerate, Filter, Map, Rev, Skip, Take, Zip), array/slice iters,
From/Into/TryInto/Infallible, Fn/FnMut, ops arith traits, Deref/DerefMut, Try (+Output/Residual), RangeBounds, Range types, Bound,
fmt Binary/LowerHex/..., Future, MaybeUninit (+assume_init), NonZero, TrivialClone, mem::forget, mem::swap, slice len.
Marking traits like Iterator trusted trusts (and walks) their default bodies: waiting on the user (declaration-only references?).

## Decision (user, 2026-12-10): trait methods inherit only `trusted(spec)`, only under `--is-core`
(Replaces declaration-only references, which were implemented and then reverted.)
- A method of a trusted trait with no trust attribute of its own gets `TrustedSpec`:
  signature + Verus spec in the closure; default body verified like untrusted code (not walked, no assumptions).
- Explicit `#[verus::trusted]` on the method: fully trusted. `untrusted` / `trusted(spec)`: as before.
- Same rule in `effective_trust` and `PolicyCollector` (via `apply_trust_attribute` + `inherits_spec_only`).
- Outside `--is-core`: unchanged (methods of a trusted trait fully trusted).
- Reason: trusting a trait = trusting its interface, not its default bodies (one overridable impl).
  A trusted claim about a specific default method (e.g. vstd's `map_postcondition` about `Iterator::map`)
  references that method, so it needs `trusted(spec)` (or `trusted`); in rustlib its body relies on the exec check (item 25).
- rustlib: mark the core traits the closure reaches `#[verus::trusted]`, the types their signatures pull in `#[verus::trusted]`
  (fields, not impls), functions reached directly `trusted(spec)`.
- Report any trait whose default body turns out to need full trust (e.g. an `external_body` default).

## Also done this session
- `verus!` macro: enum `->`/`is` helpers and `global` lemmas now inherit `cfg_attr(..., verus::trusted)` too
  (`syntax.rs` `is_trust_attr`, `enum_synthesize.rs`), so vstd's `cfg_attr` markers reach them.
- ~300 more vstd markers (round 1 of the closure), `wrapping_specs!` macro marked.
- rustlib: `trusted(spec)` on mem::forget, mem::swap, MaybeUninit::assume_init, slice len, RangeBounds::start/end_bound,
  Into::into, TryInto::try_into; `#[verus::trusted]` on `Bound`.
- `check_verus_diagnostic_items` accepts `trusted(spec)` on a bodiless trait method (`is_bodiless_trait_method`),
  so verus_builtin's trait methods pass with its one crate marker. Documented in tcb.md and IS_CORE_NO_CHEATING.md §4;
  2 tests added (bodiless passes, default body fails).
- Status: rustlib core, alloc and vstd pass under --is-core --no-cheating.
- Known miss (in IS_CORE_NO_CHEATING.md "To check"): RefChecker doesn't check type-relative path calls (`Seq::<A>::empty()`).

## Next
- Rebuild verus (build-expand-errors.sh), run rustlib core in background, recount closure targets.
- Then mark the remaining closure (vstd items: cfg_attr marker; rustlib core items: trusted(spec) for fns), or go back to the user
  if core traits still drag in big closures.
- verusfmt changed vstd files; run no_cheating tests; build alloc too.
- Raw ptr eq/ne: vstd's ptr_specs.rs assume_specs stay (now marked trusted).

# What `--no-cheating` guarantees under `--is-core`

PR 7c (branch `pr-is-core-no-cheating`) allows `--is-core` and `--is-stdlib-outside-of-core` with `--no-cheating`.
Under `--is-core`, part of what Verus trusts is source in the crate being verified.
`--no-cheating` can only promise "no assumptions beyond the trusted code"
if that source is either checked or listed in the trusted-code snapshot (a planned follow-up PR).
Three gaps, and proposals for each.

Line numbers refer to `pr-is-core-no-cheating`.

## 1. Items with built-in meaning are user source

Under `--is-core` and `--is-stdlib-outside-of-core`, the check that rejects local lang items is skipped
([verifier.rs:2697-2722](source/rust_verify/src/verifier.rs#L2697)).
That check is only part of the issue.
Verus gives built-in meaning to items found in three ways, and under `--is-core` all of them are local:

- by lang item: `get_rust_item` (`owned_box`, the `Fn` traits, `drop`, `eq`, `branch_fn`, `phantom_data`, `destruct`, `partial_ord`, ...);
- by path, for items in `CrateId::Core` (`Clone::clone`, `Copy`, `Sized`, `Eq`, `Ord`, `Any`, ...);
- `MIN` / `MAX` / `BITS` in inherent integer impls (`get_rust_int_intrinsic`, which doesn't check the crate).

Example (from reading the code, not tested):
an `--is-core` crate that defines `u32::MAX` wrongly still verifies,
since `rust_intrinsics_to_vir.rs` substitutes the literal `u32::MAX`,
while the compiled code uses the crate's definition.

Requiring lang items to be `#[verus::trusted]` doesn't work well:
rustlib's core has about 174 `#[lang = ...]` attributes,
lang-item functions (e.g. in `panicking.rs`) call ordinary verified code, so they would fail the trusted-closure check,
and it wouldn't cover the path-based items.

**Proposal.**
- In this PR, document that `--no-cheating` with `--is-core` trusts the interface between the compiler, Verus and core.
  (rustc trusts core's lang items in the same way.)
- In the snapshot PR, have the tool list that interface automatically, with no attribute:
  each local lang item, each item `get_rust_item` recognizes, and each `verus::*` diagnostic item,
  each with its def path and a source hash.
  Changes to the interface then show up in the snapshot.

## 2. The embedded `vstd` and `verus_builtin` are trusted by name

Under `--is-core`, `verus_builtin` isn't passed as an extern ([driver.rs:273](source/rust_verify/src/driver.rs#L273)).
Core embeds it and `vstd` as modules via `#[path]`.
Any top-level module named `vstd` or `verus_builtin` is then trusted by name:

- `target_is_trusted` ([no_cheating.rs:377](source/rust_verify/src/no_cheating.rs#L377)), keyed on the `Vstd::IsCore` flag;
- `assumptions_allowed` ([well_formed.rs:46](source/vir/src/well_formed.rs#L46)), keyed on `CrateId::Core`,
  which the local crate gets only if it is named `core` and defines the `sized` lang item.

So an inline `mod vstd { <axiom> }`, or an edited copy of vstd, is trusted silently.
The two tests also disagree for an `--is-core` crate that isn't `core`
(in the safe direction, since `assumptions_allowed` is the stricter one).

Second gap: `from_diagnostic_items` ([verus_items.rs:823](source/rust_verify/src/verus_items.rs#L823))
accepts a `verus::verus_builtin::*` or `verus::vstd::*` diagnostic item on any local item, not just inside those modules.
`rustc_attrs` is enabled for every verified crate ([config.rs:539](source/rust_verify/src/config.rs#L539)),
`rustc_diagnostic_item` is in `RUSTC_ATTRS_OK_TO_IGNORE`, and `--no-cheating` doesn't look at it.
Under `--is-core` no other crate defines these items, so rustc reports no duplicate.

Related, and not specific to this PR (not tested):
with `--no-vstd`, which `--no-cheating` allows, a user crate could define `verus::vstd::*` items itself.

## 3. Trusting the embedded vstd without flooding the snapshot

Marking core's `mod vstd` / `mod verus_builtin` `#[verus::trusted]` would let the name-based tests go,
but would put all of vstd into the crate's trusted snapshot, which is mostly noise.

Alternative considered: put the embedded modules in a separate snapshot file and diff it against stock vstd's.
That diff is never empty: embedded vstd is built with `cfg(verus_verify_core)`,
which changes 16 vstd files (the `std_specs/*` files, `slice.rs`, `string.rs`, `layout.rs`, ...).
It would need a stock snapshot taken in the core configuration and shipped with Verus,
which amounts to the proposal below, written out in full.

**Proposal: check the origin, enforced by Verus.** Under `--is-core --no-cheating`:

1. Every item in a top-level `mod vstd` / `mod verus_builtin` must come from Verus's own source files,
   checked against a hash that vargo computes over vstd and builtin at build time.
   (A path under the Verus root is weaker, since installed releases needn't include the source.)
   This rejects inline modules and modified copies.
2. Every `verus::*` diagnostic item must be defined inside those modules.
3. The modules that pass form the trusted set for both `target_is_trusted` and `assumptions_allowed`,
   replacing the two name-based tests.

The crate's snapshot then holds its own trusted items, the interface list from section 1,
and one line such as "embeds stock vstd / verus_builtin, hash X";
any edit to the embedded copy changes that line.
No `#[verus::trusted]` marking of the embedded modules is needed.
Cost: the hash only matches a Verus built from the same tree,
which already holds for rustlib (its `verus-sym` link points at the Verus working tree).

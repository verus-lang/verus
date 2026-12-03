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
Verus gives built-in meaning to some core items,
and under `--is-core` all of them are local source.

### Where Verus gives built-in meaning

Mainly through `get_rust_item` ([verus_items.rs:968](source/rust_verify/src/verus_items.rs#L968)), in three ways:

- by lang item (`owned_box`, the `Fn` traits, `drop`, `eq`, `branch_fn`, `phantom_data`, `destruct`, `partial_ord`, ...);
- by path, for items in `CrateId::Core` / `CrateId::Alloc` (`Clone::clone`, `Copy`, `Sized`, `Eq`, `Ord`, `Box::new`, `Any`, ...);
  the local crate gets `CrateId::Core` if it defines the `sized` lang item
  ([rust_to_vir_path.rs:267](source/rust_verify/src/rust_to_vir_path.rs#L267));
- `MIN` / `MAX` / `BITS` in inherent integer impls
  (`get_rust_int_intrinsic`, [verus_items.rs:936](source/rust_verify/src/verus_items.rs#L936), which doesn't check the crate).

But also through direct `tcx.lang_items()` and `get_diagnostic_item` checks elsewhere, which bypass `RustItem`:

- marker and bound traits: `meta_sized`, `pointee_sized`, `tuple`, `pointee`, `unpin`, `copy`, `sync`, `Send`
  ([rust_to_vir_base.rs:451-458](source/rust_verify/src/rust_to_vir_base.rs#L451),
  [rust_to_vir_base.rs:1697-1728](source/rust_verify/src/rust_to_vir_base.rs#L1697),
  [rust_to_vir.rs:565-571](source/rust_verify/src/rust_to_vir.rs#L565));
- `Deref` / `DerefMut` ([rust_to_vir_base.rs:548](source/rust_verify/src/rust_to_vir_base.rs#L548));
- the associated types `future_output` and `fn_once_output`
  ([rust_to_vir_func.rs:3972](source/rust_verify/src/rust_to_vir_func.rs#L3972),
  [rust_to_vir_base.rs:2452](source/rust_verify/src/rust_to_vir_base.rs#L2452));
- raw-pointer `==` / `<` / ...
  ([rust_to_vir_expr.rs:3155](source/rust_verify/src/rust_to_vir_expr.rs#L3155)):
  rustc compiles these as primitive operations,
  but Verus dispatches them to core's `PartialEq` / `PartialOrd` impls for pointers;
- second uses of items that are also `RustItem`s (`owned_box`, `Fn*`, `drop`, `clone`, `eq`, `destruct`).

Lang items that Verus doesn't recognize at all
(most of core's ~174, e.g. `panic_bounds_check`, `drop_in_place`, the operator traits, `start`)
aren't part of this gap:
their calls are either visible to Verus and verified as usual,
inserted by rustc on paths Verus proves unreachable,
covered by Verus's existing `Drop` rules,
or used only by codegen and the runtime,
none of which Verus's soundness argument depends on.
(To check: that `--no-cheating` really proves every inserted panic unreachable,
and that drop glue never calls code with an unchecked precondition.)

### Which items are trusted

An item is trusted (Verus assumes something about local source that nothing checks) when:

1. Verus recognizes it;
2. Verus uses its own model in place of the item's source; and
3. the compiled program follows the source, not rustc's built-in rules.

Items failing 3 get their meaning from rustc:
their source is a declaration (`pub trait Sized {}`), and rustc implements the behavior,
which Verus mirrors.
Trusting them adds nothing beyond trusting rustc, apart from the declaration's shape.
Some items are mixed:
`Box` is a lang item that rustc gives built-in powers (e.g. moving out with `*b`),
but its fields, its `Drop` impl and `Box::new` are ordinary source,
and Verus's model of `Box<T>` as `T` relies on them.

Items meeting all three, as far as we know:

| Item | What Verus assumes |
|---|---|
| `MIN` / `MAX` / `BITS` | the literal value ([rust_intrinsics_to_vir.rs](source/rust_verify/src/rust_intrinsics_to_vir.rs)) |
| `Box`, `Rc`, `Arc` | `Box<T>` behaves as `T` ([rust_to_vir_base.rs:743](source/rust_verify/src/rust_to_vir_base.rs#L743)) |
| `Box::new`, `Rc::new`, `Arc::new` | ghost construction ([fn_call_to_vir.rs:70](source/rust_verify/src/fn_call_to_vir.rs#L70)) |
| `Clone::clone`, `clone_from`, `TrivialClone` | special handling of `clone` ([fn_call_to_vir.rs:82](source/rust_verify/src/fn_call_to_vir.rs#L82), [rust_to_vir_impl.rs:344](source/rust_verify/src/rust_to_vir_impl.rs#L344)) |
| `Try::branch`, `FromResidual::from_residual` | the model of `?` ([fn_call_to_vir.rs:2964](source/rust_verify/src/fn_call_to_vir.rs#L2964)) |
| `IntoIterator::into_iter`, `IntoFuture::into_future` | lowering of `for` and `.await` |
| raw-pointer `PartialEq` / `PartialOrd` impls | they match primitive pointer comparison |
| `PartialEq`, `Eq`, `PartialOrd`, `Ord` | not yet checked |
| `Vec`, `Debug`, `Hash`, `Default`, `Any`, slice `Sealed` | probably recognition only; not yet checked |

Example (from reading the code, not tested):
an `--is-core` crate that defines `u32::MAX` wrongly still verifies,
since Verus substitutes the literal,
while the compiled code uses the crate's definition.
A raw-pointer `PartialEq` impl whose body differs from primitive `==` is the same kind of gap.

Requiring these items to be `#[verus::trusted]` doesn't work well:
rustlib's core has about 174 `#[lang = ...]` attributes,
lang-item functions (e.g. in `panicking.rs`) call ordinary verified code, so they would fail the trusted-closure check,
and it wouldn't cover the path-based items.

### Proposal

1. **Classify in one place.**
   Route every direct `lang_items()` / `get_diagnostic_item` check through `get_rust_item`
   (new variants such as `MetaSized`, `PointeeSized`, `Tuple`, `Pointee`, `Unpin`, `Deref`, `DerefMut`, `FutureOutput`, `FnOnceOutput`),
   and give each `RustItem` variant a label in one exhaustive `match`:
   - `RustcDefined`: meaning comes from rustc; checked by a shape check;
   - `Checked`: Verus's model is discharged by a proof obligation;
   - `Trusted`: listed in the snapshot.

   A new variant then doesn't compile until it's labeled.
   A clippy `disallowed-methods` rule (or a CI grep) rejects `lang_items()` / `get_diagnostic_item` outside `verus_items.rs`,
   with exemptions for `mk_crate_id` and the lang-item loop in `verifier.rs`.
2. **Shape checks** for `RustcDefined` items:
   the declaration has the expected kind, generics and members, and nothing else.
   E.g. `#[lang = "phantom_data"] pub struct PhantomData<T: ?Sized>;` passes,
   and `pub struct PhantomData<T: ?Sized>(pub u64);` is rejected.
   What remains is trust in rustc, as without `--is-core`.
3. **Proof obligations** for `Checked` items.
   `MIN` / `MAX` / `BITS`: the constant's body must equal the literal Verus substitutes
   (e.g. `!0u32 == 4294967295`).
   Candidates for later: the raw-pointer comparison impls,
   and modeled functions that can be verified against a vstd spec under `--is-core`
   (to check: which ones `--is-core` already verifies this way).
4. **Snapshot** (follow-up PR):
   the tool lists the `Trusted` items automatically, with no attribute in the source,
   each with its kind, def path and a source hash:
   ```
   lang  branch_fn     core::ops::try_trait::Try::branch   src-hash 81c2…
   path  Clone::clone  core::clone::Clone::clone           src-hash 07de…
   ```
   Editing such an item changes the snapshot,
   and a reviewer checks that Verus's model still matches the source.
   Local lang items that Verus doesn't recognize aren't listed (they'd be noise).
5. **Documentation** (this PR):
   `--no-cheating` with `--is-core` trusts rustc's semantics
   and the `Trusted` items above.

Step 2 and the `MIN` / `MAX` / `BITS` obligation are cheap and could go in this PR.
Step 1 is a separate PR.

### Determining which items are built-in

The classification is over stable keys, not `DefId`s, which differ per crate and build:

```rust
enum BuiltinKey {
    Lang(LangItem),                      // LangItem::OwnedBox, LangItem::BranchFn, ...
    Diag(Symbol),                        // sym::Send
    Path(&'static str),                  // "core::clone::Clone::clone"
    IntConst(RustIntType, RustIntConst), // (U32, Max), ...
}
```

Resolving keys to the crate's `DefId`s is mechanical:
`tcx.lang_items().get(..)` and `tcx.get_diagnostic_item(..)` for `Lang` and `Diag`;
matching `def_id_to_stable_rust_path` over core / alloc (or the local crate under `--is-core`) for `Path`,
as `get_rust_item_str` does today;
the inherent impl of each integer type for `IntConst` (12 types × 3 constants).
The snapshot hashes the resolved items.

Keeping the key list complete is the hard part,
since rustc can't report which `DefId`s Verus compares against:

- today, by audit: grep for `lang_items()`, `get_diagnostic_item`, `get_rust_item` and path-string comparisons;
- with step 1, by construction: every check goes through `get_rust_item` (or a helper like `builtin(tcx, key)`),
  and the lint forbids the other forms;
- with the lighter alternative (below), by a CI scan:
  it collects the `lang_items().X()`, `get_diagnostic_item(sym::Y)` and `get_rust_item_str` paths used in the source,
  and fails on any that isn't in the key list.

Either way, special handling through some other form
(e.g. matching on `tcx.item_name`, as `get_rust_int_intrinsic` does)
isn't caught automatically.

Remaining trust: rustc;
the `Trusted` items (listed and reviewed, not removed);
the labels, shape checks and obligations themselves.

### Downsides

- Step 1 touches much of `rust_to_vir_*` and affects all Verus users,
  for a benefit only `--is-core --no-cheating` (today, rustlib) sees.
- Each new special case needs a variant and a label.
- Toolchain updates break the exhaustive match and the shape checks
  whenever rustc renames or restructures lang items (e.g. the `Sized` → `MetaSized` / `PointeeSized` split).
  This is partly intended, but adds work to each update.
- The lint needs exemptions,
  and doesn't catch special meaning given through path-string comparisons or other rustc queries
  (to check: grep for path-string comparisons outside `verus_items.rs`).
- `get_rust_item` builds a path string for non-lang items;
  routing cheap `DefId` comparisons through it could slow translation unless lang items are checked first or results cached.
- Some obligations (e.g. pointer comparison, which involves provenance) may be hard to state
  and end up `Trusted` anyway.

Lighter alternative:
leave the direct checks in place,
and keep one central list of the keys Verus treats as built-in,
which `get_rust_item` and the CI scan above both check against,
and classify that list.
This covers the same items without refactoring the call sites,
at the cost of a weaker guarantee that new special cases get added to the list.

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

**How the proposal in §3 addresses this.**

| Problem | Addressed by |
|---|---|
| inline `mod vstd { <axiom> }` | rejected: its items don't come from Verus's source files (§3 step 1) |
| edited copy of vstd / builtin | rejected: the source hash doesn't match (§3 step 1) |
| `target_is_trusted` and `assumptions_allowed` disagree | both replaced by one trusted set, the modules that pass step 1 (§3 step 3) |
| `verus::*` diagnostic item on an arbitrary local item | rejected: diagnostic items must be defined inside the checked modules (§3 step 2) |
| `--no-vstd` crate defining `verus::vstd::*` items | not addressed by §3 as written; extending step 2 would cover it (below) |

Proposed extension for `--no-vstd`:
under `--no-cheating`, a `verus::*` diagnostic item must be defined either in the real `vstd` / `verus_builtin` crate
or in a module that passes step 1.
Under `--no-vstd` without `--is-core`, no local module qualifies,
so any local `verus::*` diagnostic item is rejected.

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
4. The trusted closure follows the embedded modules' references into the rest of the crate.
   The hash fixes vstd's source text, but not what its names resolve to:
   under `--is-core`, each `core::...` path in vstd names an item in the crate being verified,
   so a trusted vstd spec can depend on a local item whose meaning the user controls
   (e.g. a vstd axiom that ensures `r == f(x)`, where `f` is a local `external_body` or open spec fn).
   So:
   - walk the trusted items in the embedded modules
     (axioms, `assume_specification`, `external_type_specification`, `external_trait_specification`, `external_body`),
     and collect each referenced item that is local and outside `vstd` / `verus_builtin`;
   - add those items to the trusted closure, following their own dependencies as usual
     (spec fn bodies, spec fns they call, type and trait definitions the spec relies on);
   - list them in the snapshot, with source hashes, under the embedded-vstd line.

   The walk runs on the items actually compiled,
   so it follows only code that is active under `cfg(verus_verify_core)`,
   and nothing that configuration `cfg`s out
   (e.g. it follows `ExDestruct` in `std_specs/core.rs` and `ExTrustedRandomAccessNoCoerce` in `std_specs/iter.rs`,
   which exist only in that configuration,
   and not the items they replace).
   Local items referenced only from verified vstd code aren't followed:
   verification checks those uses against whatever the items are.

The crate's snapshot then holds its own trusted items, the `Trusted` items from section 1,
and the embedded modules with their outgoing dependencies:

```
embeds stock vstd / verus_builtin, hash X
  depends on  core::marker::Destruct                  src-hash …
  depends on  core::iter::TrustedRandomAccessNoCoerce src-hash …
```

Any edit to the embedded copy changes the first line,
and any edit to a local item that the embedded copy's trusted specs depend on changes its `depends on` line.
No `#[verus::trusted]` marking of the embedded modules is needed.
Cost: the hash only matches a Verus built from the same tree,
which already holds for rustlib (its `verus-sym` link points at the Verus working tree).

**How this addresses the gap.**
- The embedded modules are trusted as a whole,
  on the evidence that they are Verus's own vstd and builtin,
  so the snapshot holds one line for them instead of every vstd item.
- The `cfg(verus_verify_core)` difference doesn't matter:
  the hash is over source files, which are the same in both configurations,
  not over the items they produce,
  so no stock snapshot in the core configuration is needed.
- Any change to the embedded copy either fails step 1 or,
  with a Verus rebuilt from the edited tree, changes the hash in the snapshot line,
  so it is visible to reviewers.
- Together with step 2, nothing outside the checked modules can claim to be vstd or builtin,
  which closes §2.
- With step 4, the meaning of vstd's trusted specs is pinned too, not just their text:
  the local items they depend on are in the closure and the snapshot.

Remaining trust: vstd and builtin themselves, as in every Verus configuration;
the hash check, the step 2 check and the step 4 walk (all part of Verus).

To check:
- Whether the crate can set other `cfg`s that change what the embedded vstd compiles to.
  The hash doesn't cover the `cfg`s, and a different `cfg` also changes which local items step 4 follows,
  so Verus should require exactly the expected ones (`verus_verify_core`).
- How long the `depends on` list is.
  The core `std_specs` reference many `core::` items;
  many are only `assume_specification` targets,
  which may not be used under `--is-core` if core verifies those functions directly
  (the same open question as in §1).

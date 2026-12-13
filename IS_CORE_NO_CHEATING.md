# What `--no-cheating` guarantees under `--is-core`

PR 7c (branch `pr-is-core-no-cheating`) allows `--is-core` and `--is-stdlib-outside-of-core` with `--no-cheating`.
Under `--is-core`, part of what Verus trusts is source in the crate being verified.
`--no-cheating` can only promise "no assumptions beyond the trusted code"
if that source is either checked or listed in the trusted-code snapshot (a planned follow-up PR).
Three gaps, and proposals for each.
The chosen plan is in §4.

Line numbers refer to `pr-is-core-no-cheating`.

## 1. Items with built-in meaning are user source

**Status:** left as is for now, since many of the `RustItem`s will be deleted soon.

Under `--is-core`, the check that rejects local lang items is skipped
([verifier.rs:2697-2722](source/rust_verify/src/verifier.rs#L2697)),
and every item Verus gives built-in meaning to is local source.

### Where Verus gives built-in meaning

Mainly through `get_rust_item` ([verus_items.rs:968](source/rust_verify/src/verus_items.rs#L968)):

- by lang item (`owned_box`, the `Fn` traits, `drop`, `eq`, `branch_fn`, `phantom_data`, ...);
- by path, for items in `CrateId::Core` / `CrateId::Alloc` (`Clone::clone`, `Copy`, `Sized`, `Box::new`, ...),
  which the local crate gets if it defines the `sized` lang item
  ([rust_to_vir_path.rs:267](source/rust_verify/src/rust_to_vir_path.rs#L267));
- `MIN` / `MAX` / `BITS` in inherent integer impls
  ([verus_items.rs:936](source/rust_verify/src/verus_items.rs#L936), which doesn't check the crate).

But also through direct `tcx.lang_items()` / `get_diagnostic_item` checks that bypass `RustItem`:

- marker traits: `meta_sized`, `pointee_sized`, `tuple`, `pointee`, `unpin`, `copy`, `sync`, `Send`
  ([rust_to_vir_base.rs:451](source/rust_verify/src/rust_to_vir_base.rs#L451),
  [:1697](source/rust_verify/src/rust_to_vir_base.rs#L1697),
  [rust_to_vir.rs:565](source/rust_verify/src/rust_to_vir.rs#L565));
- `Deref` / `DerefMut` ([rust_to_vir_base.rs:548](source/rust_verify/src/rust_to_vir_base.rs#L548));
- `future_output`, `fn_once_output`
  ([rust_to_vir_func.rs:3972](source/rust_verify/src/rust_to_vir_func.rs#L3972),
  [rust_to_vir_base.rs:2452](source/rust_verify/src/rust_to_vir_base.rs#L2452));
- raw-pointer comparisons ([rust_to_vir_expr.rs:3155](source/rust_verify/src/rust_to_vir_expr.rs#L3155)):
  rustc compiles them as primitives, but Verus dispatches them to core's `PartialEq` / `PartialOrd` impls;
- second uses of `RustItem`s (`owned_box`, `Fn*`, `drop`, `clone`, `eq`, `destruct`).

Lang items Verus doesn't recognize (most of core's ~174) aren't part of this gap:
their calls are visible to Verus and verified,
inserted by rustc on paths Verus proves unreachable,
covered by Verus's `Drop` rules,
or used only by codegen and the runtime.
(To check: that every inserted panic is proven unreachable,
and that drop glue never calls code with an unchecked precondition.)

### Which items are trusted

An item is trusted when Verus recognizes it,
uses its own model in place of the item's source,
and the compiled program follows the source rather than rustc's built-in rules.
Items like `Sized` or `PhantomData` fail the last test:
their source is a declaration, rustc implements the behavior, and Verus mirrors it,
so only the declaration's shape matters.
`Box` is mixed: rustc gives it built-in powers,
but its fields, `Drop` impl and `Box::new` are ordinary source.

Trusted items, as far as we know:

| Item | What Verus assumes |
|---|---|
| `MIN` / `MAX` / `BITS` | the literal value |
| `Box`, `Rc`, `Arc` | `Box<T>` behaves as `T` ([rust_to_vir_base.rs:743](source/rust_verify/src/rust_to_vir_base.rs#L743)) |
| `Box::new`, `Rc::new`, `Arc::new` | ghost construction ([fn_call_to_vir.rs:70](source/rust_verify/src/fn_call_to_vir.rs#L70)) |
| `Clone::clone`, `clone_from`, `TrivialClone` | special handling ([fn_call_to_vir.rs:82](source/rust_verify/src/fn_call_to_vir.rs#L82), [rust_to_vir_impl.rs:344](source/rust_verify/src/rust_to_vir_impl.rs#L344)) |
| `Try::branch`, `FromResidual::from_residual` | the model of `?` ([fn_call_to_vir.rs:2964](source/rust_verify/src/fn_call_to_vir.rs#L2964)) |
| `into_iter`, `into_future` | lowering of `for` and `.await` |
| raw-pointer `PartialOrd` impls | their specs match primitive comparison (the bodies call themselves, see below); `PartialEq`'s specs are vstd's |
| `PartialEq`, `Eq`, `PartialOrd`, `Ord` | not yet checked |
| `Vec`, `Debug`, `Hash`, `Default`, `Any`, slice `Sealed` | probably recognition only; not yet checked |

Two examples, tested on rustlib core (`make core`, which passes `--is-core --no-cheating`).
Both edits verify with 0 errors.

`MAX` (a `RustItem`), where the compiled code uses the source and Verus ignores it.
Changing `uint_macros.rs`'s `pub const MAX: Self = !0;` to `!0 - 1` and adding

```rust
fn is_core_unreachable()
    requires
        false,
{
}

fn is_core_max_test() {
    if u32::MAX != 4294967295 {
        is_core_unreachable();
    }
}
```

verifies, since Verus substitutes the literal and treats the branch as dead.
At runtime `u32::MAX` is `4294967294`, so the branch is taken.

Raw-pointer comparison (a direct `lang_items()` check), where Verus uses the source and the compiled code ignores it.
Rustlib's `impl PartialOrd for *const T` (`core/src/ptr/const_ptr.rs`) is verified code,
and `lt`'s body is `*self < *other`.
Verus checks that body as a call to `lt` itself
(hence `#[verifier::exec_allows_no_decreases_clause]`),
so it verifies against any `returns` clause.
Changing `lt`'s `returns self@.addr < other@.addr` to `returns true` and adding

```rust
fn is_core_ptr_lt_test(p: *const u8) {
    if !(p < p) {
        is_core_unreachable();
    }
}
```

verifies, since Verus believes `p < p`.
At runtime `p < p` is the primitive comparison, which is false, so the branch is taken.
So rustlib's `lt` / `le` / `gt` / `ge` specs for raw pointers are trusted today without being listed.
(`==` / `!=` are different: their specs come from vstd's `assume_specification`s in `raw_ptr/ptr_specs.rs`,
which §3 covers.)

Marking these items `#[verus::trusted]` doesn't work:
lang-item functions call verified code, so they'd fail the trusted-closure check,
and it wouldn't cover path-based items.

### Proposal

1. **Classify in one place.**
   Route the direct checks through `get_rust_item` (new variants `MetaSized`, `Deref`, `FutureOutput`, ...),
   and label each variant in one exhaustive `match`:
   `RustcDefined` (shape check), `Checked` (proof obligation) or `Trusted` (snapshot).
   A new variant doesn't compile until it's labeled.
   A clippy `disallowed-methods` rule rejects `lang_items()` / `get_diagnostic_item` outside `verus_items.rs`
   (exempting `mk_crate_id` and the loop in `verifier.rs`).
2. **Shape checks** for `RustcDefined` items:
   expected kind, generics and members, nothing else.
   E.g. `pub struct PhantomData<T: ?Sized>;` passes, `pub struct PhantomData<T: ?Sized>(pub u64);` doesn't.
3. **Proof obligations** for `Checked` items:
   `MIN` / `MAX` / `BITS` must equal the substituted literal (`!0u32 == 4294967295`).
   Later candidates: pointer comparison,
   and modeled functions verifiable against a vstd spec
   (to check: which ones `--is-core` already verifies this way).
4. **Snapshot** (follow-up PR): lists the `Trusted` items automatically, with def path and source hash,
   e.g. `lang branch_fn core::ops::try_trait::Try::branch src-hash 81c2…`.
   An edit shows up in the diff, and a reviewer checks that Verus's model still matches.
5. **Documentation** (this PR): `--no-cheating` with `--is-core` trusts rustc's semantics and the `Trusted` items.

Step 2 and the `MIN` / `MAX` / `BITS` obligation could go in this PR; step 1 is a separate PR.

Remaining trust: rustc, the `Trusted` items (listed, not removed), and the labels and checks themselves.

### Finding the built-in items

The list is of stable keys, not `DefId`s:
lang items, diagnostic symbols, paths (`"core::clone::Clone::clone"`), and integer constants.
Resolving them to the crate's `DefId`s is mechanical
(`tcx.lang_items()`, `get_diagnostic_item`, `def_id_to_stable_rust_path`, integer inherent impls).
Keeping the list complete is not, since rustc can't report what Verus compares against.
It starts from an audit (grep for the call forms above and path-string comparisons),
and step 1's lint keeps it complete for those forms.
Special handling through other forms (e.g. matching `tcx.item_name`, as for `MIN` / `MAX`) isn't caught automatically.

### Downsides

- Step 1 touches much of `rust_to_vir_*` and affects all users, for a benefit only `--is-core` (today, rustlib) sees.
- Each new special case needs a label,
  and toolchain updates break the match and shape checks when rustc restructures lang items
  (e.g. the `Sized` → `MetaSized` / `PointeeSized` split).
- `get_rust_item` builds a path string for non-lang items,
  so routing cheap `DefId` comparisons through it may slow translation unless lang items are checked first.
- Some obligations (e.g. pointer comparison, with provenance) may be hard to state and end up `Trusted`.

Lighter alternative: leave the call sites alone,
keep a central key list,
and have a CI scan fail on any `lang_items().X()`, `get_diagnostic_item(sym::Y)` or `get_rust_item_str` path not in it.
Same coverage, but a weaker guarantee that new special cases are added.

### Alternative: verification doesn't change exec code (chosen, §4)

Require the exec code Verus sees (after erasing ghost code, under `cfg(verus_verify_core)`)
to match upstream `library-1.100.0`, checked against a known hash of the upstream release.
Then the trusted items' source is upstream's,
and trusting Verus's model of them is the same trust Verus places in its model of std without `--is-core`.

This covers:
- source edits to items Verus models itself, like the `MAX` example
  (and `MIN` / `BITS`, `Box`, `Clone::clone`, `Try::branch`, `into_iter`, ...);
- step 2: unchanged upstream declarations have the right shape;
- the source-hash part of step 4, for exec bodies.

It doesn't cover specs and attributes, which aren't exec code:
- the raw-pointer example edits only the spec (`returns true`); the body is upstream's.
  This needs its own fix: Verus treats primitive pointer comparison as a primitive,
  so the body is checked against the spec,
  or these specs are listed as trusted;
- any other spec on an item with built-in meaning that Verus uses without checking.
  Step 1's classification is still needed to find these, but only for non-exec annotations.

Also:
- the comparison runs on the code Verus sees, not only on the compiled build,
  since an item replaced under `cfg(verus_verify_core)` (like `ExDestruct` in §3) can differ between the two;
- the comparison tool joins the remaining trust.

Remaining gap: unchecked specs on items with built-in meaning, plus the comparison.

## 2. The embedded `vstd` and `verus_builtin` are trusted by name

Under `--is-core`, `verus_builtin` isn't passed as an extern ([driver.rs:273](source/rust_verify/src/driver.rs#L273));
core embeds it and `vstd` as modules via `#[path]`.
Any top-level module with those names is trusted:

- `target_is_trusted` ([no_cheating.rs:377](source/rust_verify/src/no_cheating.rs#L377)), keyed on `Vstd::IsCore`;
- `assumptions_allowed` ([well_formed.rs:46](source/vir/src/well_formed.rs#L46)), keyed on `CrateId::Core`.

So an inline `mod vstd { <axiom> }`, or an edited copy of vstd, is trusted silently.
The two tests also disagree for an `--is-core` crate that isn't `core` (in the safe direction).

Also, `from_diagnostic_items` ([verus_items.rs:823](source/rust_verify/src/verus_items.rs#L823))
accepts a `verus::vstd::*` or `verus::verus_builtin::*` diagnostic item on any local item.
`rustc_attrs` is enabled for verified crates ([config.rs:539](source/rust_verify/src/config.rs#L539)),
`--no-cheating` ignores `rustc_diagnostic_item`,
and under `--is-core` no other crate defines these items, so rustc reports no duplicate.
Similarly (not tested, not specific to this PR), a `--no-vstd` crate could define `verus::vstd::*` items.

**Addressed by §3:**

| Problem | Fix |
|---|---|
| inline or edited `mod vstd` | rejected by the source hash (step 1) |
| the two tests disagree | replaced by one trusted set (step 3) |
| `verus::*` diagnostic item on any local item | rejected (step 2) |
| `--no-vstd` crate defining `verus::vstd::*` items | extension: under `--no-cheating`, `verus::*` diagnostic items must be in the real vstd / builtin crate or a module passing step 1 |

## 3. Trusting the embedded vstd without flooding the snapshot

Marking the embedded modules `#[verus::trusted]` would put all of vstd in the snapshot.
Diffing them against stock vstd doesn't work either:
`cfg(verus_verify_core)` changes 16 vstd files, so the diff is never empty.

**Proposal (chosen, §4, with step 4 documented rather than walked).** Under `--is-core --no-cheating`:

1. Every item in a top-level `mod vstd` / `mod verus_builtin` must come from Verus's own source files,
   matching a hash vargo computes at build time.
   (A path under the Verus root is weaker: releases needn't include the source.)
2. Every `verus::*` diagnostic item must be defined inside those modules.
3. The modules that pass replace both name-based tests.
4. The trusted closure follows the modules' references into the rest of the crate.
   The hash fixes vstd's text, not what its `core::...` paths resolve to,
   so a vstd axiom ensuring `r == f(x)` depends on a local `f` the user controls.
   So: walk the trusted items in the embedded modules
   (axioms, `assume_specification`, `external_*_specification`, `external_body`),
   collect the local items they reference outside vstd / builtin,
   and add those to the closure with their own dependencies.
   The walk runs on compiled items, so it follows only code active under `cfg(verus_verify_core)`
   (e.g. `ExDestruct` in `std_specs/core.rs`, not the item it replaces).
   Items referenced only from verified vstd code aren't followed, since verification checks those uses.

The snapshot then holds:

```
embeds stock vstd / verus_builtin, hash X
  depends on  core::marker::Destruct                  src-hash …
  depends on  core::iter::TrustedRandomAccessNoCoerce src-hash …
```

An edit to the embedded copy changes the first line;
an edit to a local item its trusted specs depend on changes a `depends on` line.
The `cfg` difference doesn't matter, since the hash is over source files, not the items they produce.
Cost: the hash only matches a Verus built from the same tree, which holds for rustlib.

Remaining trust: vstd and builtin themselves, and the checks in steps 1, 2 and 4.

To check:
- Whether the crate can set other `cfg`s that change the embedded vstd.
  The hash doesn't cover them and they change what step 4 follows,
  so Verus should require exactly `verus_verify_core`.
- How long the `depends on` list is.
  Many entries may be `assume_specification` targets that `--is-core` doesn't use (same question as §1).

### Alternative: mark vstd's unchecked items trusted (tried, not chosen)

Implemented in verus d859b2c07 and rustlib 930458d4, then reverted;
rejected for the ~400 markers and the closure machinery, for little gain over the hash.

Drop the special treatment of the embedded modules
(`is_vstd_in_core` in `no_cheating.rs` and the `CrateId::Core` case in `assumptions_allowed`),
leave `mod vstd` / `mod verus_builtin` untrusted by default,
and mark each unchecked item in vstd `#[cfg_attr(verus_verify_core, verus::trusted)]`:
axioms, `external_body`, `assume_specification`, `external_*_specification`.
Under `--is-core`, also cfg out vstd's specs for core items (§4).

(Marking `mod vstd` trusted and the checked parts `#[verus::untrusted]` doesn't work:
`untrusted` locks its subtree, so nothing inside could opt back in,
and a newly added unmarked item would be trusted by default.)

This uses the existing `--no-cheating` mechanism:
- an unmarked axiom fails `--no-cheating`, like any local axiom,
  so an inline `mod vstd { <axiom> }` needs no hash to be caught;
- the trusted-closure check walks only the marked items,
  so a local item an axiom's spec depends on must be marked trusted (step 4 without new code),
  and verified vstd code isn't walked;
- the snapshot lists the marked items, which is what's actually trusted,
  rather than a hash of all of vstd.

Costs and open points:
- The closure pulls in vstd's spec layer (open spec fns, types like `Seq`, spec-mode traits)
  that the axioms mention.
- Snapshot size: vstd has roughly a thousand trust markers, mostly `assume_specification`s in `std_specs/`.
  Cfg-ing those out leaves a few hundred `external_body` items plus the closure.
- `verus_builtin` is nearly all trusted, so it could keep one module-level marker,
  but its references to core items (marker traits, `Sized`) must then be trusted too.
- `verus::*` diagnostic items must be on trusted items,
  so verified vstd functions with built-in meaning get marked (consistent with §1).
- Removing a marker is safe (verification fails); adding one widens trust and shows up in the snapshot diff.

## 4. Plan

### Decisions

- **Exec code:** rustlib's exec code must match upstream `library-1.100.0`.
  This closes the "source edited" half of §1:
  Verus's models of upstream items with built-in meaning (`MIN` / `MAX` / `BITS`, `Box`, `Clone::clone`, `Try::branch`, ...)
  are trusted as they are outside `--is-core`, and the shape checks and the literal obligation aren't needed.
  Enforced by a rustlib CI check (separate rustlib PR)
  that compares the erased exec code Verus sees under `cfg(verus_verify_core)` with upstream.
- **Embedded vstd and `verus_builtin`:** trusted by name, pinned (§3's proposal).
  Only the top-level `mod vstd` / `mod verus_builtin` declarations in core's crate root are trusted
  (Rust rejects a second top-level module of either name).
  Verus checks that their source files are the vstd / builtin it was built from
  (by canonical path, relative to `rust_verify`'s build directory;
  so a Verus whose source tree has moved or was built elsewhere rejects them),
  and rejects any `--cfg` (or `@file` of arguments) from the command line,
  so only the cfgs Verus sets itself and the ones rustc derives from other options apply.
  This is a precaution: a `--cfg` can only add cfgs,
  and the ones vstd tests today (`feature = "alloc"` / `"std"`) only break the build inside core;
  it guards against a possible future `cfg` that changes either the code Verus trusts
  or the contents of a trusted item.
  rustc still sets cfgs from `--target`, `-C target-feature`, `-C debug-assertions`, `-C panic` and `--test`.
  Of those, vstd tests only `target_has_atomic` / `target_has_atomic_primitive_alignment` (its atomic specs),
  which describe the real target.
  The ban also refuses `--cfg`s meant only for core's own code (none today).
  If one is needed, narrow the ban to an allowlist of known-safe cfgs
  (rather than refusing only the names vstd tests, which a new cfg in vstd could slip past).
  The snapshot lists the two declarations and the path.
- **Local items the embedded vstd's trusted items reference:** documented as trusted, not walked or marked
  (list below).
  Once the list is reviewed, some may get trust annotations.
- **vstd's specs for core items under `verus_verify_core`:** cfg out every `assume_specification`,
  external type spec and external trait spec, except:
  `std_specs`' spec-extension traits and the axioms about them (e.g. `group_iter_axioms`),
  which rustlib uses rather than duplicating;
  specs for `verus_builtin` items;
  and specs that rustlib can't verify yet and that rustlib or vstd needs,
  which rustlib would only duplicate as trusted specs
  (each kept with a comment saying why, e.g. `verus!` can't parse a `const trait`).
  These stay trusted with the embedded vstd.
  Where rustlib or vstd needs a gated spec, rustlib has its own (verified, or marked trusted in rustlib), equivalent to vstd's.
- **Unchecked specs on items with built-in meaning** are marked `#[verus::trusted(spec)]` in rustlib.
  First case: `*const T`'s `lt` / `le` / `gt` / `ge`
  (`eq`'s specs are vstd's `ptr_specs.rs` `assume_specification`s, kept under `verus_verify_core`).
- **Trait methods inherit only `trusted(spec)` (`--is-core` only; needed only if rustlib marks core traits trusted):**
  trusting a trait trusts its interface (generics, bounds, supertraits, associated types, method signatures and specs),
  not its default bodies, which are one overridable implementation.
  So a method of a trusted trait with no trust attribute of its own gets `TrustedSpec`:
  its default body isn't walked for closure and may not make assumptions.
  An explicit `#[verus::trusted]` on the method keeps it fully trusted; `untrusted` / `trusted(spec)` are unchanged.
  A trusted claim about a specific default method's behavior (e.g. vstd's `map_postcondition` about `Iterator::map`)
  refers to that method, so it needs `trusted(spec)` (or `trusted`),
  and in rustlib its body relies on the exec check (rustlib item 25).
  Outside `--is-core`, a trusted trait's methods are fully trusted, as before.
  rustlib marks the core traits the closure reaches `#[verus::trusted]` (`Iterator`, `From`, `Fn`, ops traits, ...),
  the types their signatures mention `#[verus::trusted]` (fields only, not impls),
  and the functions the closure reaches directly `trusted(spec)` (`mem::swap`, `mem::forget`, slice `len`, ...).
  Remaining gaps:
  - untrusted spec impls supply functions that trusted axioms constrain
    (e.g. an axiom about `Iterator::next`, with each iterator's impl untrusted);
  - exec bodies under a trusted spec rely on rustlib's exec check.
- **Diagnostic items:** under `--is-core --no-cheating`,
  a local item carrying a `verus::*` diagnostic item must be inside the pinned `mod vstd` / `mod verus_builtin`.
  (A duplicate is a rustc error only for names vstd defines; names it cfg's out under `verus_verify_core` are free.)
  Under other `--no-cheating` runs, such an item must be trusted,
  which covers a `--no-vstd` crate defining `verus::vstd::*` items;
  normal crates have none, so this costs nothing there.
- **Snapshot:** the `tcb-extraction` branch (`--emit-trust-manifest` and `verus-trust-audit`),
  which copies trusted source text verbatim.

### PRs

Two pairs, each a Verus PR with a rustlib PR that lands with it, then the rest:

| PR | Repo | Contents |
|---|---|---|
| vstd cfg-outs | Verus | cfg out, under `verus_verify_core`, vstd's specs for core items (all but the spec-extension traits and their axioms and the specs rustlib can't verify yet; see Decisions). Only affects `--is-core` builds. |
| sync specs | rustlib | with the cfg-outs: rustlib's own specs for the core items rustlib or vstd needs, equivalent to vstd's. |
| no-cheating (7c) | Verus | allow `--is-core` with `--no-cheating`; trust only the two top-level module declarations, pinned by path or hash and by `cfg`; the diagnostic-item rule. |
| built-in specs | rustlib | with 7c: `trusted(spec)` on pointer comparison and on whatever the audit finds. |
| exec check | rustlib | the CI check above |
| snapshot | Verus | `tcb-extraction`, extended for macros (below) |
| public specs | rustlib | follow-up, not specific to `--is-core`: `trusted(spec)` on every `pub fn` |

The guide doesn't cover `--is-core`.
With 7c, `--no-cheating` with `--is-core` trusts rustc's semantics,
Verus's models of upstream items with built-in meaning,
the embedded vstd and `verus_builtin`,
the local items their trusted items reference,
the items in the snapshot,
and the exec check.

### Local items the embedded vstd and `verus_builtin` depend on

These are rustlib core items that vstd's and `verus_builtin`'s trusted items
(axioms, `external_body`, spec-extension traits) reference, directly or through other items on the list.
They are trusted without being checked or marked.
For a trait, what's trusted is its interface (generics, bounds, supertraits, associated types, method signatures and specs),
not its default bodies; for a type, its fields and variants, not its impls;
for a function, its signature and spec.
The exec check (rustlib item 25) pins their exec code to upstream's,
so what this adds to the trust is the specs rustlib attaches to them.

Taken from the closure walk under the marker approach (rustlib 930458d4, whose comments give each item's reason).
Items rustlib already marked trusted for other reasons (e.g. `Option`, `Result`, `Clone`, the comparison traits)
satisfied the walk without a new marker and aren't listed; a full list needs a walk that ignores rustlib's markers.

Referenced directly by vstd or `verus_builtin`:

| Kind | Items |
|---|---|
| Traits | `Iterator`, `DoubleEndedIterator`, `IntoIterator`, `FromIterator`, `Sum`, `Step`; `From`; `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`; `Deref`, `DerefMut`; `Fn`, `FnMut`; `Try`; `Future`; `TrivialClone`; `fmt::{Octal, Binary, LowerHex, UpperHex, Pointer, LowerExp, UpperExp}` |
| Types | `array::IntoIter`; `iter::{Enumerate, Filter, Map, Rev, Skip, Take, Zip}`; `slice::{Iter, IterMut}`; `RangeFull`, `RangeFrom`, `RangeTo`, `RangeToInclusive`, `Bound`; `MaybeUninit`; `NonZero`; `Infallible` |
| Functions (spec only) | `mem::swap`, `mem::forget`; `MaybeUninit::assume_init`; `Into::into`, `TryInto::try_into`; `RangeBounds::start_bound` / `end_bound`; slice `len` |

Reached through those:

| Through | Items |
|---|---|
| `Iterator`'s signatures | the other adapters (`ArrayChunks`, `Chain`, `Cloned`, `Copied`, `Cycle`, `FilterMap`, `FlatMap`, `Flatten`, `Fuse`, `Inspect`, `Intersperse`, `IntersperseWith`, `MapWhile`, `MapWindows`, `Peekable`, `Scan`, `SkipWhile`, `StepBy`, `TakeWhile`) and their private parts (`FlattenCompat`, `MapWindowsInner`, `Buffer`); `ExactSizeIterator`, `Extend`, `Product`, `TrustedRandomAccessNoCoerce`, `Residual`, `ChangeOutputType` |
| `Try` | `FromResidual` |
| `array::IntoIter` | `InnerSized`, `PolymorphicIter`, `PartialDrop`, `IndexRange` |
| `Future::poll` | `Context`, `Poll`, `Waker`, `LocalWaker`, `RawWaker`, `RawWakerVTable`, `ExtData`, `AssertUnwindSafe`, `Any`, `TypeId` |
| `NonZero` | `ZeroablePrimitive` |

### Snapshot tool: macro-generated trusted items

rustlib has trusted items generated by local `macro_rules!`:
`is_power_of_two` and `to_ne_bytes` (`trusted(spec)` in `uint_impl!`, `core/src/num/uint_macros.rs`).
(vstd's, in `std_specs/num.rs`, are covered by pinning the embedded vstd.)
Wrapping them in `verus!` / `verus_impl!` doesn't help:
those macros keep the spans of the tokens they're given,
but these tokens come from the `macro_rules!` body, so rustc marks them as coming from its expansion.

`tcb-extraction` handles them as follows:
- `--emit-trust-manifest` rejects trusted code expanded from a local macro
  unless the macro's definition is marked `#[verus::trusted]` (`ExpansionChecker::check_span` in `no_cheating.rs`).
  We mark them; the snapshot then includes each trusted macro's full definition.
- Marking a macro doesn't make the items it generates trusted:
  an item's trust comes from its own attributes and its parents at the invocation site.
- `verus-trust-audit` stops with an error at any trusted item whose span comes from an expansion
  ("its expansion cannot yet be rendered", `render_node` in `src/lib.rs`),
  so no snapshot is produced for the whole crate.
- The manifest records each expanded item's `call_site` (the invocation, e.g. `uint_impl! { ... }` in `num/mod.rs`, with its `$SelfT` / `$BITS`),
  but the renderer doesn't read it.
  Only the nearest invocation is recorded,
  so an item from a macro invoked inside another macro would need the whole chain.

Needed: render a macro-generated trusted item as a reference to its trusted macro definition (already in the snapshot)
plus the invocation that produced it, instead of failing.

### To check

- Audit §1's "not yet checked" rows
  for other items where Verus uses rustlib's spec without checking it (each gets `trusted(spec)`).
- The full list of local items the embedded vstd depends on (above),
  including items rustlib already marks trusted.
- Known miss in the closure walk (not specific to `--is-core`):
  `RefChecker` checks method calls' type-dependent targets,
  but not type-relative paths in expressions (`Seq::<A>::empty()`, `T::method(x)`, `<S>::f()`),
  so a trusted item can call an untrusted associated function that way unnoticed.
- §1's to-checks: every inserted panic is proven unreachable,
  and drop glue never calls code with an unchecked precondition.
- The embedded modules are pinned by path, not hash:
  the vstd / builtin files in Verus's source tree can be edited after Verus is built.
  This trusts whoever controls the Verus installation; §3's hash would catch it.

## 5. Identifying the embedded vstd: the `--is-core` flag, not the crate ID

**Decision:** the embedded `mod vstd` / `mod verus_builtin` are trusted when the run has `--is-core`
and the module loads the source this Verus was built from (§4).
Verus doesn't also require the crate to be `CrateId::Core`.

### How 7c trusts them

`no_cheating::effective_trust` decides trust for the embedded modules (`is_vstd_in_core`), so every check that asks it agrees:
`no_cheating_trusted` on functions (which `well_formed.rs`'s `assumptions_allowed` reads),
`external_body` on external type specs (`rust_to_vir_adts.rs`; vstd has many, which `--is-core --no-cheating` would otherwise reject),
`assume_external_impl` and `assume_unsupported_attributes` (which vstd doesn't use).
`RefChecker` calls the same helper.
`effective_trust` takes the context rather than `tcx`, since it needs `--is-core` and the source-path cache.

Main's `assumptions_allowed` (#2568) instead trusted functions in any top-level `vstd` / `verus_builtin` module of a `CrateId::Core` crate,
by name alone, while `RefChecker` keyed on `--is-core`, so the two disagreed for a non-core `--is-core` crate.
That clause was unreachable on main (#3392 refused both stdlib flags under `--no-cheating`).
7c removes it.

### Flag vs. crate ID

- `--is-core` is a command-line flag; any crate can be run with it (every harness test crate is `test_crate`, importing the real core).
- `CrateId::Core` is a property of the crate: named `core` and defining the `sized` lang item.
- Neither implies the other: a `#![no_core]` crate named `core` can be run with `--is-stdlib-outside-of-core` instead
  (it is `CrateId::Core` but gets no embedded-vstd trust, since that needs `--is-core`).

Verus uses the crate ID where it matches items by path name, since names can be faked
(`get_rust_item`'s path-based items, `extern crate self as core`),
and the flag for how the run is set up
(local lang items, `--cfg verus_verify_core`, the `verus_builtin` extern, stability, external-item warnings).
Trusting the crate's own embedded modules is a question about the run, so it uses the flag.

The crate ID wouldn't add safety here.
What `well_formed.rs` needs to know is whether a module is genuine vstd,
and the crate ID doesn't answer that (main's clause trusted an edited `mod vstd` inside the real core);
the source pin does.
Genuine vstd is trusted wherever it is embedded, as when it is imported.
Checking the flag also keeps the checks testable in the harness, whose crates can't be `CrateId::Core`.

| Case | Main's clause (crate ID + name) | 7c (flag + pinned source) |
|---|---|---|
| real core, `--is-core`, Verus's own vstd | trusted | trusted |
| real core, `--is-core`, inline or edited `mod vstd` | trusted | rejected |
| `CrateId::Core` with `--is-stdlib-outside-of-core` | trusted, unchecked | not trusted |
| non-core crate, `--is-core`, Verus's own vstd | not trusted | trusted (same as importing vstd) |

Cost: `well_formed.rs` relies on `rust_verify` setting `no_cheating_trusted` correctly,
as it already does for `#[verus::trusted]` items.

### Not adopted: require `CrateId::Core` for `--is-core` under `--no-cheating`

A separate rule, near the lang-item check in `verifier.rs`
(with `CrateId::Alloc` for `--is-stdlib-outside-of-core`; std has no crate ID, so it couldn't use the flag under `--no-cheating`).
It would stop a non-core crate from using `--is-core --no-cheating` to define its own lang items,
e.g. a `#![no_core]` crate `mycore` with `impl u32 { pub const MAX: u32 = 0; }`,
for which Verus substitutes `4294967295` (§1's `MAX` example).
Not adopted:
- It doesn't stop a fake `#![no_core]` crate named `core`, which every option allows;
  whoever can pass the flag can also name the crate `core`.
- No harness test crate is `CrateId::Core`,
  so the negative tests (inline `mod vstd`, diagnostic items, `external_body`) would have no coverage;
  rustlib's `make core` only exercises the passing path.

### What `--no-cheating` with the stdlib flags still trusts

The flags' relaxations, and how 7c handles each:

| Relaxation | 7c |
|---|---|
| vstd / `verus_builtin` embedded as modules | pinned to Verus's own source; `--cfg` and `@file` refused |
| local `verus::*` diagnostic items | must be in the pinned modules |
| local lang items, so items with built-in meaning are the crate's source | not checked (§1); for rustlib, the exec check (rustlib item 25, not yet built) and `trusted(spec)` (item 26) |
| stability override, skipped external-item warnings | no soundness effect |

Other remaining gaps are under §4's "To check" and in `MERGE_TODO.md`
(the exec check, the §1 audit, the local items the embedded vstd depends on, trait default bodies, the snapshot tool).

# vstd cfg-outs / rustlib spec syncing: summary (updated 2026-12-10)

verus `verify-rustlib-cfg-outs` (through `54a35e929`), rustlib `sync-specs` (through `b2977fdb`); committed.
Builds (session 5): `make core` 0 errors, `make alloc` 0 errors (both after verusfmt).
Handoff log with history: `CFG_OUTS_LOG.md` (repo root).

Rule (user direction, 2026-12-08): except for intrinsics, a spec that rustlib would only duplicate
(a trusted `Ex*` external spec or `assume_specification`) and that rustlib or vstd needs
stays in vstd, built under `verus_verify_core` too, with a comment saying why rustlib can't verify it yet.
One that neither needs is gated, with a brief comment that it's not verified in rustlib yet
but not needed by rustlib or vstd yet.
rustlib gets only real items in `verus!` and verified functions.
New trusted specs and verification go on rustlib branch `sync-specs-verified`, not `sync-specs`
(`size_of_val` / `align_of_val`: commit `50a09c97`).

## 1. Core specs still built in vstd under `verus_verify_core`

Everything else for core items is gated with `#[cfg(not(verus_verify_core))]`.
Every core-related `assume_specification`, external type/trait spec and axiom that is still built
has a "Built under `verus_verify_core` too" comment with its reason
(per item, or one comment over a group or file).
Checked by scanning the built modules; vstd's own ghost-model axioms (layout, slice/array, modes, raw_ptr, ...) are out of scope.
Reasons used, besides the table below:
- extension traits: the `*Spec` trait they generate is part of vstd's API (vstd's specs, its impls for std types, rustlib);
- `verus_builtin` targets (`ExInteger`, `ExSpecOrd`, `ExStructural`, `ExIeeeFloatCast`, `Tracked` / `Ghost` clone, function.rs): not core items;
- axioms (adapter `*_postcondition`s, ManuallyDrop, Pin, `RangeInclusive`, `spec_from_*`):
  what they constrain is uninterpreted in vstd, so rustlib can't prove them yet;
- `Option::tracked_take`: a ghost primitive, not a core item.

### rustlib's trusted closure can't hold them
| item | file | reason | needed by |
|---|---|---|---|
| `ExArrayIntoIter` | std_specs/array.rs | `array::IntoIter`'s fields | array `for` loops |
| `<&[T; N] as IntoIterator>::into_iter` | array.rs | `IntoIterator` | `for` loops over `&[T; N]` |
| `ExIntoIterator`, `<I as IntoIterator>::into_iter` | std_specs/iter.rs | `Iterator` | every `for` loop |
| `<&[T] as IntoIterator>::into_iter` | std_specs/slice.rs | `IntoIterator` | slice `for` loops |
| `<Range<A> as Iterator>::next` | std_specs/range.rs | `Iterator` | range `for` loops |
| `RangeBounds` impl specs (`start_bound` / `end_bound`, 14) | std_specs/range.rs | `RangeBounds`' default `contains` body | slice range helpers |
| `Result::from_residual` | std_specs/control_flow.rs | `From` | `?` on `Result` |
| `<T as Into<U>>::into` | std_specs/convert.rs | `From`; rustlib's blanket impl is a `const impl` | alloc `raw_vec` (`.into()` to `TryReserveError`) |
| fmt.rs: everything but `ExError` | std_specs/fmt.rs | `dyn Write`, `rt::Argument` | `panic!`/`format_args!`, `derive(Debug)` |

### rustlib can't verify them yet (would only duplicate them)
| item | file | why rustlib can't verify it yet |
|---|---|---|
| `ExClone`, `ExTrivialClone` | std_specs/clone.rs | `const trait`s, which `verus!` can't parse |
| `ExDefault` | std_specs/default.rs | `const trait` |
| `ExEq` | std_specs/cmp.rs | `const trait` |
| `ExFnOnce` / `ExFnMut` / `ExFn` | std_specs/core.rs | `const trait`s |
| `ExResidual` | std_specs/control_flow.rs | `const trait` |
| `ExDestruct` (as at HEAD: `cfg(verus_verify_core)` only, private) | std_specs/core.rs | `const trait` |
| `ExFreeze` | std_specs/core.rs | `auto trait`, which `verus!` can't parse |
| `ExHasher`, `ExHash` | std_specs/core.rs | wrapping the traits in `verus!` would bring in their default method bodies (see flag 4) |
| `ExPtrPointee` | std_specs/core.rs | wrapping `Pointee` in `verus!` breaks the lifetime check |
| `ExThin` | std_specs/core.rs | trait alias, which `verus!` can't declare |
| Try `branch` / `from_output` / `from_residual` for Option / Result / ControlFlow (8) | std_specs/control_flow.rs | the impls are `const impl`s |
| `mem::swap` | std_specs/core.rs | body calls `typed_swap_nonoverlapping`, which has no spec |
| `ExMaybeUninit`, MaybeUninit `new` / `uninit` / `assume_init(_ref/_mut)` | std_specs/maybe_uninit.rs | union; `mem_contents` is uninterpreted, not connected to its fields |
| `ManuallyDrop::new` | std_specs/manually_drop.rs | vstd's view is uninterpreted, not connected to rustlib's field |
| `Range::contains`, `RangeInclusive::contains` / `is_empty` / `new` | std_specs/range.rs | `contains` calls `RangeBounds::contains` (no spec); `RangeInclusive`'s view is uninterpreted |
| `ExIter` / `ExIterMut`, `<[T]>::iter` / `iter_mut` | std_specs/slice.rs | raw-pointer fields, not connected to the iterator model |
| raw ptr `eq` (`*const` / `*mut`) | raw_ptr/ptr_specs.rs | Verus reads the primitive `==` in the body as a recursive call |

### Extension traits (kept by the rules)
`ExPartialEq` / `ExPartialOrd` / `ExOrd` (cmp), `ExFrom` / `ExInto` / `ExTryFrom` / `ExTryInto` (convert),
`ExTry` / `ExFromResidual` (control_flow), `ExBorrow` (borrow), `ExIterator`, `ExDoubleEndedIterator`, `ExExactSizeIterator`,
`ExFromIterator`, `ExSum`, `ExIterStep` (iter), the ops traits (ops.rs macros), the fmt traits (fmt.rs macro), `RangeBoundsSpec` (range).
(`ExIndex` / `ExIndexMut` / `ExDeref` / `ExDerefMut` were already gated at HEAD; rustlib has its own.)

### verus_builtin targets (not core items)
`ExInteger`, `ExSpecOrd`, `ExStructural` (std_specs/core.rs), function.rs (`FnProof` etc.), `ExIeeeFloatCast` (float.rs),
`Tracked` / `Ghost` clone (std_specs/clone.rs).

### Axioms (non-extension) still built
`group_pin_axioms`, `group_manually_drop_axioms` (`axiom_manually_drop_has_resolved`),
`group_control_flow_axioms` (`spec_from_blanket_identity`, `spec_from_from_spec`, try-law axioms),
`group_range_axioms`, `group_iter_axioms` (the adapter `*_postcondition`s).

## 2. rustlib changes (all in `verified-1.100.0/core/src` unless noted)

| vstd spec (now gated) | rustlib replacement | how |
|---|---|---|
| ExPhantomData, ExOrdering, ExControlFlow, ExAssertParamIsClone, ExAssertParamIsEq, fmt::Error, Pin, ManuallyDrop, TryFromIntError, IntErrorKind, Range* types, Bound, Tuple, Copy, MetaSized, iterator adapters | the real item | `verus!` around it |
| Option `is_some` / `is_none` / `unwrap_or` / `map`; Result `is_ok` / `is_err` / `unwrap`; `likely` / `unlikely`; `hint::unreachable_unchecked` | the real fn | verified in `verus_impl!` / `verus!`, `trusted(spec)` |
| Option `as_ref` / `expect` / `unwrap_or_else` / `unwrap_or_default` / `ok_or_else` / `and_then` / `insert` / `copied` / `cloned`; Result `is_ok_and` / `is_err_and` / `ok` / `err` / `as_ref` / `map_or(_else)` / `inspect(_err)` / `expect(_err)` / `unwrap_err` / `unwrap_or_default` / `and(_then)` / `or(_else)` / `unwrap_or(_else)` / `unwrap_err_unchecked` / `transpose` / `flatten` (`30e684a8`) | the real fn | verified in `verus_impl!` / `verus!`, `trusted(spec)` |
| raw ptr `addr` (`*const` / `*mut`) (`b2977fdb`) | const_ptr.rs / mut_ptr.rs | verified via `transmute_verus` and new proof fns `transmute_{const,mut}_ptr_usize` (ptr/mod.rs); `cast` given a `returns` spec |
| `intrinsics::unreachable`, `cold_path` | specs/intrinsics.rs | trusted `assume_specification` (intrinsics: exception to the rule) |

Gated with no rustlib replacement needed (build passes without): int clone / eq / ne / cmp / partial_cmp / lt / le / gt / ge,
bool / char / f32 / f64 / `&A` cmp specs, f32 / f64 clone and arithmetic, `min` / `max` / `*_by(_key)`, `bool::then`, `must_use`,
`panic` / `panic_fmt` / `assert_failed`, ExAssertKind, ExDuration, ExAllocator(Clone), ExBorrow (core.rs), ExCopy, ExTuple, ExMetaSized,
Option / Result methods other than the above, Pin / ManuallyDrop / MaybeUninit methods other than the above,
`Into` / `TryInto` / `TryFrom` blanket specs (except `into`),
int `From` / `TryFrom` macros, `as_slice`, slice `is_empty` / `len`, `size_of(_val)` / `align_of(_val)`, `ptr::null(_mut)`, `with_addr`, `from_le_bytes`.

Targets of specs kept in vstd (section 1) aren't marked `trusted(spec)` in rustlib:
they're as at HEAD, and the build doesn't need the marker.

## 3. Flags (differences from vstd or from the usual rules)
1. Types vstd had as `external_body` (opaque) are now transparent verified types with private fields:
   Pin, ManuallyDrop, Range types (RangeInclusive newly trusted, as a lang item; Range already was), iterator adapters, TryFromIntError, IntErrorKind.
   vstd's uninterpreted views of ManuallyDrop and RangeInclusive stay unconnected to the fields,
   which is why `ManuallyDrop::new` and `RangeInclusive::new` keep vstd's trusted specs rather than being verified.
2. Pin's `Ptr` parameter: vstd marks it `accept_recursive_types(P)`; rustlib's `Pin` (core/src/pin.rs:1094) has `reject_recursive_types_in_ground_variants(Ptr)`.
   - Why: rustlib's `Pin` is a transparent struct (in `verus!`, because its derives read the field and so it can't be `external_body`),
     and Verus allows `accept_recursive_types` only on `external_body` types.
   - The rustlib attribute is Verus's default (rust_to_vir_base.rs:2209), so it's the same as writing no attribute; it only makes the choice visible.
   - Effect on users: with vstd's spec, Verus counts any `Pin<...>` field as a base case without looking inside it.
     Now it looks at `Ptr`, so a user datatype that refers to itself through `Pin` (e.g. `enum List { Cons(Pin<Box<List>>), Nil }`)
     needs a variant that doesn't, as it would through `Box` or `Option`. That example still builds; `struct S { p: Pin<Box<S>> }` doesn't.
   - The `Pin` specs (`View`, `pointer()`, `group_pin_axioms`) are unchanged; core and alloc build.
3. `hint::unreachable_unchecked`: verified (`requires false`) with its `assert_unsafe_precondition!` call commented out ("TODO: add back in", rustlib precedent).
4. `ExHasher` / `ExHash` reason is inferred: `Hash` and `Hasher` aren't `const` or `auto` traits,
   so `verus!` could parse them; the comment says wrapping them would bring in their default method bodies. Not tested.
5. `Result::unwrap_failed` and `Option::expect_failed`: `external_body` + `requires false`, following rustlib's `Option::unwrap_failed`; the CLAUDE.md "never add external_body" rule allows only the port stubs.
6. `Option::map`, `unwrap_or_else`, `cloned` etc. use `spec_unwrap(x)` for vstd's `x.unwrap()`. Same meaning.
7. verusfmt reformatted upstream lines now inside `verus!` (enum variants in ControlFlow / Bound, empty trait bodies in marker.rs, attribute comment spacing in range.rs).
8. `raw_ptr/ptr_specs.rs` (a trusted raw_ptr file): `addr` assume_specs gated (rustlib now verifies `addr`); comments added on the `eq` specs, which are as at HEAD.
9. Trusted set grows in rustlib: `Default` and `fmt::Display` marked `#[verus::trusted]`, `panic_display` `trusted(spec)`
   (`Default` for the `unwrap_or_default` specs; `Display` / `panic_display` for `expect_failed`).
10. `*const` / `*mut` `cast`: `trusted(spec)` with no spec at HEAD; now has a `returns` spec (needed to verify `addr`).

## 4. Equivalence with vstd
- Verified replacements prove the same postconditions as vstd's assume_specs (Option / Result queries, `unwrap`, `likely` / `unlikely`, `map`);
  `is_some` etc. add `no_unwind` like vstd.
  Not yet compared line by line: the Dec 10 Option / Result batch (section 2); its `no_unwind`s match vstd's (`as_ref`, `ok`, `err`).
- Pre-existing pairs (rustlib items with their own specs, vstd gated): see /private/tmp/claude-503/s/852574710402/scratchpad/spec_compare.md (unchanged this session).

## 5. DECISIONS FOR USER
1. `<T as Into<U>>::into` kept built in vstd (convert.rs). Alternatives: trusted assume_spec in rustlib next to the blanket impl
   (would need `From` marked trusted, pulling `From::from` in), or leave gated and give alloc's raw_vec explicit `From::from` calls.
   Under the new rule, keeping it in vstd is the default.
2. `ManuallyDrop::new` (vstd's trusted spec) vs connecting vstd's `view` to the field
   (which would let `new` / `into_inner` be verified, but changes the View model vstd exposes).
3. Option / Result fns verified in place (`map` and the Dec 10 batch, chosen) vs vstd's trusted assume_specs.
4. Pre-existing rustlib duplicates (`ExIndex` / `ExIndexMut` / `ExDeref` / `ExDerefMut`, `slice/index.rs`, `zip.rs`): left as they were at HEAD;
   the new rule would move them to vstd too.
5. All flags in section 3 are still open (new: 9, trusted `Default` / `Display` / `panic_display`; 10, `cast` spec).

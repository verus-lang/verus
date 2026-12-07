# Unwinding specs for `Iterator` methods

vstd's `ExIterator` (`source/vstd/std_specs/iter.rs`) doesn't yet say when its methods can panic.
This note proposes non-prophetic spec functions that let `no_unwind when` clauses
rule out every way a method like `last` or `count` can panic.

## The problem

Verus has no "may panic" clause.
An exec function may unwind unless its spec has `no_unwind` or `no_unwind when <cond>`.
For a `no_unwind when` clause to be useful,
`<cond>` has to rule out every panic:

- `next` panicking, e.g. a `map` closure that panics, or `(0..)` overflowing under overflow checks;
- the method panicking on an infinite iterator instead of looping forever, e.g. rustlib's `Repeat::last` and `Repeat::count` are `panic!("iterator is infinite")`
  (`Repeat` is outside `verus!` and has no `IteratorSpec` impl yet, but a future spec for it, or for another infinite iterator, must account for this);
- `count` overflowing `usize`.

### Prophetic conditions are not enough

Verus accepts prophetic spec functions (`remaining()`, `produces()`) in `no_unwind when`
(`source/vir/src/modes.rs`, the `UnwindSpec::NoUnwindWhen` case checks only the mode, unlike `decreases`).
But a prophecy constrains only what the execution actually observes.
If a method panics before it consumes the iterator, nothing constrains the prophecy.

The trusted spec of `count` (under `cfg(verus_verify_core)`) used to have this clause,
which was removed because it is unsound:

```rust
fn count(self) -> (ret: usize)
    ...
    no_unwind when
        self.remaining().len() <= usize::MAX
;
```

Counterexample: `v.into_iter().map(f).count()` with a closure `f` that panics.
`map_postcondition` gives the `Map`'s `remaining().len()` as `v`'s length, so the clause holds,
but the first `next` panics.
`next`'s spec allows this: it has no `no_unwind`,
and `produces()[k]` is false for an item whose production gets stuck (panics or diverges),
but that item still counts in `remaining()`.
An infinite iterator whose `count` panics without consuming it (like `Repeat::count`) would be another counterexample,
since then nothing constrains `remaining()`.
The clause also doesn't require `obeys_prophetic_iter_laws()`,
without which `remaining()` says nothing.
Don't add it back as is; use the clause under [Clauses](#clauses).

For the same reason, `count`'s `requires self.remaining().len() <= usize::MAX`
is necessary but not sufficient for a call not to unwind.
Following vstd's convention (e.g. `Option::unwrap` requires `is_some()`,
but `Option::map` doesn't rule out its closure panicking),
it rules out only the panic `count` itself causes:
overflow, which panics with overflow checks and otherwise makes `ret` wrap around.
Panics in `next` belong to `next`, as in the `map` example above.

So the conditions that rule out panics in `next` and panics on infinite iterators must be non-prophetic.

## Design

### `next_no_unwind`

A new spec function on `IteratorSpec`:

```rust
/// `next` does not unwind from this state,
/// and this is preserved by `next`.
spec fn next_no_unwind(&self) -> bool;
```

- `next` gets `no_unwind when old(self).next_no_unwind()`.
- `iter_state_preserved!` adds `(*($after)).next_no_unwind() == (*($before)).next_no_unwind()`,
  so every `&mut self` method, not just `next`, preserves it.

### Finiteness from `decrease()`

No new function.
Under `obeys_prophetic_iter_laws()`, `iter_state_preserved!` preserves `decrease() is Some`,
and `next` ensures that each call returning `Some` strictly decreases the metric.
So `decrease() is Some` means the iterator is finite.
`Repeat` has no metric, so it is ruled out.

The cost is that a finite iterator with no metric can't get `no_unwind`.
The alternative is a separate non-prophetic `is_finite()`.

### Clauses

```rust
fn last(self) -> (ret: Option<Self::Item>)
    ...
    no_unwind when
        self.obeys_prophetic_iter_laws() && self.next_no_unwind() && self.decrease() is Some
;

fn count(self) -> (ret: usize)
    ...
    no_unwind when
        self.obeys_prophetic_iter_laws() && self.next_no_unwind() && self.decrease() is Some
        && self.remaining().len() <= usize::MAX
;
```

For `count`, the first three conditions leave overflow as the only way to panic.
Overflow happens only after more than `usize::MAX` items have actually been produced,
and the prophecy must agree with that,
so the prophetic length check is sound once the non-prophetic conditions hold.

The same pattern applies to other consuming methods (`fold`, `for_each`, `max`, ...),
with extra conditions for their closures where needed.

### Definitions per iterator

| Iterator | `next_no_unwind` |
|---|---|
| `&mut I`, `Rev`, `Skip`, `Take` | the inner iterator's |
| `Zip` | both inner iterators' |
| `Map`, `Filter` | uninterpreted: Verus can't say that a closure doesn't unwind |
| `Enumerate` | uninterpreted: its counter can overflow under overflow checks |
| concrete iterators (rustlib) | per type, e.g. `true` for slice iterators |

### Not covered

An item's `Drop` panicking while `last` or `count` drops items is ignored,
as elsewhere in Verus.

## Open questions

- Finiteness: `decrease() is Some`, or a separate `is_finite()`?
- Name: `next_no_unwind`?

## Until then

Like `next`, the other methods' specs don't mention panics:
they have no `no_unwind` clause, so any call may unwind,
and their ensures only describe a normal return.

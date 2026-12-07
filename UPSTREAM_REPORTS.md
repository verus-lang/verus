# Draft upstream reports

Not filed; optional (neither blocks anything).

## 1. `d as int` on a generic `d: B` loses its `int` type when the result stays boxed (since #2908)

Since #2908, `UnaryOp::CastToInteger` on a type-parameter value reuses the boxed value and relabels its type as `int`.
The solver only knows the value is a `B`,
so axioms that need an `int` don't apply wherever the result stays boxed,
for example as a closure result or a `Seq<int>` element.
Before #2908, the cast unboxed the value, and reboxing it gave it the `int` type.

```rust
use vstd::prelude::*;

verus! {

proof fn closure_result<B: Integer>(s: Seq<B>) {
    assert(s.map(|i, d: B| d as int).len() == s.len());  // FAILS
}

proof fn seq_element<B: Integer>(s: Seq<int>, d: B) {
    assert(s.push(d as int).len() == s.len() + 1);  // FAILS
}

// Both verify: the arithmetic unboxes the result; `u8` is concrete.
proof fn plus_zero<B: Integer>(s: Seq<B>) {
    assert(s.map(|i, d: B| (d as int) + 0).len() == s.len());
}
proof fn concrete(s: Seq<int>, d: u8) {
    assert(s.push(d as int).len() == s.len() + 1);
}

fn main() {}

} // verus!
```

Possible fixes: rebox properly where the cast result is used as a boxed `int`,
or add an axiom saying a boxed value of type `B: Integer` is also a boxed `int`.

## 2. `external_trait_extension` doesn't copy the trait's `cfg` attributes to the generated items

`#[verifier::external_trait_extension(TSpec via TSpecImpl)]` generates the traits `TSpec` and `TSpecImpl` and a blanket impl,
all with no attributes (`new_trait_from` / `new_impl_for_trait` in `builtin_macros/src/syntax_trait.rs`).
If the external trait specification has a `cfg`, the generated items ignore it and are still emitted when the `cfg` is off.

We hit this putting `#[cfg(not(verus_verify_core))]` on vstd's `ExSliceIndex`.
In core mode, the generated `SliceIndexSpec` / `SliceIndexSpecImpl` were still emitted,
and verification failed with `trait core::slice::index::SliceIndex not declared to Verus`.
The workaround is to wrap the whole thing in a cfg'd `verus! { ... }` block.

Possible fix: copy the trait's `cfg` / `cfg_attr` attributes to the generated traits and blanket impl.

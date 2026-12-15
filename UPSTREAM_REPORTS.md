# Draft upstream reports

Not filed; optional (neither blocks anything).

## `external_trait_extension` doesn't copy the trait's `cfg` attributes to the generated items

`#[verifier::external_trait_extension(TSpec via TSpecImpl)]` generates the traits `TSpec` and `TSpecImpl` and a blanket impl,
all with no attributes (`new_trait_from` / `new_impl_for_trait` in `builtin_macros/src/syntax_trait.rs`).
If the external trait specification has a `cfg`, the generated items ignore it and are still emitted when the `cfg` is off.

We hit this putting `#[cfg(not(verus_verify_core))]` on vstd's `ExSliceIndex`.
In core mode, the generated `SliceIndexSpec` / `SliceIndexSpecImpl` were still emitted,
and verification failed with `trait core::slice::index::SliceIndex not declared to Verus`.
The workaround is to wrap the whole thing in a cfg'd `verus! { ... }` block.

Possible fix: copy the trait's `cfg` / `cfg_attr` attributes to the generated traits and blanket impl.

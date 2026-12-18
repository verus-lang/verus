# Assumptions and trusted components

Often times, it's not possible to verify every line of code and some things need to be
_assumed_. In such cases, the ultimate correctness of the code is dependent not just
on verification but on the assumptions being made.

Assumptions can be introduced through the following mechanisms:

 * An [`assume`](./requires_ensures.md) statement
 * An axiom - any function introduced with [`#[verifier::external_body]`](./calling-unverified-from-verified.md) or declared as an `axiom fn`
 * An axiomatic specification - any exec function introduced with `#[verifier::external_body]`, `#[verifier::external_fn_specification]`, or `assume_specification`.
 * `#[verifier::external]` (See below.)

The `--no-cheating` command-line flag can help identify and control such assumptions
in your code base.

Types (structs and enums) can also be marked as `#[verifier::external_body]`,
though to be pedantic, this does not introduce a new assumption _per se_.
In practice, though, such types are usually associated with additional assumptions
to make them useful.

To control where these assumptions may appear, Verus offers a [`--no-cheating` mode](#no-cheating-mode)
that confines them to explicitly trusted code.

### The `#[verifier::external]` attribute

The `#[verifier::external]` annotation tells Verus to ignore an item entirely.
It can be applied to any item - a function, trait, trait implementation, type, etc.

For many items (functions, types, trait declarations), this does not, _on its own_,
introduce any new "assumptions" about that item.
Attempting to call an `external` function from a verified
function, for example, will result in an error from Verus. In practice, a developer
will often call an `external` function (say `f`) from an `external_body` function (say `g`),
in which case, the `external_body` attribute introduces assumptions about `g`, thus
_indirectly_ introducing assumptions about `f`.

Furthermore, adding `#[verifier::external]` to a _trait implementation_ requires even more
careful consideration, as Verus relies on rustc's trait-checking for some things,
so trait implementations can sometimes affect what code gets accepted or rejected.

For example:

```rust
#[verifier::external]
unsafe impl Send for X { }
```

## Trust in rustc's lifetime and borrow checking

For exec code, Verus relies on rustc to check lifetimes and borrows: verified code is also compiled by rustc,
and Verus assumes that the references in it obey Rust's rules. A specification can describe the state of a
program only if no two live references alias. A soundness bug in rustc's lifetime or borrow check therefore
becomes a bug in the proof: Verus can verify a false `ensures`, and the compiled program can read freed memory.
`#![forbid(unsafe_code)]` does not help, because these bugs are in rustc's safe subset. (Code that Verus does not
verify, such as `#[verifier::external]` items, is outside of this discussion: Verus does not look at it, and rustc
checks it as usual.)

Several such bugs are known and open in rustc. Verus rejects the shapes of three of them in verified code, so that
a program that uses them is an error instead of a proof. This is conservative: each rule rejects some correct code,
and the error message names the bound and the rustc issue.

| rustc issue | state in rustc (checked 18 December) | what it is | in Verus |
|---|---|---|---|
| [#100051](https://github.com/rust-lang/rust/issues/100051) | open, `I-unsound`, `P-high` | An impl assumes an outlives bound that its header implies only through a projection (`impl<'a, 'b> Tr<'a, 'b> for <&'b &'a () as Trait>::Type`), and no caller proves it. | Rejected: [implied bounds from unnormalized types](#implied-bounds-from-types-before-normalization). |
| [#164416](https://github.com/rust-lang/rust/issues/164416) | open, `I-unsound` | The same, through a projection whose arguments contain a higher-ranked `dyn` type, in a function signature. | Rejected: same rule. |
| [#84591](https://github.com/rust-lang/rust/issues/84591) | open, `I-unsound`, `P-high` | A higher-ranked bound `S: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()>` is elaborated to `S: for<'a, 'b> Supertrait<'a, 'b>`, which has lost the bound `'a: 'b` that the arguments of the first imply. | Rejected: [higher-ranked bounds that lose an implied bound](#higher-ranked-bounds-that-lose-an-implied-bound). |
| [#160598](https://github.com/rust-lang/rust/issues/160598) | open, `I-unsound` | rustc's check of a two-phase borrow (`v.insert(match c { false => break 'b, true => 1 })`) treats the borrow as not yet activated at a later `&v`, although the call may have happened on another path. | Not rejected. A verified program with this shape verifies and compiles. |
| [#25860](https://github.com/rust-lang/rust/issues/25860) | open (not re-checked) | Implied bounds on nested references and variance: a function can be used at a type that no longer implies the bound that it assumes. | Not rejected. Function pointer types, one route to it, are not supported by Verus. Other routes (trait impls) are not checked here. |

This list is not complete. It contains the issues that were found to reach verified code, and it is only as good
as the search that found them. Other open issues with the label `I-unsound` in rustc's repository can have the same
effect, in particular those about implied bounds, higher-ranked types, variance and the borrow checker's
handling of control flow. When a program relies on the absence of aliasing for its safety, rustc's own bugs are
part of the trusted computing base, and so is the version of rustc that compiles the program.

The rules apply to verified items: functions, impls and traits that Verus verifies, and the types
that Verus converts. Items that are `#[verifier::external]`, and code in a crate that Verus does not verify, are not
checked.

### Implied bounds from types before normalization

When rustc checks a function or an impl, it assumes the outlives bounds that the item's types imply: the
parameter and result types of a function (`&'a &'b u8` implies `'b: 'a`), the self type and the trait arguments of
an impl. A caller proves these bounds by the well-formedness of the types it passes. rustc computes part of the
bounds from a type before it normalizes the projections in the type, but a caller sees the normalized type, so
a bound that comes from the arguments of a projection (`<&'b &'a () as Trait>::Type` is `()` for a caller) is
assumed by the item and proven by nobody ([#100051](https://github.com/rust-lang/rust/issues/100051),
[#164416](https://github.com/rust-lang/rust/issues/164416)).

Verus asks rustc for the outlives bounds of each type that the item assumes to be well-formed (its
`implied_outlives_bounds` query, the one rustc's borrow checker uses), and rejects the item when one of the bounds
is not trivial (`'r: 'r`, `'static: 'r`), and follows neither from the bounds of the same types after normalization
(in the environment of the item, and in one without the trait bounds that a caller proves by impls) nor
from the explicit bounds of the item (`where 'a: 'b`, `T: 'a`). A function signature that contains a projection
whose arguments contain a higher-ranked `dyn` type (`<dyn for<'h> Tr<'h> as Tr<'b>>::Out`) is rejected as well. The
rules fail closed: a type that rustc cannot normalize or whose bounds cannot be computed is rejected.

To fix a rejected item, state the bound (`where 'a: 'b`, `T: 'a`), or write the normalized type instead of the
projection.

### Higher-ranked bounds that lose an implied bound

For a higher-ranked bound in a where-clause, a supertrait bound, an associated type bound, an `impl Trait` or a
`dyn` type, Verus replaces the bound lifetimes by fresh ones and computes the outlives bounds that the arguments of
the bound imply, as above. rustc elaborates such a bound to the bounds of the supertraits under the same binder
(`F: for<'a> Fn(&'a T)` also gives `F: for<'a> FnOnce(&'a T)`). Verus rejects the bound when an elaborated bound that
mentions a lifetime of the binder does not imply a non-trivial outlives bound involving a lifetime of the binder
that the original implies, and the explicit bounds of the item do not state it. Bounds such as `F: Fn(&T)` are not
affected, because `Fn` and its supertraits take the same arguments.

## No-cheating mode

By default, Verus lets you introduce unverified assumptions through the mechanisms above.
To increase your project's assurance, we recommend using the `--no-cheating` command-line flag,
which prohibits all such "cheating" by default and forces assumptions to be confined to
explicitly trusted, auditable code.

When Verus is run with `--no-cheating`, the following are rejected anywhere assumptions are not
explicitly allowed:

 * [`assume`](./requires_ensures.md#assert-and-assume) and `admit`
 * [`#[verifier::external_body]`](./calling-unverified-from-verified.md) on functions (including axioms)
 * [`assume_specification`](./reference-assume-specification.md) and `#[verifier::external_fn_specification]`
 * [`#[verifier::assume_termination]`](./reference-attributes.md#verifierassume_termination)
 * [`#[verifier::assume_external_impl]`](./reference-attributes.md#verifierassume_external_impl)
 * calls enabled by `externals_available_without_declaration`
 * [`#[verifier::assume_compatibility_with_trait_spec]`](./reference-attributes.md#verifierassume_compatibility_with_trait_spec)
 * [`#[verifier::assume_unsupported_attributes]`](./reference-attributes.md#verifierassume_unsupported_attributes)

(`#[verifier::external]` is not affected, since on its own it does not introduce an assumption.)

Some macros provided with Verus generate assumptions. Since generated code is untrusted by
default, these macros are rejected under `--no-cheating`. Currently, this applies to
[`exec_spec_verified!`](./exec_spec.md#assumption-about-derived-hash) invocations that define
structs or enums, which assume that equal values of the generated exec types hash identically
(Verus does not reason about derived `Hash` impls).

### Marking trusted code

Code is untrusted by default. Use `#[verus::trusted]` to permit assumptions in a file, module,
or item.  An inner attribute applies at file level:

```rust
// environment.rs
#![verus::trusted]
```

Use outer attributes at the module or item level:
```rust
#[verus::trusted]
mod environment;
```

The trusted label is inherited by child items. A child can opt back into normal
no-cheating checking with `#[verus::untrusted]`.  Once an item is explicitly
marked `untrusted`, none of its descendants may use `trusted` or `trusted(spec)`.

```rust
#[verus::trusted]
mod environment {
    // Trusted through inheritance.
    proof fn platform_axiom() {
        assume(platform_property());
    }

    // Assumptions are prohibited here and in all descendants.
    #[verus::untrusted]
    mod verified_model {
        // ...
    }
}
```

### Trusted closure

Trusted code must be transitively closed within its crate: every local item referenced by trusted
code must also be trusted.  This way, changes to untrusted code within the crate cannot affect
the assumptions, definitions, etc. made by trusted code.

References to [`vstd`](./vstd.md) and other external crates are allowed.
Crate-root `use` declarations are ignored as closure roots, but a reference
through such an import is checked against the actual item it resolves to.

Untrusted code may freely reference trusted code. This gives the trusted base a clear dependency
boundary and keeps the code that must be audited self-contained.

### Trusting only a function specification

A function may use `#[verus::trusted(spec)]`. This marks only the function's interface as trusted:

 * its Rust type signature, generic bounds, and associated types;
 * its Verus specification, including `requires`, `recommends`, `ensures`, `returns`, `decreases`,
   invariant-mask, unwind, and related clauses.

The implementation body remains untrusted: it may not contain `assume`, `external_body`, or any
other construct prohibited by `--no-cheating`. References made only by the implementation body
are not part of the trusted reference-closure check, so the body may call ordinary untrusted code.
`trusted(spec)` may only be applied directly to a function.

### Example

```rust
// lib.rs (crate root)
// Trusted models of the environment and external dependencies live here:
#[verus::trusted]
mod trusted;

// ...the rest of the crate is fully verified, with no assumptions...
```

```rust
// trusted.rs
use vstd::prelude::*;

verus! {

// OK: assumptions are allowed because the module is trusted.
pub proof fn environment_axiom()
    ensures some_property(),
{
    assume(some_property());
}

}
```

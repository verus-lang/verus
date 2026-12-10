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

`--no-cheating` also refuses command-line options that skip checks or restrict verification to part of the crate:
`--verify-root`, `--verify-module`, `--verify-only-module`, `--verify-function`,
`--no-lifetime`, `--no-erasure-check`, `--no-trait-conflicts`, `--is-vstd`,
`-V allow-inline-air` and `-V ignore-unexpected-smt`.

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

### Verifying `core` (`--is-core`)

With `--is-core`, the crate being verified is `core`,
and `vstd` and `verus_builtin` are modules of it rather than imported crates.
`--no-cheating` treats them like the rest of the crate:

 * `verus_builtin` marks itself trusted,
   and each item of `vstd` that Verus doesn't check
   (axioms, `external_body` functions, `assume_specification`s, ...)
   is marked `#[cfg_attr(verus_verify_core, verus::trusted)]`.
   The rest of `vstd` is verified as usual.
 * The trusted closure applies to them,
   so the local items their trusted items reference must be trusted too
   (for example, `core::mem::swap`, which a trusted `assume_specification` specifies).
 * Trusting a trait trusts its interface
   (generics, bounds, supertraits, associated types, and its methods' signatures and Verus specifications),
   not its default method bodies, which are one implementation that impls may override.
   So with `--is-core`, a method of a trusted trait that has no trust attribute of its own
   is treated as `#[verus::trusted(spec)]`:
   its default body is checked like untrusted code (no assumptions, not part of the trusted closure).
   A method marked `#[verus::trusted]` is fully trusted.
   A trusted claim about a particular default body's behavior refers to that method,
   which must then be marked `#[verus::trusted(spec)]` or `#[verus::trusted]`.
   (Without `--is-core`, a trusted trait's methods are fully trusted, default bodies included.)
 * Trusting a struct or enum trusts its fields and variants, not its impls.
 * An item carrying one of Verus's `verus::*` diagnostic items,
   which give it built-in meaning,
   must be marked `#[verus::trusted]`.
   A trait method without a default body needs only `#[verus::trusted(spec)]`
   (for example, inherited from a trusted trait),
   since it has no code that could make assumptions.
   This holds in every `--no-cheating` run,
   though normally only an imported `vstd` or `verus_builtin` has such items.

Verus also gives built-in meaning to some of `core`'s own items,
such as lang items (`Box`, `Clone::clone`, `Try::branch`, ...) and integer constants (`u32::MAX`, ...),
and uses its own model of them in place of their source.
With `--is-core`, that source is part of the crate being verified,
and `--no-cheating` doesn't check it against Verus's model.
So `--no-cheating` with `--is-core` also trusts that the executable code of these items is upstream's, unchanged,
which the crate must check by other means (for example, by comparing it with the upstream release).
Likewise, a specification that Verus uses without checking it against the function's body
(for example, raw-pointer comparison, whose body Verus reads as a call to the function itself)
must be marked `#[verus::trusted(spec)]`.

Two gaps remain in what the trusted closure covers with `--is-core`:

 * A trusted axiom can constrain a trait's function (for example, an axiom about `Iterator::next`),
   but the impls that supply that function for each type are untrusted
   and aren't part of the closure.
   An untrusted impl's spec can contradict the axiom.
 * A trusted specification of an exec function (e.g. a default method marked `#[verus::trusted(spec)]`)
   is checked against its body only as far as Verus verifies that body;
   that the body is upstream's code must be checked by other means, as above.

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

## Raw pointers and code that Verus does not verify

Verus tracks the contents of memory behind raw pointers through permissions, such as
`vstd::raw_ptr::PointsTo` and the permissions of `PCell` and `PAtomicU64`. A function whose
body Verus does not verify (an `external_body` function or impl method, a function specified with
`assume_specification`, a trait impl or `Drop` impl outside `verus!`) could write through a raw
pointer that verified code hands it, and Verus would keep assuming the old contents. Verus cannot
tell where a raw pointer points, so it rejects handing a raw pointer to such a function, unless
the function

 * takes a permission (a `Tracked` argument that holds a permission, such as
   `Tracked<&mut PointsTo<T>>`): Verus then assumes that it writes memory that a permission
   tracks only through the permissions that it takes; or
 * is marked [`#[verifier::writes_no_tracked_memory]`](./reference-attributes.md#verifierwrites_no_tracked_memory),
   a trusted claim that through the raw pointers it is handed it writes no memory that a
   permission tracks, and that it hands them to no other such code.

For example, the call here is rejected:

```rust
#[verifier::external_body]
fn write_through(p: *mut u8) {
    unsafe { *p = 7; }
}

fn test(p: *mut u8) {
    write_through(p); // error: handing a raw pointer to `write_through`
}
```

A value hands a raw pointer if its type holds one (in a field, a type argument, a tuple, an
array, behind a reference, as a `NonNull`; a closure by its captures; a future by
its `Output`; a `dyn` value by its traits' type arguments and associated types and by the
signatures of the methods that can be called on it), or if it can be called with one in its
signature. Verus checks this wherever such a value passes to code that it does not verify:

 * the arguments of a call, also of a trait method, an operator, an implicit call such as
   `Deref::deref`, or a closure or function value;
 * the `Drop` impl that a drop runs;
 * the impls that a call's trait bounds, and the bounds of their associated types, select for
   a type that holds a raw pointer; the bounds of a verified generic function or `Drop` impl that
   a call, a drop or a function value runs; the impls behind a `dyn` value (where the value is
   made) and behind an opaque type (`-> impl Trait`, where it is defined);
 * references to places that such code returns (`-> &'static mut *mut u8`: verified code could
   store a raw pointer there), and statics whose type holds a raw pointer.

In generic code, Verus computes for each verified function which of its type parameters it
hands to such code (other than std's), directly or through the verified functions that it calls,
also across crates, and rejects a call that instantiates one of them with a type that holds a raw
pointer: for `fn g<T>(t: T) { log(t) }` with an `external_body fn log<T>(t: T)`, `g(5u8)` is
fine and `g(p)` with `p: *mut u8` is rejected. Where no caller can check the code that runs (the `Drop`
impl of a generic type, the impls behind a coercion to `dyn` or an opaque type, the impl that a
call through a `dyn` value runs, the impls of a callee's bounds, the drop glue of its type
arguments), the type parameters that the type mentions count as handed if that code is not
verified, also where the function only passes them on to another generic function. A verified
impl method that hands values of its own type parameters to such code is rejected where a trait
bound runs it for a type that holds a raw pointer, since Verus does not see the method's type
arguments there.

Functions of std count by their declared parameter types. Verus assumes that std is parametric in
its own type parameters (it writes through no raw pointer that it gets through them, also from
the methods of their bounds, and it hands such values only back to verified code); that std's
impls of `PartialEq`, `PartialOrd`, `Ord`, `Hash`, `Clone`, `Debug` and `fmt::Pointer` for raw
pointer types, and std's `Drop` impls, write through no raw pointer; and that a reference that a
std function returns points into memory that its arguments reach. vstd marks its specifications
of std functions that take raw pointers and write through none (`<*mut T>::addr`, `NonNull::new`,
...) with `#[verifier::writes_no_tracked_memory]`. vstd's `thread::spawn` and `JoinHandle::join`
carry the claim too: they pass the closure and its result between threads, and the drop glue of
both is still checked where `spawn` is called.

This leaves an assumption about code that Verus does not verify: through raw pointers that it
makes itself (from a reference, an address, or memory that it reaches), and, when it calls
verified code, through raw pointers that the verified code returns to it, it writes no memory
that a permission tracks. For example, vstd's `expose_provenance` carries the claim, so verified
code may hand the address that it returns to such code, which may make a pointer from it.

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
 * [`#[verifier::writes_no_tracked_memory]`](./reference-attributes.md#verifierwrites_no_tracked_memory)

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

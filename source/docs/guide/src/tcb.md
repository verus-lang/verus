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

Several such bugs are known and open in rustc. Verus rejects the shapes of some of them in verified code, so that
a program that uses them is an error instead of a proof. The rules are conservative: each rejects some correct code,
and the error message names the bound and the rustc issue. The computation of the rules fails closed (a type that
cannot be normalized, or whose bounds cannot be computed, is rejected), and the shapes that they recognize are
rejected. The list of shapes is not complete: a variant that the rules do not describe is accepted.

| rustc issue | state in rustc (checked 18 December 2026) | what it is | in Verus |
|---|---|---|---|
| [#100051](https://github.com/rust-lang/rust/issues/100051) | open, `I-unsound`, `P-high` | An impl assumes an outlives bound that its header implies only through a projection (`impl<'a, 'b> Tr<'a, 'b> for <&'b &'a () as Trait>::Type`), and no caller proves it. | Rejected: [implied bounds from unnormalized types](#implied-bounds-from-types-before-normalization). |
| [#164416](https://github.com/rust-lang/rust/issues/164416) | open, `I-unsound`, `P-medium` | The same, through a projection whose arguments contain a higher-ranked `dyn` type, in a function signature. | Rejected: same rule. |
| [#84591](https://github.com/rust-lang/rust/issues/84591) | open, `I-unsound`, `P-high` | A higher-ranked bound `S: for<'a, 'b> Subtrait<'a, 'b, &'b &'a ()>` is elaborated to `S: for<'a, 'b> Supertrait<'a, 'b>`, which has lost the bound `'a: 'b` that the arguments of the first imply. | Rejected: [higher-ranked bounds that lose an implied bound](#higher-ranked-bounds-that-lose-an-implied-bound). |
| [#160598](https://github.com/rust-lang/rust/issues/160598) | open, `I-unsound`, `I-prioritize` | rustc's check of a two-phase borrow (`v.insert(match c { false => break 'b, true => 1 })`) treats the borrow as not yet activated at a later `&v`, although the call may have happened on another path. | Not rejected (also reborrowed `&mut` arguments, not only method receivers). A verified program with this shape verifies and compiles. |
| [#152489](https://github.com/rust-lang/rust/issues/152489) | open, `I-unsound`, `P-medium` | Higher-ranked `dyn Trait`, function pointers and closures allow a projection to normalize to a type that is not well-formed. | Rejected: [higher-ranked bounds that lose an implied bound](#higher-ranked-bounds-that-lose-an-implied-bound) for the bounds through which a type is used, and [higher-ranked types](#higher-ranked-types) for the `dyn`, function pointer, function item and closure types themselves, wherever they are written or used as values. |
| [#129005](https://github.com/rust-lang/rust/issues/129005) | open, `I-unsound`, `P-medium` | Implied bounds from a projection in the signature of a function that is cast to a function pointer. | The function item with the projection in its signature is rejected by the rule for [unnormalized types](#implied-bounds-from-types-before-normalization); the cast needs function pointer types, which Verus does not support. |
| [#164506](https://github.com/rust-lang/rust/issues/164506) | open, `I-unsound`, `P-medium` | A lifetime bound is bypassed by a projection in the type of an associated const (the const has a function pointer type). | The type of a const, associated const or static with the projection is rejected by the rule for [unnormalized types](#implied-bounds-from-types-before-normalization). The function pointer type of the issue's exploit is not supported by Verus. |
| [#162066](https://github.com/rust-lang/rust/issues/162066) | open, `I-unsound`, `I-prioritize` | The implied bounds of a type with a projection are computed with a where-clause that makes the projection rigid in the item. | Rejected by the rule for unnormalized types (probed: a function signature of the shape of the issue). |
| [#164163](https://github.com/rust-lang/rust/issues/164163) | open, `I-unsound`, `P-high` | A two-phase borrow with an assignment that the borrow checker accepts. | Rejected by an existing check of Verus ("assigning during a mutable borrow like this"). |
| [#166316](https://github.com/rust-lang/rust/issues/166316) | open, `I-unsound`, `P-medium` | The two-phase activation test is also wrong when the activation post-dominates the reservation (a variant of #160598 with a loop). | Not rejected, with #160598. |
| [#84366](https://github.com/rust-lang/rust/issues/84366) | open, `I-unsound`, `P-high` | The outlives components of a closure type are only its captures, and those of a function item only its type and const arguments, so `F: 'a` holds for a closure, function item or future whose signature mentions a shorter lifetime (or a type parameter that it does not capture), and `<F as Tr>::Output: 'a` follows from `F: 'a`. A generic function can then keep the output, for example as `Box<dyn Show + 'a>`, after that lifetime has ended. | Not rejected. A verified program with this shape verifies and compiles. |
| [#25860](https://github.com/rust-lang/rust/issues/25860) | open, `I-unsound`, `P-medium` | Implied bounds on nested references and variance: a function can be used at a type that no longer implies the bound that it assumes. | Not rejected. Function pointer types, one route to it, are not supported by Verus. Other routes (trait impls) are not checked here. |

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
(in the environment of the item, and in a caller environment, described below) nor
from the explicit bounds of the item (`where 'a: 'b`, `T: 'a`). A function signature that contains a projection
whose arguments contain a higher-ranked `dyn` type (`<dyn for<'h> Tr<'h> as Tr<'b>>::Out`) is rejected as well. The
computation fails closed: a type that rustc cannot normalize or whose bounds cannot be computed is rejected.

The caller environment is the environment in which a caller of the item normalizes. Inside the item, a trait or
projection bound can make a projection rigid (rustc prefers where-clauses to impls), while a caller proves the
bound by an impl and normalizes the projection. The caller environment is the environment of the item without these
bounds. It keeps the outlives bounds, the trait and projection bounds that mention no lifetime (`[T]: Index<I>`),
and the trait and projection bounds whose self type is a type parameter or a projection on one (`T: Trait`,
`<T as Trait>::A == X`) and whose arguments imply no outlives bound that the item does not state. It drops every
other trait and projection bound, also when it mentions a type parameter (`for<'a, 'b> &'a &'b T: Trait`,
`Vec<&'a T>: Trait`). Dropping a bound only makes the check stricter. A type that cannot be normalized without a
dropped bound is rejected.

The type of a const, an associated const or a static is checked in the same way. rustc does not assume the bounds
that the type of a const implies when it checks the initializer, so this is not the mechanism above. The reason is
[#164506](https://github.com/rust-lang/rust/issues/164506): the bounds that a *use* of a const assumes are computed
from its type before normalization, and the exploit of that issue gives the const a function pointer type. Verus does
not support function pointer types, and no exploit without them is known, so this check is coverage for the day they
are supported. It has a false rejection of the same kind as the one for functions: a projection whose only source of a
bound `T: 'a` is the projection itself (`pub const C: <&'a T as Tr>::Out = 5;` in `impl<'a, T> R<'a, T>`, with a
blanket `impl<'x, T> Tr for &'x T`) is rejected, and so is the function with the same type.

To fix a rejected item, state the bound (`where 'a: 'b`, `T: 'a`) in the where-clauses of the item, or write the
normalized type instead of the projection.

### Higher-ranked bounds that lose an implied bound

For a higher-ranked bound in a where-clause, a supertrait bound, an associated type bound, an `impl Trait` or a
`dyn` type, Verus replaces the bound lifetimes by fresh ones and computes the outlives bounds that the types of
the bound imply (the self type, the trait arguments, the term of a projection bound), as above. A caller proves such
a bound by an impl or a closure type without proving the implied bounds for each instance of the bound lifetimes,
and code that uses the bound can assume them. Verus applies two rules.

* Every higher-ranked trait or projection bound is rejected when it implies a non-trivial outlives bound that
  involves a lifetime of its binder, and the explicit bounds of the item do not state it, and the input types of an
  `Fn`, `FnMut` or `FnOnce` trait reference in the same bound do not imply it. (`F: for<'a> Fn(&'a T) -> &'a T`
  implies `T: 'a` by its input type `&'a T`. Every use of the bound for a lifetime `'x` names the input type
  `&'x T`, which rustc checks for well-formedness, so the code that uses the bound has proven `T: 'x`. The output
  types are not exempt, since nobody names them.)
* rustc elaborates a higher-ranked bound to the bounds of the supertraits under the same binder
  (`F: for<'a> Fn(&'a T)` also gives `F: for<'a> FnOnce(&'a T)`). Verus rejects the bound when an elaborated bound that
  mentions a lifetime of the binder does not imply a non-trivial outlives bound involving a lifetime of the binder
  that the original implies, and the explicit bounds of the item do not state it
  ([#84591](https://github.com/rust-lang/rust/issues/84591)).

Most `Fn` bounds are not affected: `F: Fn(&T)`, `F: for<'a> Fn(&'a T) -> &'a T` and `F: Fn(&Pair<A, B>) -> &B` are
accepted, because the bounds that the output types imply are implied by the input types as well. Affected is an
`Fn`, `FnMut` or `FnOnce` bound whose output mentions the bound lifetime in a way that implies a bound that the
inputs do not imply. Typical is `F: Fn(&A) -> &B` where `B` is a type parameter that does not occur in the
inputs: the output `&'a B` implies `B: 'a` for the bound lifetime `'a`, and the input `&'a A` implies only
`A: 'a`. The same bound is rejected wherever it is written, not only in a function: with an output
`&mut B` (`F: FnMut(&mut A) -> &mut B`), with an output that contains the reference (`Option<&B>`, `Vec<&B>`),
in an `impl Fn(&A) -> &B` argument, in the where-clause of a trait method, and in the bounds of a struct or an
impl (where every user of the type is affected).

A bound on a lifetime that the bound itself introduces cannot be stated in the where-clauses, so the fix is to change
the bound. Each fix has a cost:

* Require `B: 'static`. Closures keep their shape, and `B` is restricted to types without borrowed data.
* Mention `B` in an input type (`F: Fn(&Pair<A, B>) -> &B`). Closures keep their shape, and the input type changes.
* Give the output a lifetime that the bound does not introduce (`fn apply<'x, A, B, F: Fn(&A) -> &'x B>`, where the
  caller chooses `'x`). This changes which closures are accepted: the output can no longer borrow from the argument,
  so `|a: &P| &a.f` is not accepted for it. It is the right fix only when the output does not borrow from the input.

A where-clause `B: 'a` with a lifetime of the function (not of the binder) does not help, since the bound is about the
binder's lifetime. For other higher-ranked bounds (not `Fn`), state the outlives bound for lifetimes of the item, or
change the types of the bound so that they do not imply it.

The rule also rejects correct code in two more cases.

* A higher-ranked bound whose self type or argument is a reference to a type parameter, such as
  `where for<'a> &'a C: IntoIterator`, `where T: for<'a> Tr<&'a T, Out = u8>` and an argument
  `&dyn for<'a> Cb<&'a T>`. The reference type `&'a C` implies `C: 'a` for the bound lifetime `'a`, and nothing in
  the bound states it. Verus does not take the bound as given from a reference type in the bound's own arguments
  (as it does for the input types of an `Fn` bound), because that is unsound in general: a caller proves such a
  bound with an impl that never names `&'a C` for the lifetime, so nobody has proven `C: 'a` for it. The bound
  `C: 'a` cannot be written for a lifetime that the bound introduces, so the fix is to avoid the bound: take the
  iterator type as a parameter (`I: Iterator<Item = &'x u8>`), pass the iterable by value, or require `C: 'static`.
  (The vstd trait `ExecSpecType` had a clause of this shape, `for<'a> &'a Self::ExecOwnedType:
  ToRef<Self::ExecRefType<'a>>`, which is removed.)
* A function used as a value, or a bound `F: Fn(&T) -> &T::A`, whose output is a reference to an associated type
  (`o.map(T::deref)`, `apply(T::get, t)` with `fn get(&self) -> &Self::A`). The output implies
  `<T as Tr>::A: 'a`. rustc derives it from the input `&'a T`, but Verus matches bounds on projections syntactically
  and does not. For a function used as a value, write a closure instead (`o.map(|x| x.deref())`). The bound
  `F: Fn(&T) -> &T::A` itself is rejected where it is written, so a closure does not help there; such a bound has
  to be avoided.

### Higher-ranked types

Some types stand for higher-ranked bounds of their values, and rustc normalizes a projection on them to the
instantiated binding or output without checking that it is well-formed
([#152489](https://github.com/rust-lang/rust/issues/152489)): a `dyn` type stands for its principal trait and its
associated type bindings (`dyn for<'h> Tr<'h, A = X>` for `for<'h> D: Tr<'h>` and `for<'h> <D as Tr<'h>>::A == X`),
and a safe function pointer type, function item type or closure type for the `Fn` bound and the `FnOnce::Output`
projection of its signature (`for<'h> fn(&'h ()) -> X` for `for<'h> F: Fn(&'h ())` and
`for<'h> <F as FnOnce<(&'h (),)>>::Output == X`). Verus applies the rules for higher-ranked bounds to these bounds:

* for every `dyn` type that Verus converts;
* for every `dyn` type and function pointer type in the types of an item (its signature, impl header or const type),
  its where-clauses, the bounds of its `impl Trait` types and the bounds and where-clauses of its associated types,
  also inside a projection that normalizes the type away (Verus never converts such a type, and does not support
  function pointer types, so this is where they can occur);
* for the types written in a verified body (the types that rustc's type check records for them, so also through a
  type alias). These types have their free lifetimes erased; each erased lifetime counts as a lifetime of its own, so
  that a bound on one of them is never taken as proof of a bound on another. A written type for which rustc records no
  type is rejected;
* for a function used as a value (`apply(f, x)`) and for a closure expression, in exec code, proof functions and proof
  blocks (rustc's lifetime check covers them), also when it is the result of a `spec_fn` closure or an argument of
  `call_requires` or `call_ensures` in a `ghost` let, a proof block or a proof function: the type of a `spec_fn`
  closure and these arguments stay in what rustc checks. Not in the specifications of a function, `assert`
  conditions and spec functions, which are erased before rustc's lifetime check.
* for every type that the code that rustc borrow-checks uses: the types of the variables, temporaries and constants of
  the MIR of each verified function after Verus erases its spec code, and the generic arguments of every function that
  it calls. This covers a type that comes into the code in any other way, for example by type inference from erased
  code (`let ghost t = arbitrary(); assert(same(t, mk));` gives `t` the function item type of `mk`). The callee of a
  direct call is not checked itself, since rustc checks its instantiated signature for well-formedness.

A lifetime of the enclosing function in such a type (`fn g<'x>(x: &'x u8, d: &dyn for<'a> Tr<'a, &'x u8>)`) counts
as a lifetime about which nothing is known, so a bound between it and a lifetime of the type's binder must follow from
the input types of an `Fn` bound on the same type. Passing `is_zero` or `|x: &u32| *x > 1` to an `F: Fn(&u32) -> bool`
is accepted. Rejected are, for example, a function `fn mk<'a, 'h>(x: &'h ()) -> &'h &'a ()` passed as a value and a
function pointer type `for<'h> fn(&'h ()) -> &'h &'a ()` written in a body, since their outputs imply `'a: 'h` and
their inputs do not.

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

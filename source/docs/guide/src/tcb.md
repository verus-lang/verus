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
| [#84366](https://github.com/rust-lang/rust/issues/84366) | open, `I-unsound`, `P-high` | The outlives components of a closure type are its captures, those of a function item type its type and constant arguments (not its lifetime arguments, [#70917](https://github.com/rust-lang/rust/issues/70917)), and those of a coroutine (a future) its captures; the regions of their signatures are left out. So `F: 'a` holds for such an `F` whose signature mentions a shorter region (or a type parameter that it does not capture), and rustc proves `<F as Tr>::Assoc: 'a` from it. A generic function can then keep the output, for example as `Box<dyn Show + 'a>`, after that lifetime has ended. | Rejected: [closures, function items and futures with a hidden region](#closures-function-items-and-futures-with-a-hidden-region), except where code that Verus does not verify forms the use, and in the bodies of the standard library, vstd and crates that Verus does not build. |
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

### Closures, function items and futures with a hidden region

The outlives components of a closure type are the types of its captures. Those of a function item type are its type
and constant arguments, but not its lifetime arguments
([#70917](https://github.com/rust-lang/rust/issues/70917)), and those of a coroutine type (an `async` block, the
future of an `async fn`) its captures. The regions of the signature are not among them. So `F: 'a` holds for a closure
`F` whose signature mentions a shorter region (`|v: &'static u32| -> &u32 { v }` has the bound `F: 'static`), and for
the function item of `fn mk<'s>(v: &'static u32) -> &'s u32 where 's: 's`. rustc proves `<F as Call<X>>::Out: 'a` for
a projection from `F: 'a`, because the components of a projection are its arguments. Code that relies on this bound
can keep the output of `F`, which is a reference to a local, after the local is gone: a generic function can return
it as `Box<dyn Show + 'a>`
([#84366](https://github.com/rust-lang/rust/issues/84366); [#97405](https://github.com/rust-lang/rust/issues/97405) is
closed: [#97406](https://github.com/rust-lang/rust/pull/97406) made rustc's two outlives paths agree on this permissive
rule, which is what #84366 is about).
The rustc bug is in the proof of the bound, so the bound itself is not an implied bound of the checks of the previous
sections.

Verus rejects the code that relies on the bound, with these rules:

* **A generic body must state the bound that it needs.** The MIR of each verified function (after Verus erases its spec
  code) is searched for the places where rustc needs that a type outlives a region: the source of an unsizing
  coercion to a `dyn` type, the hidden type of an `impl Trait` that the function returns, a callee with a where-clause
  `T: 'r`, a callee whose result type implies `T: 'r` for a region that no argument type has (`Box::leak`: the caller
  chooses the region of `&'a mut T`; what an argument type implies, such as `&'a T` implying `T: 'a`, is the bound of
  the item that produced the argument), a callee whose signature implies `T: 'static` (`Option<&'static T>`), a
  reference type with a named lifetime that the body writes (`let n: Option<&'static T> = None;`), and the
  where-clauses of the impls that rustc selects for the trait where-clauses of a callee and the trait of a `dyn` type
  (`impl<T: 'static> Leak for T`). If the type hides a projection or opaque type of a type parameter
  (it is one, or has one as a generic argument, as a type that a field of one of its ADTs has, or as a capture of one of
  its closures), a where-clause of the item must say `<F as Call<X>>::Out: 'r` for it; `'static` if the callee or impl
  says `'static`. Any other region counts as the same unknown region, since the MIR has no regions. A caller that
  instantiates the item must prove the bound, which it does after normalizing the projection, so it fails for a
  closure that returns a reference to a local. A caller needs no rule of its own for such an item, in this crate or in
  another crate that Verus verifies.
  A function that only its own crate can run (not reachable from outside the crate, not exported by symbol, and not a
  method of a trait or of a trait impl) need not state the bound: rustc's proof is wrong only when a type parameter of
  the projection is instantiated with a type that holds a closure, function item or coroutine with a hidden region, so
  the bound is left to the instantiations. Every instance of such a function is one that the crate forms, and the check
  of code that Verus does not check (below) rejects an instance with such a type at one of those parameters, whatever
  code formed it. A verified generic function of the crate that passes its own parameter on to such a function gets the
  same obligation if it is not reachable from outside either; one that is (verified or not) is rejected and must state
  the bound or be made private. Instances have erased regions, so a closure with a `'static` region in its signature
  counts as one with a hidden region there.
* **A closure in a type with a projecting field, where rustc proves an outlives bound.** The type
  `Two<Map<Iter<'static, u32>, C>>` for a closure `C` with a region in its signature is `'static` by the components of
  `C`, and its field `Option<I::Item>` holds a reference to a local that the `dyn` type forgets. In a body that has no
  type parameter, rustc proves such a bound for the same places as in the first rule (the source of an unsizing
  coercion to a `dyn` type, the hidden type of a returned `impl Trait`, a callee with a where-clause `T: 'r`, the
  where-clauses of the selected impls) and for the bounds that the signature of a callee implies at the call (`&'a T`
  and `&'a mut T` imply `T: 'a`; the callee need not state anything, and can be verified, in another crate, or
  `external_body`). Verus rejects a type at these places that holds a closure, function item or coroutine with a region
  in its signature inside an ADT that has a field with a projection of its parameters (`Two<I>`, or a struct that has
  such a struct as a field), also in a closure that captures it. The field counts only when both hold for the actual
  type: the closure, function item or coroutine is in the arguments of the projection (also in the arguments of a
  projection inside them), and the projection, normalized in the typing environment of the body, has a region (any
  region, `'static` too, because the check runs on types with erased regions), or a closure, function item or
  coroutine type, or is not fully normalized (a type parameter, a projection) or cannot be normalized. In a body without type parameters the regions of a normalized projection
  come from its arguments, so a region that the components of the type forget needs such a type among them, and a
  value whose type has no region and no such type cannot keep a reference. So `Peekable<Map<Iter<'a, u64>, C>>`
  (the field `Option<Option<I::Item>>` normalizes to `Option<Option<u64>>`) is accepted by this rule, and so is
  `FlatMap<Iter<'a, Vec<u64>>, slice::Iter<'a, u64>, C>` (the projection's argument is `U`, a type argument of
  the `FlatMap` of its own, so its regions are among the components of the type); the same types over a closure
  that returns a reference, or whose inner iterator holds the closure, are rejected. (A call of a method of such
  a type is a callee, which the rule "Code that Verus does not check" can still reject.) The fields are entered
  to 32 levels (a type that repeats is entered once); a type that nests deeper counts as having such a field, and the first rule reports that it
  is too deeply nested to check. A field that only `Ghost` or `PhantomData` holds has no value that code can use and
  does not count at these places, except at a coercion to a `dyn` type (the wrapper of a `for` loop over
  `v.iter().map(|x| ..)` has such a field). A field that `Tracked` holds counts: a tracked reference that outlives what
  it refers to could justify a read of freed memory. A closure in a type without such a field is accepted by this
  rule. rustc does not require the trait arguments of the `dyn` type to outlive the bound of the object
  (`Box<dyn Maker<&'x u32>>` is `'static` for a short `'x`), so the region of a closure that is coerced in this way
  is not checked by rustc either; what this rule leaves to the last rule is the impl that a method call through
  the object runs (see "Code that Verus does not check"). A body with a type parameter
  that passes on a reference that its own signature gives it needs no rule: the bound it implies is the signature's, and
  every caller proves it.
* **A function item with an early-bound lifetime.** A function item type that has a lifetime argument (a lifetime
  parameter of the function or its impl that a where-clause mentions, as in `fn mk<'s>(..) where 's: 's`, or a method of
  `impl<'a> S<'a>`) is rejected as a generic argument of a callee, also inside another type (`Option<F>`). A direct call
  is not a use of the type.
* **An `async fn` whose output has a parameter that no argument has.** A direct call of an `async fn` (or its type as a
  generic argument of a callee) whose output type mentions a type parameter or lifetime that no argument type mentions
  is rejected. rustc captures every parameter in the future, so this is defensive. An `async fn` of a trait is not
  checked.
* **Code that Verus does not check.** A function of the standard library or of a crate that Verus does not verify
  (`external_body`, `external`, an `assume_specification`, or a function of a crate that Verus does not build) can
  derive the bound for the `F` that its caller chooses. Verus asks rustc's mono item collector for every function
  instance that the crate runs (from its entry point and from the non-generic functions that a user of the crate can
  reach, also in a run that only verifies, plus the callees that MIR inlining removed in other crates' code; the
  check runs in the verification pass, without MIR inlining of the crate's own code) and rejects an instance of such
  a function whose generic arguments contain, at any depth, a closure, function item or coroutine type with a hidden
  region. Only a use in verified code is reported: a verified function, or an instance of a verified generic function
  whoever made its arguments, or a trusted function that passes the type on from such code. A function of another crate
  whose MIR is not in its metadata (a dependency built by `cargo check`) counts as unchecked. A verified generic
  function can also be instantiated by a crate that Verus does not build, where no Verus run sees the instance, so its
  body is checked without instances as well: a closure, function item or coroutine type that it forms is rejected where
  it passes it, also inside another type, to an unchecked callee (a callee that resolves to one, the impls that a
  coercion to a `dyn` type selects, the `Drop` impls that a drop runs) when the type has a hidden region, or when its
  signature mentions a type parameter or a projection (it has a region in an instance that instantiates the parameter
  with a reference). An opaque type is revealed to 8 levels; a deeper one counts as such a type. A verified callee of
  the crate is followed through the parameters that its own body passes on; a trait method on a type parameter, a
  verified function of another crate and a function of the standard library or vstd are judged by the parameters that
  their where-clauses mention (for the standard library and vstd: the parameters in a projection that no where-clause
  normalizes). The check covers the types that the verified function forms itself. A type parameter that it only
  passes on to an unchecked function is not examined: a public generic function that does so can be instantiated
  with such a type by a crate that Verus does not build (see the exception for such crates below).

A region of the signature is a region that is not `'static` and not bound by the signature itself: the regions of a
body's types are erased, so a `'static` region is not told apart from other free regions, and nothing is known about
which of them the captures contain.

What is not rejected, and not checked:

* the bodies of the standard library, of vstd, and of crates that Verus does not build: they are trusted not to derive
  `<F as Tr>::Assoc: 'a` from `F: 'a` for a caller's `F` (an instance of such a function that verified code forms with
  a hidden-region type is still rejected, so this is about the code that they run with types they make themselves);
* a use that code that Verus does not verify forms (an `external` function of the crate that calls an unchecked
  function with a closure it made, or a crate that Verus does not build that instantiates a verified function with a
  closure it made): such code is outside Verus's guarantee, as elsewhere;
* code that runs only at compile time (constant evaluation);
* spec code and ghost code, which Verus erases before rustc's lifetime check;
* a method call through a trait object is not followed itself: the impls that it runs are the ones that the coercion
  to the `dyn` type selected, which the collector lists where the coercion is (also in a body that Verus does not
  verify, as an instance that the crate runs);
* a function pointer: Verus does not support the coercion of a function item or a closure to a function pointer;
* the places where rustc needs an outlives bound other than those of the first rule. The ones that were tried are the
  well-formedness of a type that a body writes (it is implied or assumed for the types of a signature, and a local
  type with a bound such as `struct H<'a, T: 'a>` needs a call or a coercion to do harm), the output type of the function,
  and a reference `&'a <F as Tr>::Out` (the same).
  The first rule does not use rustc's regions (the MIR has none), so it treats a stated bound for any region as stated,
  except for the `'static` that a callee or impl declares;
* the second rule is approximate in the other direction too: an ADT with a projection field whose normalized type
  holds a region, and whose projection has a closure with a free region in its signature among its arguments, is
  rejected at these places, also when the regions are the same (a correct program that passes such a value to a
  generic function with a `'static` bound is rejected as well);
* the list of places is argued, not derived from the borrow checker: in a body without type parameters every
  projection normalizes except one in a field type of an ADT, so the bound that the components skip is on such an
  ADT, or on a closure that captures one, and rustc proves it where it needs a bound `X: 'r` for a type `X` that the
  body names: a coercion, a callee clause, a bound that a signature implies, a selected impl's clause, a hidden type.

Where a check cannot finish, it fails closed: a selection of impls for a where-clause that needs more than 1024 steps
or overflows is rejected; a crate with more than 500,000 function instances is rejected; a callee that MIR inlining
removed and whose type arguments cannot be resolved is rejected; and a verified function whose check of a coercion to
a `dyn` type could not find the impl is marked in the facts that Verus keeps about every function (`incomplete_check`,
exported with the crate), so that callers, in this crate and in crates that import it, treat it as a function that
Verus does not check. A crate that is built with `--no-lifetime` runs none of these checks; its exported facts say
so, and its functions are judged as the functions of a crate that Verus did not build are by the caller-side rule: a
closure, function item or coroutine with a hidden region is rejected as a generic argument for a parameter that a
where-clause of the function mentions (other than `Sized` and outlives bounds; the whole argument is searched), or that
an implied bound of its signature mentions, and not for another parameter (`pub fn id<T>(t: T) -> T` accepts it).
Nothing is assumed about its body beyond that.

The facts that a crate imports are trusted like its exported specifications, but only for the library that they were
written for: the export records rustc's hash of the compiled crate, and an import is rejected when the library that rustc
loads for it has another hash (a library rebuilt from other source or with other options, or an export from an older
build). A rebuild of the same source with the same options gives the same hash. An export from a run that compiled
nothing has no hash and cannot be imported.

The rules reject some correct code: a closure with a region in its signature (`|i| &v[i]`, or `|x| &x.f` for a bound
`F: Fn(&'a S) -> &'a u32`) that is passed to a generic function of the crate with a bound on that parameter, a
function item of a method of an impl with a lifetime parameter or the constructor of a struct with a lifetime
parameter, passed to a generic function (`iter.map(Wrapper)`), a generic function that coerces a projection to a `dyn`
type without stating that it outlives a region, and a generic function that calls a trait method of an impl with an
`'static` bound on a projection, and a returned `impl Trait` whose hidden type is a projection of a type
parameter (`fn f<T: Make>(..) -> impl Ptr where T::P: Ptr`); the last three only in a function that code outside the
crate can run, or when an instance has a closure with a `'static` or hidden region at that parameter. The most common case is the iterator idiom: a closure
with a region in its signature that an iterator adapter gives (`v.iter().map(|x| *x)`), passed to a function that
Verus does not check (an `external_body` function, a method of an impl with an `external_body` body, a function of a
crate that Verus does not build), directly, inside another type, through verified generic functions, or as a
function item value (`takes::<_>`). A verified generic function that passes a closure whose signature mentions its
type parameter `T` to such a function is rejected for every `T`, also when the crate only instantiates it with `u32`.
A generic function of another crate that Verus verified is judged by its where-clauses, so passing such a closure to
it is rejected when a where-clause mentions the parameter, also if its body would not pass the closure on.
Workarounds: collect the iterator first; pass an iterator without a closure (`v.into_iter()`); iterate in the callee;
use a closure instead of a function item; or state the bound in the where-clause of the item (the callers must then
prove it). Annotating the closure does not help where `map` fixes its signature (`v.iter().map(|x: &u32| *x)` is
rejected as well); a closure `|x: &u32| ..` is accepted where the callee's bound is `F: Fn(&u32) -> R`. A function
that returns a value without a region is not affected.

One shape is rejected only because instances have erased regions: a closure with a `'static` region in its signature,
`|v: &'static u32| -> u32`, passed to a function that Verus does not check, or to a verified generic function that passes
it on to one (for example as an argument of a method of an `external_body` impl on a type that holds the closure). The
region is `'static` where the closure is written, but the instance that the check examines does not have it, so the
closure counts as one with a hidden region. Workaround: write the parameter with an elided lifetime (`|v: &u32| ..`, a
region that the closure binds) or without a reference.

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

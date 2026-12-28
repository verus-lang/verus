# Attributes

 - `accept_recursive_types`
 - [`all_triggers`](#all_triggers)
 - [`allow_complex_invariants`](#verifierallow_complex_invariants)
 - [`allow_in_spec`](#verifierallow_in_spec)
 - [`atomic`](#verifieratomic)
 - [`auto`](#auto)
 - [`custom_err`](#verifiercustom_errtext-and-verifiercustom_errtext)
 - [`external`](#verifierexternal)
 - [`external_body`](#verifierexternal_body)
 - `external_fn_specification`
 - `external_type_specification`
 - [`ext_equal`](#verifierext_equal)
 - [`inline`](#verifierinline)
 - [`loop_isolation`](#verifierloop_isolation)
 - [`memoize`](#verifiermemoize)
 - [`opaque`](#verifieropaque)
 - [`proof_note`](#verifierproof_notetext-and-verifierproof_notetext)
 - [`prophetic`](#verifierprophetic)
 - `reject_recursive_types`
 - `reject_recursive_types_in_ground_variants`
 - [`rlimit`](#verifierrlimitn-and-verifierrlimitinfinity)
 - [`trigger`](#trigger)
 - [`truncate`](#verifiertruncate)
 - [`type_invariant`](#verifiertype_invariant)
 - [`when_used_as_spec`](#verifierwhen_used_as_spec)
 - [`exec_allows_no_decreases_clause`](#verifierexec_allows_no_decreases_clause)
 - [`assume_termination`](#verifierassume_termination)
 - [`assume_external_impl`](#verifierassume_external_impl)
 - [`assume_compatibility_with_trait_spec`](#verifierassume_compatibility_with_trait_spec)
 - [`assume_unsupported_attributes`](#verifierassume_unsupported_attributes)
 - [`writes_no_tracked_memory`](#verifierwrites_no_tracked_memory)
 - [`returns_permission_place`](#verifierreturns_permission_place)
 - [`only_runs_its_closure`](#verifieronly_runs_its_closure)
 - [`holds_raw_ptr`](#verifierholds_raw_ptr)

## `#![all_triggers]`

Applies to a quantifier and instructs Verus to aggressively select trigger groups for
the quantifier.
See [the trigger specification procedure](./trigger-annotations.md#selecting-trigger-groups)
for more information.

Unlike most Verus attributes, this does not require the `verifier::` prefix.

## `#[verifier::allow_complex_invariants]`

By default, `invariant_except_break` and `ensures` are not supported with
[`#[verifier::loop_isolation(false)]`](#verifierloop_isolation) because they
aren't needed. When loop isolation is disabled, the weakest precondition
calculation automatically tracks all paths through breaks into the code after
the loop, making these complex invariant types unnecessary.

However, in some cases (such as experimenting with toggling the loop isolation setting,
or for our de-sugaring of for-loops), it can be useful to use these invariant types even with loop isolation disabled.
The `allow_complex_invariants` attribute enables this by transforming the invariants:
 * `invariant_except_break` clauses are converted to regular `invariant` clauses
 * `ensures` clauses are ignored (since they are redundant with the weakest precondition calculation)

**This attribute only applies when `loop_isolation` is false.** Using it with `loop_isolation(true)`
(or the default) will produce an error.

## `#[verifier::allow_in_spec]`

Can be applied to an executable function with a [`returns` clause](./reference-returns.md).
This allows the function to be used in spec mode, where it is interpreted as equivalent
to the specified return-value.

## `#[verifier::atomic]`

The attribute `#[verifier::atomic]` can be applied to any _exec-mode_ function to indicate
that it is "atomic" for the purposes of the atomicity check by
[`open_atomic_invariant!`](https://verus-lang.github.io/verus/verusdoc/vstd/macro.open_atomic_invariant.html).

Verus checks that the body is indeed atomic, unless the function is also marked
`external_body`, in which case this feature is assumed together with the rest of the function
signature.

This attribute is used by `vstd`'s [trusted atomic types](https://verus-lang.github.io/verus/verusdoc/vstd/atomic/index.html).

## `#![auto]`

Applies to a quantifier and indicates intent for Verus to use heuristics to automatically
infer triggers.
Technically has no effect on verification, but may impact verbose trigger logging.
See [the trigger specification procedure](./trigger-annotations.md#selecting-trigger-groups)
for more information.

Unlike most Verus attributes, this does not require the `verifier::` prefix.

## `#[verifier::external]`

Tells Verus to ignore the given item. Verus will error if any verified code attempts to
reference the given item.

This can have nontrivial implications for the TCB of a verified crate; see [here](./tcb.md).

This attribute does not affect how the item is parsed:
if the item is inside the `verus!` macro, then the item will still be parsed
using `verus!` syntax, not bare Rust syntax.
If you want bare Rust syntax, then you can simply define the item outside the `verus!` macro,
and the item will be treated as external to Verus automatically,
without needing to use `#[verifier::external]` at all.

## `#[verifier::external_body]`

Tells Verus to only consider the function definition but not the function body, trusting that
it correctly satisfies its specification.

This can have nontrivial implications for the TCB of a verified crate; see [here](./tcb.md).

This attribute does not affect how the function body is parsed:
if the function is inside the `verus!` macro, then the function body will still be parsed
using `verus!` syntax, not bare Rust syntax.
If you want bare Rust syntax, then you can define the function outside the `verus!` macro,
using `#[verus_spec]` [attribute syntax](./exec_attr.md) with `#[verifier::external_body]`,
instead of `verus!` with `#[verifier::external_body]`.

## `#[verifier::ext_equal]`

Used to mark datatypes that need extensionality on `Seq`, `Set`, `Map`,
`Multiset`, `spec_fn` fields or fields of other `#[verifier::ext_equal]`
datatypes.

See the [discussion of equality via extensionality](./extensional_equality.md#equality-via-extensionality)
for more information.

## `#[verifier::inline]`

The attribute `#[verifier::inline]` can be applied to any _spec-mode_ function to indicate
that Verus should automatically expand its definition in the SMT-LIB encoding.

This has no effect on the semantics of the function but may impact triggering.

## `#[verifier::loop_isolation]`

The attributes `#[verifier::loop_isolation(false)]` and `#[verifier::loop_isolation(true)]`
can be applied to modules, functions, or individual loops. For any loop, the most specific
applicable attribute will take precedence. 
This attribute impacts the deductions that Verus can make automatically inside the loop
body (absent any loop invariants).

 * When set to `true`: Verus does not automatically infer anything inside the loop body,
   not even function preconditions.
 * When set to `false`: Verus automatically makes some facts from outside the loop body
   available in the loop body. In particular, any assertion outside the loop body
   that depends only on variables not mutated by the loop body will also be available
   inside the loop.

## `#[verifier::memoize]`

The attribute `#[verifier::memoize]` can be applied to any _spec-mode_ function to indicate
that the [`by(compute)` and `by(compute_only)` prover-modes](./reference-prover-mode-compute.md)
should "memoize" the results of this function.

## `#[verifier::opaque]`

Directs the solver to not automatically reveal the definition of this function.
The definition can then be revealed locally via the [`reveal` and `reveal_with_fuel` directives](./reference-reveal-hide.md).

## `#[verifier::proof_note("text")]` and `#![verifier::proof_note("text")]`

These attributes attach a string note to a `requires`/`ensures` clause or `assume`/`assert` statement.

- The outer attribute `#[verifier::proof_note]` must attach to an `assume`/`assert` statement.
- The inner attribute `#![verifier::proof_note]` (note the `!`) must attach to a `requires`/`ensures` clause.

When a proof obligation (`requires`/`ensures`/`assert`) fails, then the `"text"` of the note is included in the error message, as well as in the JSON output under the key `func-details`. An `assume` statement flagged by the [`--no-cheating` mode](./tcb.md#no-cheating-mode) is treated similarly. This can be useful for connecting informal spec requirements (say from a text description of desired properties) to obligations in the verified code.

Cannot be used together with [`custom_err`](#verifiercustom_errtext-and-verifiercustom_errtext).

## `#[verifier::prophetic]`

This attribute is used to mark a value as _prophecy-dependent_, or _prophetic_, meaning that its value may depend
on a value from the program's future, e.g., the `final` operator (used for [mutable references](./mutable-references.md)),
or the [value of a prophecy variable](https://verus-lang.github.io/verus/verusdoc/vstd/proph/struct.ProphecyGhost.html#method.value).
This attribute aids Verus in tracking which spec values are prophecy-dependent, which are restricted in certain contexts:

 * Prophecy-dependent values cannot appear in [decreases clauses](./reference-decreases.md).
 * Prophecy-dependent values cannot appear as an operand to `Ghost`.
 * Prophecy-dependent values cannot influence the value of tracked-mode ghost state.

The rationale for these restrictions [is explained here](https://verus-lang.github.io/verus/verusdoc/vstd/proph/index.html).

The `#[verifier::prophetic]` attribute may appear on any spec function or any ghost-mode local variable.

### On spec functions

By default, every spec function is considered non-prophetic unless it is explicitly marked prophetic.
Verus considers it ill-formed to have a function with a prophetic body that is not marked prophetic.

Examples:

```rust
// Ill-formed: prophetic value not allowed for body of non-prophetic spec function
spec fn future_value_of_mut_ref(a: &mut u64) -> u64 {
    *final(a)
}
```

```rust
// Ok
#[verifier::prophetic]
spec fn future_value_of_mut_ref2(a: &mut u64) -> u64 {
    *final(a)
}
```

Furthermore, if a spec function in a trait implementation is marked `#[verifier::prophetic]`,
then it must also be marked `#[verifier::prophetic]` in the trait declaration.
The converse is not true: an implementation function may be non-prophetic even if the trait function is prophetic.

### On local variables

By default, Verus infers the propheticness of each local variable based on the propheticness of its initial value.
A local variable can be explicitly marked prophetic regardless of its initial value.

Examples:

```rust
proof fn test() {
    let ghost mut local_var = 0;
    let tracked proph_var = vstd::proph::ProphecyGhost::<u64>::new();
    local_var = proph_var.value(); // Ill-formed: prophetic value not allowed for assignment to non-prophetic location
}
```

```rust
proof fn test() {
    #[verifier::prophetic]
    let ghost mut local_var = 0;
    let tracked proph_var = vstd::proph::ProphecyGhost::<u64>::new();
    local_var = proph_var.value(); // Ok, `local_var` was explicitly marked prophetic
}
```

```rust
proof fn test(tracked some_int: &mut u64) {
    let ghost mut local_var = *final(some_int);
    let tracked proph_var = vstd::proph::ProphecyGhost::<u64>::new();
    local_var = proph_var.value(); // Ok, `local_var` was inferred as prophetic
}
```

## `#[verifier::custom_err("text")]` and `#![verifier::custom_err("text")]`

These attributes attach a custom error message to a `requires`/`ensures` clause or `assume`/`assert` statement.

- The outer attribute `#[verifier::custom_err]` must attach to an `assume`/`assert` statement.
- The inner attribute `#![verifier::custom_err]` (note the `!`) must attach to a `requires`/`ensures` clause.

When the associated proof obligation fails, the `"text"` becomes the primary displayed error message. Unlike `proof_note`, `custom_err` labels are not included in JSON `func-details` proof-note sets.

Cannot be used together with [`proof_note`](#verifierproof_notetext-and-verifierproof_notetext).

## `#[verifier::rlimit(n)]` and `#[verifier::rlimit(infinity)]`

The `rlimit` option can be applied to any function to configure the computation limit
applied to the solver for that function. 

The default `rlimit` is 10. The rlimit is roughly proportional to the amount of time taken
by the solver before it gives up. The default, 10, is meant to be around 2 seconds.

The rlimit may be set to `infinity` to remove the limit.

The rlimit can also be configured with the `--rlimit` command line option.

## `#[verifier::spinoff_prover]`

Runs the verification of the given proof or exec function in a fresh SMT solver instance,
separate from the one used for the rest of its module.
See [spinning off separate SMT solver instances](./spinoff_prover.md) for more information.

## `#[trigger]`

Used to manually specify trigger groups for a quantifier.
See [the trigger specification procedure](./trigger-annotations.md#selecting-trigger-groups)
for more information.

Unlike most Verus attributes, this does not require the `verifier::` prefix.

## `#[verifier::truncate]`

The `#[verifier::truncate]` attribute can be added to expressions to silence
recommends-checking regarding out-of-range as-casts.

When casting from one integer
type to another, Verus usually inserts recommends-checks that the source
value fits into the target type. For example, if `x` is a `u32` and we cast it
via `x as u8`, Verus will add a recommends-check that `0 <= x < 256`. 
However, sometimes truncation is the _desired_ behavior, so 
`#[verifier::truncate]` can be used to signal this intent, suppressing
the recommends-check.

Note that the attribute is optional, even when truncation behavior is intended.
The only effect of the attribute is to silence the recommends-check, which is
already elided if the enclosing function body has no legitimate verification errors.

**Aside.** When truncation is intended, [the bit-vector solver mode](./reference-prover-mode-bit-vector.md) is often useful for writing proofs about truncation.

## `#[verifier::type_invariant]`

Declares that a spec function is a type invariant for some datatype. See [type invariants](./reference-type-invariants.md).

## `#[verifier::when_used_as_spec]`

It can be convenient to use the name of an exec function in a specification
context.  For example, if a function takes `v: Vec<u64>` as an argument, it's
convenient to use `v.len()` in the pre-/post-conditions, even though `v.len()`
is an exec function.  To add such a shortcut to your code, add a
`#[verifier::when_used_as_spec(your_spec_fn_name)]` attribute to your
executable function.  For this to work, the supplied spec function (e.g., named
`your_spec_fn_name` in the example above) must take the same number and type of
arguments and return the same return type as the exec function.

## `#[verifier::exec_allows_no_decreases_clause]`

Disables the requirement that `exec` functions with recursion or loops have a decreases clause. Can be applied to a function, module, or crate, affects all the contents.

## `#[verifier::assume_termination]`

Assumes that an `exec` function is guaranteed to terminate, even if it does not have a `decreases` clause.
This is currently unneeded, as `exec` termination checking does not check that callees also terminate.
Because it introduces an unverified assumption, it is rejected under
[no-cheating mode](./tcb.md#no-cheating-mode) unless the function is (directly or indirectly) [annotated as trusted](./tcb.md).

## `#[verifier::assume_external_impl]`

Applies to an impl of an [external trait extension](./external_trait_specifications.md#external-trait-extension-spec-helper-functions)
trait such as `PartialEqSpecImpl` or `IteratorSpecImpl`.
The spec functions in such an impl become part of the specification of the matching impl of
the original trait (e.g. `PartialEq`).
If that matching impl is not verified (because it is written outside `verus!`,
marked `#[verifier::external]`, or only declared via `assume_specification` on its methods), nothing checks that it satisfies these specifications,
so Verus requires this attribute to mark the specifications as trusted assumptions:

```rust
impl PartialEq for S { // outside verus!, not verified
    fn eq(&self, other: &S) -> bool { self.x == other.x }
}

verus! {
#[verifier::assume_external_impl]
impl PartialEqSpecImpl for S {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &S) -> bool { self.x == other.x }
}
}
```

The attribute is rejected if the matching impl is verified.
Because it introduces an unverified assumption, it is rejected under
[no-cheating mode](./tcb.md#no-cheating-mode) unless the impl is (directly or indirectly) [annotated as trusted](./tcb.md).
A matching impl inside `verus!` counts as verified even if some of its methods are
`#[verifier::external_body]`; those methods are already marked as assumptions.

## `#[verifier::assume_compatibility_with_trait_spec]`

Applies to a method in a trait impl, when the trait's specification
(for example, one declared with `#[verifier::external_trait_specification]`)
does not include that method.
Verus normally rejects such a method;
with this attribute, it accepts the method
and assumes, without checking, that the implementation is compatible with the trait's specification.
Because it introduces an unverified assumption, it is rejected under
[no-cheating mode](./tcb.md#no-cheating-mode) unless the method is (directly or indirectly) [annotated as trusted](./tcb.md).

## `#[verifier::assume_unsupported_attributes]`

Allows an item to carry Rust attributes that Verus does not support (for example, `#[no_mangle]`).
Verus normally rejects these attributes, since it cannot check that they are used correctly;
with this attribute, it assumes that they are.
Because it introduces an unverified assumption, it is rejected under
[no-cheating mode](./tcb.md#no-cheating-mode) unless the item is (directly or indirectly) [annotated as trusted](./tcb.md).

## `#[verifier::writes_no_tracked_memory]`

Applies to an `exec` function whose body Verus does not verify: an `external_body` function or
impl method, or an `assume_specification`. It claims that through the raw pointers that verified
code hands the function (in its arguments, or in values it gets from them, now or later), the
function writes no memory whose contents verified code tracks through a permission (such as a
`vstd::raw_ptr::PointsTo`), except through a permission that it takes, and that it hands such
pointers reachable to no other code that Verus does not verify (it keeps them in no static or
global, builds no value whose type has verified code (unless it got it from verified code), and calls no verified
function by name with a value that holds one; see the first assumption
[here](./tcb.md#raw-pointers-and-code-that-verus-does-not-verify)). Without the claim (or a permission
argument), Verus rejects handing a raw pointer to the function; see
[here](./tcb.md#raw-pointers-and-code-that-verus-does-not-verify). The claim says nothing about
the function's result: a reference to a place that it returns (`-> &'static mut *mut u8`) is
rejected as for any function that Verus does not verify, unless the function takes a permission
and claims [`#[verifier::returns_permission_place]`](#verifierreturns_permission_place). Nor
does it say anything about the places that the function gives to a callback that verified code
passes to it: they are checked too.

For example, a function that takes an opaque handle from a C library and writes only memory that
the library allocated:

```rust
#[verifier::writes_no_tracked_memory]
#[verifier::external_body]
fn ffi_close(handle: *mut Handle) {
    unsafe { lib_close(handle) }
}
```

Because the claim is an unverified assumption, it is rejected under
[no-cheating mode](./tcb.md#no-cheating-mode) unless the function is (directly or indirectly)
[annotated as trusted](./tcb.md).

## `#[verifier::returns_permission_place]`

Applies to the same functions as `writes_no_tracked_memory`, and only to a function that takes a
permission (a parameter of type `Tracked<P>`, `Tracked<&P>` or `Tracked<&mut P>` for one of vstd's
permission types `P`, such as `Tracked<&mut PointsTo<T>>`). It claims that the reference that the function returns (or that
the struct that it returns wraps, such as `SharedReference`) points into memory that such a
permission argument tracks. Verified code then reaches what it stores there
only through that permission. The places that the referent lends are still checked: for
`-> &mut T`, the result is accepted if `T` lends no place that holds a raw pointer.
Without the claim, Verus rejects a call whose result lends a place that holds a raw pointer, also
when the function takes a permission: the permission does not say where the result points. vstd
claims it for `raw_ptr::ptr_mut_ref`, `ptr_ref`, `ptr_ref2` and `borrow` and `borrow_mut` of
`cell::PCell` and `cell::pcell::PCell`; see
[here](./tcb.md#raw-pointers-and-code-that-verus-does-not-verify).

Because the claim is an unverified assumption, it is rejected under
[no-cheating mode](./tcb.md#no-cheating-mode) unless the function is (directly or indirectly)
[annotated as trusted](./tcb.md).

## `#[verifier::only_runs_its_closure]`

Applies only to functions of vstd (`thread::spawn` and `JoinHandle::join`), whose bodies Verus
does not verify and which take a closure (a type parameter with a `Fn` bound, a function
pointer, a `dyn Fn`) or a handle (an opaque `external_body` datatype by value, with a type
argument); it is rejected on any other function, also in trusted code. It claims that the function
moves the closure to a new thread, runs it and returns its result (a handle gives the result of
the closure that its thread ran), keeps nothing that it was given (no pointer, no reference, no
value of the closure's captures) after that, and does not read or write the closure's captures
itself. The [hand-over check](./tcb.md#raw-pointers-and-code-that-verus-does-not-verify) then
treats the closure as a callable that the function runs, not as a value that the function owns:
the closure's parameters and result are checked as for any callback (a closure that gets a place
that holds a raw pointer, or returns a value that lends one, is rejected), and a handle that the
function returns, or consumes, stands for that result (`join`'s result is checked as the
closure's result). The captures of the closure do not count as values that the function owns, so
a closure that captures a vstd atomic may be passed to it. The claim does not replace
`writes_no_tracked_memory`, which says what the function does with the raw pointers it is
handed. Both claims can be checked by reading vstd's `thread::spawn` and `JoinHandle::join` and
std's `thread::spawn` and `JoinHandle::join`, which they call (`join` also maps a panic of the
thread to `Err(())`, dropping the panic's payload, which the closure did not capture).

## `#[verifier::holds_raw_ptr]`

Applies to a struct or enum. It makes the [hand-over check](./tcb.md#raw-pointers-and-code-that-verus-does-not-verify)
treat a value of the type as holding a raw pointer: verified code hands it, or a value that holds
it, to code that Verus does not verify only if that code takes a permission or claims
`writes_no_tracked_memory`, and a result that lends a place that holds one is rejected.
The attribute is not trusted. It only makes the check reject more, so it is allowed under
[no-cheating mode](./tcb.md#no-cheating-mode). vstd marks `simple_pptr::PPtr`, which holds
the address of memory that a `PointsTo` tracks, and its cells (`PCell`) and atomics
(`PAtomic*`), whose contents a permission tracks and which code can write through a shared
reference.

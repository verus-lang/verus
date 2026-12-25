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

 * takes a permission (a parameter whose own type is `Tracked<P>`, `Tracked<&P>` or
   `Tracked<&mut P>`, where `P` is one of vstd's permission types: the
   `PointsTo` of `raw_ptr`, `PCell` and the old `cell`,
   `PointsToRaw`, and the `Permission*` of the atomics, such as `Tracked<&mut PointsTo<T>>`.
   The `PointsTo` of `PPtr` (`simple_pptr`) and of `PCellMaybeUninit` is not counted: it is not an
   `external_body` type, so a function that takes only such a permission is not trusted and a raw
   pointer handed to it is rejected (this fails closed).
   Another ghost value, `Tracked<Map<..>>`, a token that tracks no memory (`IsExposed`, `Dealloc`),
   a type of your own, a container of a permission (`Tracked<Seq<PointsTo<u8>>>`,
   `Tracked<Option<PointsTo<u8>>>`), or a `Tracked<P>` inside another type
   (`Option<Tracked<PointsTo<u8>>>`, `Vec<..>`, `Result<_, ..>`, a tuple, a field of a struct) does
   not count: the caller can make such a value without a permission. vstd's permission types are
   found by the vstd crate that declares them, which Verus identifies itself (the crate that
   defines vstd's diagnostic item, or the crate being compiled with `--is-vstd`; with `--is-core`
   the module `vstd` of the crate being compiled), not by a path: a module named `vstd` in your own
   crate does not declare permission types): Verus then assumes that it writes memory that a permission
   tracks only through the permissions that it takes, and that it makes the raw pointers that it
   is handed reachable to no other code that Verus does not verify (the first assumption, below); or
 * is marked [`#[verifier::writes_no_tracked_memory]`](./reference-attributes.md#verifierwrites_no_tracked_memory),
   a trusted claim that through the raw pointers it is handed it writes no memory that a
   permission tracks, and that it makes them reachable to no other such code (the first
   assumption, below).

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
array, behind a reference, as a `NonNull`; a type marked `#[verifier::holds_raw_ptr]`, such as vstd's
`PPtr`; a closure by its captures; a future by its captures, the values it keeps across `await`
points and its `Output`; a `dyn` value of any trait, always; a std datatype that erases a pointer,
below), or if it can be called with one in its signature. A future of another crate's `async fn`
counts by the state that the crate's metadata gives; one whose body awaits another crate's `async fn`
counts as holding a pointer, as does one with five or more nested futures of the same `async` body
(a recursion that instantiates itself with a bigger type). A `dyn` value hides its type: code that gets one can cast its data pointer back to the
type that verified code made it from and read a raw pointer or a vstd cell or atomic from it,
whatever its trait's methods say, so it counts as the worst case, wherever it occurs in a value
(behind a reference, in a `Box` or another container, in a type argument, a tuple or a field).
So does a std datatype that hides such a pointer: one with a field, at any depth (in a std datatype, behind a
reference or a raw pointer), whose type is a `dyn` value, a function pointer, or a raw pointer to a type that says
nothing (`*const ()`, an extern type, a datatype without fields), which the datatype's type arguments do not account
for. It may give the pointer back through its own API (`Waker::data`), so a `Waker` made from an `Arc<W>` hands `W`
on. Verus computes this from rustc's field types, and a field that it cannot read counts as hiding one. The std
datatypes that it marks include `task::Waker`, `RawWaker`, `LocalWaker`, `Context`, `fmt::Arguments`,
`fmt::Formatter` and its `Debug*` builders, `io::Error`, `io::IoSlice`, `thread::JoinHandle` and `LocalKey`,
`panic::PanicHookInfo` and `any::TypeId`. (Type arguments of a field are not followed: `mpsc::Sender<T>` counts by
`T`, and `backtrace::Backtrace`, whose frames sit in a `Vec`, is not marked; it holds only addresses that std
captured.) Two cases do not count: the signatures of the trait methods that a bound
selects (`Future::poll`'s `&mut Context`, `Debug::fmt`'s `&mut Formatter`: values that std or the caller gives
an impl), and the `Context` argument of a call of `Future::poll` when the body received that `Context` from an
executor that Verus does not verify: the `cx` parameter of a verified `Future::poll` impl, or the resume argument of
a verified `async` body (as in `.await`), passed on only to `Future::poll` calls. Every other `Context` counts as
one that verified code made, as the result of `Context::from_waker` does: a parameter of a verified helper
function or of a closure, a field of a parameter, a `Context` that a verified `poll` passes to a function. A call of
`Future::poll` with such a `Context`, to a `poll` that Verus verifies as well, counts as handing the `Context` to code
that Verus does not verify, since that `poll` passes it on unchecked. The cost: a verified helper that takes a
`&mut Context` and polls an unverified future with it is rejected, whoever calls it.
The `Context` that a verified `Future::poll` impl or `async` body received is checked in that body, whether or not
the body polls: writing through it (`*cx = ...`, `mem::swap`), keeping it or a mutable reborrow of it where it outlives
the body, or passing it to anything but the `Context` argument of a `Future::poll` call is rejected. Shared uses
(`&*cx`, `cx.waker()`, `cx.waker().wake_by_ref()`, `cx.waker().clone()`) are accepted, since nothing can be written
through them.
A verified function, with a parameter whose type holds a `&mut Context` (also in a field, a tuple or a reference; a
trait impl method or a closure as well), is checked the same way with that parameter as the root, whoever calls it,
since code that Verus does not verify can call it with the `Context` that the executor supplied. This holds for the
other parameters of a `poll` impl or `async` body too: a `Self` with a `&mut Context` field (`poll(self: Pin<&mut
Self>, ..)`, where a use of `self` is a call such as `Pin::get_mut`, so a `poll` that uses its `self` is rejected), an `async fn`'s
parameter that the body captures. A `Context` that a verified function received through such a parameter is otherwise
a made one (above).
A shared use of the received `Context` (`cx.waker().wake_by_ref()`, `cx.waker().clone()`) before a `poll` call
that passes it on does not count against that call: nothing can be written through a shared reborrow.
The check is part of the lifetime pass: a run with `--no-lifetime` does not do it at all, and assumes that no verified
code hands a raw pointer to code that Verus does not verify, as in the rules above. (A program that does is accepted: `raw_ptr_handover_no_lifetime_not_checked_assumed`.)
Only std's functions are not checked for these types in their declared parameter types (they take `dyn`
values and `Arguments` for formatting and the like): they cannot name the hidden type and give the value
back to code only through the type's own API or, for `Any` and `Error`, through a downcast that compares a
`TypeId`. Verus checks the coercion that makes a `dyn Any` or `dyn Error` from a type that holds a raw
pointer in verified code; for a value that std makes (`panic_any`, `Box::<dyn Error>::from`) it is the
`Any` or `Error` bound of the std function that rejects it, since there is no coercion in verified code.
The cost: any function that Verus does not verify may not get one of these values, or return one or
pass one to a callback, whether it is a plain function (a factory that returns a `Box<dyn Shape>`, a
logging function that takes a `&dyn Display` or a `fmt::Arguments`) or one that takes a permission or
claims `writes_no_tracked_memory`, which may not get a `dyn` value by reference or by value either;
a `static` of such a type is rejected too (`&'static dyn Shape`). Known false rejections of this rule, which the
check keeps: handing an `io::Error`, a `thread::JoinHandle` (the result of vstd's `thread::spawn`) or an `any::TypeId` to a
function that Verus does not verify. A trusted function may write a place into the hidden type (as into a
`Cell`), or change the value so that a verified `Drop` impl or method gets a place from it, as for a type
that holds one. A function that Verus does not verify and that only the claimed vstd functions run (vstd's
`PCell` and `PPtr` of a `Box<dyn Tr>`, `thread::spawn` of a closure that returns one) is the same case.
Verus checks this wherever such a value passes to code that it does not verify:

 * the arguments of a call, also of a trait method, an operator, an implicit call such as
   `Deref::deref`, or a closure or function value;
 * the `Drop` impl that a drop runs (for a `Drop` impl that takes a permission or claims
   `writes_no_tracked_memory`, its `&mut self` is an out-parameter, as below);
 * the impls that a call's trait bounds, and the bounds of their associated types, select for
   a type that holds a raw pointer; the bounds of a verified generic function or `Drop` impl that
   a call, a drop or a function value runs; the impls behind a `dyn` value (where the value is
   made) and behind an opaque type (`-> impl Trait`, where it is defined);
 * references to places that such code returns (`-> &'static mut *mut u8`: verified code could
   store a raw pointer there), also where the function takes a permission or claims
   `writes_no_tracked_memory`, and the results of function values (a function pointer, a closure
   that such code returns);
 * the places that such code can give to verified code other than through its result, where the
   code takes a permission or claims `writes_no_tracked_memory`: through the parameters of a
   callback (`with_slot(perm, |s: &'static mut *mut u8| ..)`, for a function item, a closure, a
   function pointer, a `dyn Fn` or a type parameter with a `Fn` bound), through an out-parameter
   (`&mut Option<&'static mut *mut u8>`), through the parameters of the methods of its bounds,
   which verified impls may implement, and through the values that it owns or chooses: an
   argument by value (it may change the value so that a verified `Drop` impl or a bound's
   method gets a place from it), the results of its callbacks and of the methods of its bounds
   (values that it now owns), the type arguments of the call (the code can make values of
   them), the `Self` of a bound with a method that writes through its receiver, and each own
   type parameter of a bound's method, which counts as lending wherever it occurs (also only in
   the method's bounds), whichever impl is selected, with one exception: std's own impl, for a `Self` and trait arguments
   that are std's types only (`K: Hash` with `K = u8`, `String` or `(u8, bool)`; `T: Ord`). For such
   a `Self` no verified code runs from std's impl: the code that takes a permission or claims
   `writes_no_tracked_memory` may choose its own types for the method's type parameters (a
   hasher of its own, which is code that Verus does not verify and is read under the assumptions
   below), but builds no value whose type has verified code, unless it got that value from verified code (S1), and
   std's impl hands the methods of the chosen type only what the `Self` holds, and a `Self` of
   std's types holds a raw pointer only as an integer (a `*const T` field is hashed by its
   address): a `Hasher`'s methods take bytes and integers, and an address that reaches a hasher of its own
   as an integer is the case of the third assumption below (pointers made from integers). `Hash` is not
   the only std trait whose method has a type parameter that a verified impl could receive (`Extend`,
   `FromIterator`, `Sum` and `Product` have them too); those routes are closed by the check of the
   results of a bound's method (a verified `extend`, `from_iter`, `sum` or `product` is a verified impl of
   a bound of a type of the call, whose results the check measures), and the exemption does not apply to a
   `Self` or trait argument that is not std's. A
   user's impl, and std's impl for a type that holds a user's type (`Option<Holder>`, whose `hash`
   calls `Holder`'s), still count, as does a call whose impl Verus does not know (a type parameter
   of the calling function). One function checks every site where such code
   runs: a direct call, an impl that a bound or a `dyn` value selects, a function value, a `Drop`
   impl. The permission or the claim covers the raw pointers that verified code hands such code,
   not what flows back. (For code that takes no permission and does not claim it, these values
   hold a raw pointer, which is already handed over.) Verus measures each of these types after it
   normalizes it to any depth (a field that is a projection, a projection through an associated
   type's bounds, an opaque type that a verified function defines), and a type that it cannot
   normalize counts as lending. A call whose impl Verus does not know (a method of a type
   parameter's bound) is read with the trait's own type arguments and an unknown `Self`.
   This list is what the check collects. It does not cover trusted code that builds a value whose
   type has verified code, or a `dyn` value, and runs it, or that keeps a pointer that it
   is handed where other code reads it: the first assumption below covers those.
 * statics whose type holds a raw pointer (verified code could store one in it).

A verified `Drop` impl of a type that lends a place is rejected: its `&mut self` may be a value that
code that Verus does not verify owned and changed (it built the value, or took it from a place that
it owned), so that `drop` stores a raw pointer into a place that this code reads later, and nothing
flows back to a call where the check could see it. The measure is the one for the places that such
code gives back (above): a field or type argument that is a `&mut` to a value that holds a raw
pointer (`Option<&'static mut *mut u8>`), a `dyn` value, or a value with interior mutability that
holds one, with each type parameter of the impl counted as lending and a type that Verus cannot
normalize counted as lending. A field of a raw pointer type, plain data, and `PhantomData<T>` do not
lend. vstd and the examples have no verified `Drop` impl of a type that lends. Known false rejection:
a verified `Drop` impl of a generic type with a field of a type parameter (`impl<T> Drop for
Wrap<T>` with `t: T`); a `Drop` impl outside `verus!` is not verified, and its calls are checked
as for any such code.

A function whose result is a reference into memory that a permission argument tracks (vstd's
`ptr_mut_ref`, `ptr_ref`, `ptr_ref2`, and `borrow` and `borrow_mut` of `PCell`) is marked
[`#[verifier::returns_permission_place]`](./reference-attributes.md#verifierreturns_permission_place).
Verus assumes for such a function that the place that its result's reference points to is
inside memory that the permission tracks, so that verified code reaches what it stores there
only through that permission. The places that the referent lends (`ptr_mut_ref` of memory that
holds a `&'static mut *mut u8`) are still checked. Each such vstd function states the claim on
its own declaration. A value that std's atomics or `NonNull` hold by value is owned by its
holder, like a raw pointer or a `Cell`: a function returns it without lending a place. A std
datatype with an address of its own (`Vec`, `Box`, `Rc`, `Arc`, `HashMap`, ...) that such code
returns lends the places of its type arguments that hold a raw pointer (`Vec<*mut u8>`,
`Vec<AtomicPtr<u8>>`): the code may have kept a pointer into the memory that the value owns.
Std datatypes that store their contents inline (`Option`, `Result`, `Cell`, `Mutex`, atomics) do
not: a value of one is a copy that has moved to the caller.

In generic code, Verus checks each instance of a verified generic function that verified code
reaches, with the type arguments of the instance, as it checks code that has none: for
`fn g<T>(t: T) { log(t) }` with an `external_body fn log<T>(t: T)`, `g(5u8)` is fine and `g(p)`
with `p: *mut u8` is rejected, also where `g` is another crate's. A call of a method of a bound
runs the impl that the instance selects, and a verified callee, `Drop` impl, closure or function
value is checked as an instance in turn. The erased compilation does this, after verification. It
starts at each verified function that has no type parameters, and at each verified generic
function with its type parameters left as they are, where it follows the verified functions that
the function uses with arguments that do not depend on the type parameters. So a hand-over that
does not depend on the type parameters is rejected in the crate that contains it. The
instances of a generic function with other type arguments are checked where they are made, also
in other crates, from the function's MIR, if the crate that makes them is compiled by Verus with
the check (see the end of the next paragraph). A crate that Verus verifies keeps the MIR of all its
functions in its metadata, also when only the metadata is built (as `cargo verus verify` does);
a use of a verified generic function of a crate that has no MIR for it (built by another
version of Verus, or without it) is an error that names the crate. The MIR is the code as
written, unless the crate was compiled with `-C opt-level=2` or `3` (without incremental
compilation), where rustc inlines small callees, including ones that Verus does not verify. Verus
checks the code that was inlined from a function that it does not verify as a call of that
function with the arguments of the call. It finds that code by the source scopes that rustc
keeps in MIR for inlined code, and assumes that rustc keeps them.

The rules for what holds a raw pointer are the same in the verification pass and in the instance
check: a std datatype that hides a pointer (a `Waker`) counts as holding one where the function
hands such a type argument on or an instance gives one to a callee that Verus does not verify,
with the same exemptions (method signatures of a bound, a `Context` that the body received and
passes to `Future::poll`, closures and futures in a std field). The check of the received
`Context` runs on the instance's MIR too; a use that it cannot follow counts.

The functions that run are rustc's mono items: the functions with the type arguments that the
crate's code instantiates, which rustc's collector finds from the crate's functions. Verus takes
them in every run that checks, also when no code is generated (`verus` without `--compile`, or
`cargo verus verify`); then the collector starts at the same functions as in a build that
generates code: the entry point and the non-generic functions that the crate exports (for a
library that only builds metadata, those that a crate that uses it can reach). Verus reads the
MIR of each mono item of a function that it does not verify (std's too) with its type arguments,
and checks the verified instances that this function runs, wherever their code lives: one that it
calls, makes or drops, and one that rustc inlined into it (`-C opt-level=2` or `3`, also in a
release build). A generic instance that the crate uses and that rustc does not make but takes from
another crate's shared generics (also when plain rustc compiled that crate) is read from its MIR
in turn, with the instances that it uses; for a crate without that MIR, the run stops with an
error. What such a function does with pointers itself is not checked if Verus does not verify
it. Each verified mono item that nothing reaches this way is checked from its optimized MIR too.
The collector needs the MIR of the generic functions of the other crates; under `cargo verus`,
every crate is built with it (also the ones that Verus does not verify), and for a crate without
it (built by plain cargo, for example) the run stops with rustc's error that names the crate and
Verus's note to rebuild it. rustc's own errors after monomorphization (for example a recursion
that makes ever larger types) are reported in runs without code generation too, unless the check
above already rejected the program. They are those of the functions that a build that generates
code collects, so that code that nothing runs and that a library does not export is not
collected.

What this does not check: Verus checks the verified instances that the code it compiles makes,
and takes it that every other crate that runs verified code was compiled by Verus with the
check. A function of another crate that has no type parameters is not read: Verus assumes that the
crate checked it. So a verified instance that code compiled by plain rustc makes is not checked:
a crate without Verus metadata (under `cargo verus`, one that is not `verify = true`), a build
script or a proc-macro crate (`cargo verus` compiles them with plain rustc), and a crate that was
compiled with `--no-lifetime` (or with `--no-erasure-check`, which skips the check of instances
too). If such a crate has a non-generic function that instantiates a verified generic function
with a raw pointer type, and a crate that Verus checks only calls that function, nothing checks
the instance. Verus does not detect these crates. A crate that Verus checks reads the generic
functions of such crates that it instantiates (from their MIR), but not their other functions.

The check depends on the options. With `--no-erasure-check`, only the verification pass checks:
it checks each verified body, with the function's own type parameters counting as holding no
raw pointer, and no instance is checked. That pass then knows only the verified functions that
the crate uses (the facts of the crate's pruned VIR, not of the unpruned crates that the
default run takes), so a use of a verified function that the crate does not mention counts as a
use of one that Verus does not verify, and the pass rejects it where the default run leaves it to
the instance check: the mode is stricter there, and cannot generate code. With `--no-lifetime`, nothing is checked, also when the
crate is compiled with `--compile`.

Functions of std count by their declared parameter types. Verus assumes that std is parametric in
its own type parameters (it writes through no raw pointer that it gets through them, also from
the methods of their bounds, and it hands such values only back to verified code); that std's
impls of `PartialEq`, `PartialOrd`, `Ord`, `Hash`, `Clone`, `Debug` and `fmt::Pointer` for raw
pointer types, and std's `Drop` impls, write through no raw pointer; and that a reference that a
std function returns points into memory that its arguments reach. vstd marks its specifications
of std functions that take raw pointers and write through none (`<*mut T>::addr`, `NonNull::new`,
...) with `#[verifier::writes_no_tracked_memory]`. vstd's `thread::spawn` and `JoinHandle::join`
carry the claim too, and a second one,
[`#[verifier::only_runs_its_closure]`](./reference-attributes.md#verifieronly_runs_its_closure):
`spawn` moves its closure to a new thread, runs it and returns a handle, `join` returns the
closure's result (or `Err(())` if the thread panicked, dropping the panic's payload; both abort
if `catch_unwind` itself fails), and neither keeps anything that it was given or reads or writes
the closure's captures itself. This can be checked by reading the two functions and std's `thread::spawn` and
`JoinHandle::join`, which they call. Under the claim, the closure is a callable that the
function runs, not a value that it owns: the closure's parameters and result are checked as for
any callback (a closure that gets a place that holds a raw pointer, or returns a value that
lends one, is still rejected), the handle that `spawn` returns stands for the closure's result,
and `join`'s result is checked as the closure's result. The captures of the closure do not count
as values that the function owns, so a closure that captures an `Arc` of a struct with a vstd
atomic may be passed to `spawn`. The claim is rejected on every function that is not vstd's (also in trusted code), and on a
vstd function that takes no closure or handle. The drop glue of the closure's result is still checked where `spawn` is called.

This leaves these assumptions about code that Verus does not verify. Each can be checked by
reading that code alone.

 * Code that takes a permission or claims `writes_no_tracked_memory` writes memory that a
   permission tracks only through the permissions that it takes (none, for the claim).

 * (S1) A trusted callee, a function that Verus does not verify and that takes a permission or claims
   `#[verifier::writes_no_tracked_memory]`, does not make a raw pointer that verified code handed it
   reachable to other code that Verus does not verify. The pointer is a value of one of its parameters, or
   anything made from one (a copy, a field, a reference to the place it points to, its address converted
   back). Two things are excluded, whatever the value involved:
   1. Itself: it keeps no such pointer where code other than itself can read it later: in a static or a
      global (also a `thread_local!`, a `OnceLock`, a `Mutex` in a static, a leaked box that a static
      points to), in a channel or a thread that outlives the call, or in memory that it hands to another
      function that Verus does not verify (its own helper, a callback, a function pointer). std's
      functions are not such functions: `ptr::write` keeps nothing. The one exception is vstd's
      `thread::spawn` (with `JoinHandle::join`), which claims `only_runs_its_closure`, and
      `writes_no_tracked_memory`: it starts a thread that outlives the call and moves the closure
      that verified code gave it there. That thread runs only the closure, which Verus verifies
      as a callable (its parameters and result are checked as for any callback, and what it does
      with its captures is verified code), and `spawn` keeps nothing else: no pointer that it
      was handed is read by code that Verus does not verify, so S1's concern, a pointer that
      reaches such code, does not arise.
   2. Verified code that it runs with a value of its own making. The property intended: it builds no
      value whose type has verified code (a verified `Drop` impl, a verified inherent method, a verified
      impl of a trait), unless it got that value from verified code; and it calls no function, method or
      operator that Verus verifies, by name or by syntax (a path in its body; a method call or an
      operator on a value of any type, a std type included, if it resolves to verified code): a call by
      name counts whatever the value is, since the verified body runs with what the callee passes and may
      store a pointer that it reaches through a parameter that verified code handed in. A verified impl of
      a std trait may be for a std type with a local type argument, or for a local type, and may sit in a
      crate that is downstream of the callee, so whether a type "has verified code" is a property of the
      whole program, not of the callee alone: the reader reads the program (every crate that Verus
      verifies together with the callee), not only the callee.

   Values that verified code made and handed to the callee, and what comes back from them to verified
   code (the result, the parameters and results of callbacks and of the methods of bounds, `&mut`
   arguments' final values, values of its type arguments made through a bound), are not covered by the
   assumption: the lending check above covers them (a check, not an assumption), and a verified `Drop`
   impl of a type that lends is rejected where it is defined, so a drop that the callee runs is covered
   too.

   How to check it: read each trusted callee's body and, for (2), the impls of the program that Verus
   verifies. The trusted callees are the functions that Verus does not verify with a `Tracked` argument
   of one of vstd's permission types (the list in the first item above; `Tracked<Seq<int>>`, `Tracked<IsExposed>`,
   `Tracked<Dealloc>` or another ghost type is not a permission, and Verus then does not treat the function as a
   trusted callee), and
   the functions that claim the attribute (`grep -rn writes_no_tracked_memory`). In each body: (1) no
   static, global, `thread_local!`, channel or thread is named (except vstd's `thread::spawn`
   and `JoinHandle::join`, which only run the closure that verified code handed them, see (1)),
   and no argument goes to a function that
   Verus does not verify other than std's (or another trusted callee that meets this); (2) no path names
   a function, method or type that has verified code (an item that a crate that Verus verifies defines
   with a body that Verus verifies, or a type with a verified `Drop`, inherent or trait impl), and no
   method call or operator (on a receiver of any type, std types included) resolves to such an item.
   Types that carry no verified code (`PCell`, the atomics, `SharedReference`) can be built. vstd's trusted
   callees call std and build vstd's cells, atomics and `SharedReference` only: `ptr_mut_write` is
   `core::ptr::write`, `ptr_mut_ref` is `&mut *ptr`, `PCell::new` and `PAtomic*::new` wrap std's
   `UnsafeCell` and atomics, `with_exposed_provenance` is `addr as *mut T`. Verus does not check this. The test for a permission
   is the `Tracked` argument's own type, at most behind one reference. It is a syntactic marker for the
   functions that this assumption asks the reader to read, not a proof that the caller holds memory: a
   counted permission type can still be made from nothing (`PointsToRaw::empty`), and a raw pointer
   handed to a callee with such an argument is then covered by S1. Known false rejections (fail closed:
   the callee is honest and the caller has a real permission): `Tracked<&&P>`, a generic
   `fn g<T>(Tracked<T>, ..)` with `T = P`, an associated type that normalizes to `P` (the signature is
   not normalized), and `&Tracked<P>`; each costs a rewrite of the signature to `Tracked<P>`,
   `Tracked<&P>` or `Tracked<&mut P>` (a type alias to one of these is counted).

   A program that has a callee that violates S1 verifies, and the assumption covers it, not a check.
   These shapes are the ones that the assumption covers, and each has a test in `raw_ptrs.rs` that
   records that it is accepted: a function that takes a permission and keeps the pointer it is handed
   in a static (`raw_ptr_handover_trusted_keeps_pointer_assumed`); one that calls a verified function by
   name (`raw_ptr_handover_trusted_calls_verified_by_name_assumed`); one that uses method syntax that
   resolves to verified code, on a receiver of a std type (a verified trait implemented for `*mut u8`) or
   through a std impl that forwards to a verified impl (`Option<V>::clone_from` calling
   `V::clone_from`) (`raw_ptr_handover_trusted_method_syntax_assumed`); and one that takes a permission
   made from nothing by `PointsToRaw::empty` and keeps the pointer
   (`raw_ptr_handover_trusted_empty_permission_assumed`).

 * Other code (it takes no permission and makes no claim) writes memory that a permission tracks
   only through raw pointers that verified code handed it, or that it read from places where
   verified code stored them, and never through a pointer that it makes from an integer or
   from a reference into memory that a permission tracks. (A reference to a vstd cell or atomic
   is a raw pointer to it for this check, and so is a `dyn` value, or a std datatype that erases a pointer
   (a `Waker`), which may hide one, so verified code cannot hand such code one.) For
   example, vstd's `expose_provenance` carries the claim, so verified code may hand the address
   that it returns to such code.
 * No code that Verus does not verify makes a pointer from an integer, whatever the integer's
   origin (an argument, a field, a closure capture, memory that verified code may have written,
   or an address that the code computed), except through vstd's `raw_ptr::with_exposed_provenance`,
   which is given the `IsExposed` token of the provenance (a token that tracks no memory, so it is not
   a permission) and claims `writes_no_tracked_memory`: its body is `addr as *mut T`, and it hands no
   pointer on. It returns the pointer to verified code, which can read or write through it only
   with the `PointsTo` of the memory. In code that Verus does not verify, these forms make a
   pointer from an integer: `as *mut T` and `as *const T` from an integer,
   `with_exposed_provenance*`, `without_provenance*`, `from_exposed_addr*`, `with_addr`,
   `map_addr`, address arithmetic on a pointer that is itself made from an integer
   (`null_mut().wrapping_byte_add(a)`), `transmute` and `transmute_copy` to a type that holds a
   pointer, a union read that gives a pointer, reading an integer's memory as a pointer, and
   inline asm. Passing such an integer to other code that Verus does not verify and that does
   one of these counts as doing it.

Verified code may hand addresses (`p as usize`, `p.addr()`, a `usize` that it computed) to code
that Verus does not verify without the check above: the last assumption covers them. A function that
Verus does not verify and that turns such an integer into a pointer and writes through it violates
that assumption, and the program is accepted (`raw_ptr_handover_address_integer_made_into_pointer_assumed`). A vstd
`PPtr<V>` is such an address with a type. It is marked
[`#[verifier::holds_raw_ptr]`](./reference-attributes.md#verifierholds_raw_ptr), which makes the
check treat a value of its type as a raw pointer: verified code hands it only to code that takes a
permission or claims `writes_no_tracked_memory`, and keeps it in verified code otherwise. vstd
marks its cells (`PCell`) and atomics (`PAtomic*`) the same way: a permission tracks their
contents, and code that gets a shared reference to one can write through it, so verified code
hands such a value or a reference to one only to code that takes a permission or claims
`writes_no_tracked_memory`. A value that holds one counts as holding a raw pointer, with one
exception that carries a claim that can be read: a closure that captures an `Arc` of a struct
with a `PAtomicU32` may be passed to vstd's `thread::spawn` (`only_runs_its_closure`, see
above). Known cost: a static whose type holds a cell or atomic is rejected, as any static that
holds a raw pointer, so the example `statics` (a `static Lazy<X>` whose `Lazy` holds a `PCell`)
fails. Accepting such a static when no code of the crate that Verus does not verify names it
would not be enough: a verified function can return a reference to the static (also inside a
struct, an `Option` or from a trait impl, and to another crate) to such code, and a symbol name
(`#[link_name]`, `#[link_section]`) reaches a private static without naming it.

No case is left undecided. What the check does not see is exactly what the first assumption
excludes (a trusted function that keeps a pointer where other code reads it, or builds a value of
a verified type from one), and a reader checks it in the code of the functions that take a
permission or carry the claim.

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
 * [`#[verifier::returns_permission_place]`](./reference-attributes.md#verifierreturns_permission_place)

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

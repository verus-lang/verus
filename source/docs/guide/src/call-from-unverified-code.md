# Calling verified code from unverified code

Of course, the correctness of Verus code depends on meeting the assumptions as provided
in its specification. If you call verified code from unverified code, Verus won't be
able to check that these contracts are upheld at each call-site, so the responsibility
is on the developer to meet them.

The developer needs to meet these assumptions:

 * Any `requires` clauses on the function being called
 * Any trait implementations used to meet the function's trait bounds are implemented
   according to the trait specifications.

Let's consider an example of the latter. Suppose **V** is the verified source code, which declares
a trait `Trait` and a function with a trait bound, `f<T: Trait>`.
Also suppose `Trait` has a function `trait_fn` with an `ensures` clause.

Now suppose we have unverified source **U**, which defines a type `X` and a trait impl
`impl Trait for X`.

Then, in order for **U** to safely call `f`, the developer needs to make sure that
`X::trait_fn` correctly meets the `ensures` specification that **V** demands.

## Defensive programming

To be sure that your verified code remains correct when called from unverified code,
you should check that your public API (both the functions *and* the trait functions you define)
has no `requires` clauses, since you cannot count on unverified code to uphold
those preconditions.  If you have an API function with a precondition, you may
be able to shift the precondition into an implication in the postcondition.
In other words, instead of saying `requires P, ensures Q`, you can write
`ensures P ==> Q`.  If you need to require `P` for safety, e.g., your code will panic
if passed `None`, then you can consider writing a wrapper function that dynamically
checks the argument and only calls your verified code when the value is `Some`.

To systematically enforce this defensive programming discipline,
Verus provides the (experimental) command-line flag: `-V check-api-safety`.

## Requirements on the Drop trait

_Note: We intend to remove this requirement in the future._

Note that the [`Drop` trait](https://doc.rust-lang.org/std/ops/trait.Drop.html) has some special considerations. Specifically, Verus treats `drop`
as if it has the following signature:

```
fn drop(&mut self)
    opens_invariants none
    no_unwind
```

(See [`opens_invariants`](./reference-opens-invariants.md) and [`no_unwind`](./reference-unwind-sig.md).)

For any _verified_ implementation of `Drop`, Verus checks that it meets this criterion.
For unverified implementations of `Drop`, this onus is on the user to meet this criterion.

> [!CAUTION]
> In particular, the user is responsible for not instantiating generic type parameters
> with types whose destructor might panic, in unverified code (see below for what Verus checks).

### What Verus checks about drops

Verus relies on a drop not unwinding at these places:

- the body of a `no_unwind` function (also `no_unwind when e`), including a method of a trait
  impl whose trait method is `no_unwind`;
- an invariant block (`open_local_invariant!`, `open_atomic_invariant!`);
- a call that takes a mutable reference to a field of a datatype with a type invariant.

In the body of an atomic function and in an atomic invariant block, it relies on more: running any
`Drop` implementation is a step of its own there, so no `Drop` implementation may run at all, even
a verified one.

Verus runs two checks of the drops at these places. One reads the body of each verified function
once, with the types of the generic code: it rejects a drop of a value whose type has an
unverified `Drop` implementation of a crate that Verus built, or whose drop glue it cannot see (a
`dyn` type, a projection of a type parameter), and it also rejects a generic function that does
this with a type that does not depend on its type parameters, whether or not anything
instantiates the function. The other checks the instances of the functions that a crate runs, that
is, with the type arguments filled in, and is described in the rest of this section. For each instance of a verified function, it looks at the
values that may be dropped at these places and at the callees that Verus does not verify (the
standard library, `external_body` functions, functions with an `assume_specification`), whose
code it reads with the same type arguments, to any depth. It rejects:

- a drop of a value whose type has an unverified `Drop` implementation of a crate that Verus built
  (this crate or an imported one), or whose drop glue it cannot see (a `dyn` type);
- a callee that may do such a drop, also through a value moved into an `atomically` block;
- a call through a `dyn` value whose implementation (in this crate, or in an imported crate that
  made the value) may do such a drop. Two imported crates that do not import each other are
  compared too: one calls a trait method through `dyn` where Verus relies on no unwinding, and the
  other has an implementation of it that may do such a drop;
- a drop of a value of a type of the standard library whose `Drop` implementation runs a method of
  a type argument that is the user's (`BufWriter<W>` calls `W::write`), if that method is not
  verified or may unwind: the code of the `Drop` implementation is read with the type arguments,
  and so is the code of the standard library functions that it calls with a type of the user (the
  user's type needs no `Drop` implementation: `BinaryHeap`'s `PeekMut` calls `Ord::cmp`);
- in an atomic context, a drop that runs any `Drop` implementation.

Verus also rejects the following, because it cannot see what they run: a call through a function
pointer or a `dyn Fn` value, a callee whose code is not available, a chain of calls too long to
follow (more than 4000 instances), an instance whose type arguments cannot be resolved, and a call through a `dyn` value of a
trait whose implementations may come from an imported crate that was built without this check, or
whose vtables a reading of this crate or of an imported one (below) could not list because it
stopped at one of its limits.

A generic `no_unwind` function is checked for the type arguments that verified code uses where it
relies on the function not unwinding. What the generic body shows is checked in the library whether
or not anything instantiates the function: the drops of its own values (the first check above) and
what a callee does with a value, or a part of a value, whose type does not depend on the function's
type parameters. For the second, the second check reads each verified generic function with its own
type parameters as the type arguments, with the same code that reads an instance that the
compiler lists: the code of the function and of every function that it reaches, verified or not,
the code that the compiler generates for `Clone` of tuples and closures, for `FnOnce` of a closure
that is `Fn` or `FnMut` and for drop glue that the code names, the closures that the code makes
(whoever calls them, also where the code only lends one, as `&mut f` to `map`), the vtables of
the `dyn` values that it makes (also in a callee), with the `Drop` implementations that dropping
their type runs, the vtables and function pointers that the values of the constants that it uses hold, the drop glue of
the values that it drops, and the calls through `dyn` values. A constant that the code uses and
whose value depends on a type parameter cannot be evaluated here: the code that computes it is
read instead, as the code of a function is (a vtable or a function pointer in the value comes from
that code), whatever the type of the constant (a vtable pointer can be transmuted into raw
pointers, bytes or integers). The reading has limits, and fails closed at each. It reads at most
32000 functions and instances, and a chain of up to 16 constants that depend on the parameter.
Where it stops, the vtables of the crate are not known (of every trait, at either limit: the
allocation that a constant points to can hold a vtable that the type of the constant does not
show, so no type excepts a constant that is not read), so a call through a `dyn` value of such a trait where
Verus relies on no unwinding is rejected, in the crate and in the crates that import it, as for a
crate built without the check. The function itself is rejected where the part that is not read may
reach code of the user (verified functions reached there would not be checked; code of `core`,
`alloc`, `std` and the `hashbrown` that `std` is built from, instantiated with types that hold
nothing of the user, does not count, and the function is accepted with what lies behind the limit
unread), and where a
constant that is not read may hold a function pointer. A chain of calls that has one function on
it more than 128 times (the recursion limit of the compiler, which counts each function, not the
length of the chain) or that repeats a function with types that grow (below) has endless
instances. The other difference is that what does not resolve without a type parameter is
skipped. A callee that is selected without
knowing the parameter (a free or inherent function, or a trait method whose impl the types that
are not parameters decide) is read with the arguments as they are, and the drop glue of a value whose
type mentions a parameter is checked for the parts that do not depend on it (the fields, tuple
components, elements and variants of other types, and the `Drop` implementation of the datatype,
also a generic one such as `impl<T> Drop for S<T>`, which is the same in every instance). So
`f((d, mkp()))`, with `d: T` and `mkp()` giving a type with an unverified `Drop` implementation, is
rejected in a generic function that nothing instantiates, as it is in the function for any `T`;
so is `f((d, b))` with a `Box<dyn Tr>` `b` (the drop glue of a `dyn` type is not known), and a call
of a method through a `dyn` value that a callee makes from the parameter. What only a type
argument shows, such as a type parameter that stands for a type with an unverified `Drop`
implementation, or a call whose callee only the parameter selects, is checked by the crate that
instantiates the function, if Verus verifies that crate.

Verus trusts, without checking:

- unverified code, and the instances that it makes in crates that Verus does not verify: if such
  code instantiates a verified generic function, or makes a `dyn` value that verified code calls,
  with a type whose `Drop` implementation panics, Verus does not see it (see the caution above).
  Within a crate that Verus verifies, the instances that its unverified functions make are checked
  where they reach one of the places above, as far as the compiler lists them: for a binary, every
  instance that `main` reaches; for a library, those that its exported and its verified functions
  reach;
- in a generic function that nothing in the crate instantiates, what only the type parameter
  decides: the drop of a value of the type parameter itself (or a projection of it), a call of a
  trait method whose impl cannot be selected without the parameter (`T::m()`, and a method that
  a bound of the function stands for: with `impl<U: Copy> Run for U`, the call `d.run()` in a
  function with `T: Run` is not seen, while the same call in a function with `T: Copy` selects
  the impl, which is read), and the code that such a call runs; the vtable
  methods of a `dyn` value that is made from a type that mentions the parameter
  (`let s = Sd(d); let r: &dyn Tr = &s;`) when the impl cannot be selected without the parameter
  (an impl for `Sd<u8>` only, with the bound `Sd<T>: Tr` on the function), and an impl that
  forwards to the parameter (`impl<T: Tr> Tr for Sd<T> { fn m(&self) { self.0.m() } }`), whose
  call is then one that only the parameter selects. A constant that only the parameter selects
  (`T::C`) is in the same case. So is a standard library impl that is specialized on a property
  of the parameter, such as `Copy` or `TrustedLen`: for a function that only crates that Verus
  does not build instantiate, the specialized impl is not selected without the parameter, and
  neither it nor the methods of a type of the user that it calls are read. Examples: `Vec::clone`,
  `vec![x; n]`, `<[T]>::to_vec`, `extend_from_slice`, `clone_from_slice`, `Vec::from(&[T])`,
  `concat` and `<[T; N]>::clone` with the `Clone` implementation of the element type; `collect`,
  `extend` and `zip` over an iterator of the user with its `next`; `==` and `contains` over slices,
  `Vec`s and arrays with the `PartialEq::eq` of the element type. (A closure that such a callee
  calls is read where the function makes it.) Where the impl is selected in every instance
  (`impl<T> Tr for Sd<T>`, or `impl<T: Bound> Tr for Sd<T>` in a function with that bound), its
  methods are read with the parameter kept, as a callee is, and are checked at every call through
  a `dyn` value of that trait method (also of `dyn Tr<T>`, whose trait arguments mention the
  parameter). This holds for a `dyn` value that the function makes, that a callee makes
  (verified or not), and that is made from types that do not mention a parameter, whose vtable
  methods are listed and checked as in a function that is not generic. Dropping such a `dyn` value
  is rejected in the places that rely on no unwinding, as for any `dyn` value. The part of a mixed
  value that does not depend on the parameter is checked (above). A verified generic callee that
  is given only parameters (`eat::<T>(d)`) is checked as a function of its own, not with the
  caller's arguments; one that is given a parameter and a type that does not depend on it, or a
  `dyn` type, in one argument (`eat::<(T, P)>`, `eat::<(T, Box<dyn Tr>)>`) or in separate type
  arguments (`vg::<T, P>`), is checked with the arguments as they are, in the environment of the
  generic function. A function that calls itself, or through other functions, with types that
  each hold the types of an earlier call and more (`rec::<(T, P)>` called from `rec::<T>`) has
  endless instances, and the compiler cannot build an instance of such a function. The check
  stops reading where a function repeats with types that grow on a chain of calls, or is on the
  chain more than 128 times; where code that is relied on would stay unchecked (the function has a
  place that relies on no unwinding, or code that such a place calls), it rejects the function with
  an error that says that the check cannot follow the recursion. A chain of more than 128 different
  functions is not a recursion and is read to its end. A function that repeats the same instances (`sw::<A, B>` calling `sw::<B, A>`, or a
  call of a base instance `sw::<A, Q>`) is read once for each instance, and accepted when its
  code is clean;
- the `Drop` implementations of the standard library and of crates that Verus did not build,
  unless a type argument is the user's (see above);
- a function with `external_body` or an `assume_specification` that is `no_unwind` and gets
  nothing from its caller: its type arguments and the types of its parameters and result are
  scalars, `str`, references, slices, arrays, tuples, or datatypes of these types without an
  unverified `Drop` implementation (no `dyn` value, closure or function pointer, and no type
  parameter that stands for another type), and it has no type argument at all (below).
  Such a function keeps its `no_unwind` claim, which states that the values that its own code
  makes, of types that its author knows, are not dropped by a panicking `Drop`. This is part of
  the trust in the claim of an `external_body` function or an `assume_specification`. A value
  that the function names itself reaches it without passing through its type arguments or
  signature, and Verus does not see it: a value kept in a `static` or a thread-local, and a value
  handed over as a raw pointer (or an address) that the function casts back to the type of the
  value. The author's claim covers these.
  A callee that gets a closure or a `dyn` value is read instead. So is a callee that has a type
  argument, unless it is a function of `core`, `alloc` or `std`: what its bounds select (a trait
  method that it calls with a type parameter) is decided by the type arguments of the call, so it
  can be code of the caller's crate, for any type, `u8`, `Vec<u8>`, a tuple, `&str` or `()`
  included, which the claim of the callee does not cover. The body of such a generic function
  is read for every type argument, so a false claim in it is caught, also where the bounds of
  the type parameter are markers (`T: Send`): a blanket impl that the body selects with the
  parameter (`<T as Mk>::mk()` with `impl<T: Send> Mk for T`) is read, and so is its code. A body
  that is clean is accepted for every type argument. The read reaches everything that the body
  calls, so a body that calls `format!` or `println!` is rejected for every type argument, `u8`
  included: the code of `std::fmt::format::format_inner` and `std::io::_print` is not available
  (their argument type, `fmt::Arguments`, holds function pointers). A call of `to_string` with
  `T: Display` or of `HashMap<u8, u8>::insert` is accepted there for std types. A function that
  is not generic is trusted if it gets nothing of the kinds above: it names the code that it
  runs itself. The same holds
  in an atomic context for a callee whose specification says that it is atomic.
  The trust is in the claim, and the claim of a function covers the code that the function names
  itself. When the code of such a function is read (because its signature is not plain, or it
  has a type argument), a function that this code calls by name, and that Verus does not
  verify, is covered by the claim if its own signature is plain, whether or not it has a claim
  itself, and so are the functions that it calls by name, and so on. The claim covers also a
  `dyn` value that such a plain function reads from a `static` and calls. A function that the code
  reaches through a value of its caller is not the author's code: a method called through a `dyn`
  value, or a trait method that is resolved with a type that the caller gave. It is covered only
  by a claim of its own (`no_unwind`, or `atomic` in an atomic context), and is read otherwise, as
  is any function that Verus does not verify and that is reached with no claim above it (an
  `external_body` impl method of a trait method that is not `no_unwind`, reached through a `dyn`
  call, is one). A claim `no_unwind when e` is a claim of its own only for a callee of a call in
  verified code, where Verus checks `e` (for a method called through `dyn`, the `e` of the trait
  method, so the same claim of every implementation counts, if the vtable is made in the same
  crate as the call; if another crate makes it, the condition does not count there, and the
  implementation method is rejected if it may drop a value with an unverified `Drop`
  implementation for any argument); below that, the claim of a body that
  names the callee covers it, and otherwise the callee is read, as nothing checks `e` there, and so
  is a callee that has a type argument, whatever `e` says. The functions of
  `core`, `alloc` and `std` are the exception: they are trusted when their signature is plain,
  with or without a specification, and the code of the standard library is not read there. A function of `core`, `alloc` or `std` that is given a type of the user's (a datatype that is
  not std's, a closure, a function, or a `dyn` type, also inside `&`, `&mut`, `Box`, a tuple or
  another std type) for a type parameter that its bounds let it call code of (a trait with a
  method, a constant or a type, or a projection bound; the arguments of the trait of a trait
  method count, so `<u8 as Into<W>>::into` holds `W`) is read, and the std code that calls the
  user's impls is followed. This is complete for the user's code that std can select: std code
  cannot name a trait of the user's, so an impl of the user's that std code selects is an impl of
  a trait of std (or of another library) whose trait reference names, by the orphan rules, a type
  of the user's, a closure, or a fundamental wrapper of one (`&W`, `&mut W`, `Box<W>`, `Pin<W>`);
  that type is a generic argument of the callee or of its bound, and an associated type that a
  user impl sets is replaced by its value. A `dyn` value can hide such a type (the coercion is in
  the user's code), so any `dyn` counts. A std function whose bounds give no code to such a type
  (`mem::swap`, `Vec::len`), and one that gets std types only, keep the trust by a plain
  signature.
  The covering rule is not used in an atomic context, where
  only the claim `atomic` of the callee itself counts.

The check runs unless `--no-lifetime` or `--no-check-drops` is given (a crate that is exported and
built with `--no-check-drops` runs it and records what it finds, as described next).

A library that is built with `--no-check-drops` and `--export` (and verifies its function bodies)
still runs both parts of the check on its own code, as a build without the option does: the check
on the instances, over every function it has that is not generic, including the ones that it never
calls (public functions, trait impl methods, `Drop` impls, and methods that are reached only
through a `dyn` vtable, a function pointer in a `static` or `const`, or drop glue), and the check
of the body of each verified function, which also sees the drops of a generic function that
nothing in the library instantiates (the check on the instances reads such a function too, with its
own type parameters). What they find is not an error in the library.
The library records each problem in its export (the crate, the function, the reason and the
source location) and the build prints one warning that says how many problems it found (counted
by source location: a generic function that is used with several types is one problem, and so are
two problems at the same place, which the export keeps as one: where both checks find something at
one place, the export has the finding of the check on the instances) and that
crates importing the library will report them. The library also exports which trait methods it
calls through a `dyn` value where Verus relies on no unwinding or on atomicity, and which of its
vtable methods break that, as a library built with the check does. For the importing crates:

- A crate that imports such a library and runs the check reports each recorded problem as an
  error that names the library, the function and the reason, and says that the library was built
  with `--no-check-drops`. The problem is reported whether or not the importing crate calls the
  function. Where the importing crate's own check follows the code of the library to the same
  problem, it is reported once, as the recorded error. Where the importing crate (or a crate
  between them) makes a vtable for a trait method that the library calls through `dyn` in a
  place that relies on no unwinding or on atomicity, the impl method is checked there, as for any
  library: a crate built with `--no-check-drops` records it, and a crate that runs the check
  rejects it. A verified impl method must be `no_unwind` where the library relies on no
  unwinding, and atomic where it relies on atomicity, as in one crate (no trait method can be
  atomic, so it is rejected there); an `external_body` impl method is checked for its drops.
- A crate that is built with `--no-check-drops` itself accepts the recorded problems. If it is
  exported, it passes on the problems of the libraries that it imported, so a crate that imports
  it and runs the check reports them too.
- Generic functions of the library that only an importing crate instantiates are checked on the
  instances of the importing crate, as for any other library. What the library's checks reject in
  a generic function (a drop of a projection of a type parameter, a drop of a value whose type does
  not depend on the parameters, or a call that drops such a value) is recorded and reported by the importing crate
  whatever the importing crate makes of the function, as the library would be rejected if it were
  built with the check.
- A crate that imports a library built with `--no-check-drops` also follows its code as
  described below for libraries that did not run every check. This adds rejections only.
- A library that is built with `--no-check-drops` and is not exported cannot be imported, and its
  build is as it was: the check does not run.

A library that is built with `--no-lifetime` (the check needs the lifetime checks' MIR and cannot
run there), with `--no-verify`, or with one of the options that verify only a part of the crate
(`--verify-root`, `--verify-module`, `--verify-function`, `--verify-only-module`) did not run
every check, and records nothing. A crate that imports it treats the library's verified functions
like functions that Verus does not verify (this is also what happens to a library that is built
with `--no-check-drops` and was not verified):

- Where verified code of the importing crate relies on no unwinding, a call to such a function, and
  a drop of a value whose `Drop` implementation is one of the library's (also as a field of a
  value, or inside `Vec`, `Option` or `Box`), is followed through the code of the function or
  implementation and the functions that it calls, to any depth. If the code is not available, the
  call or drop is rejected.
- The library's own invariant blocks and `no_unwind` or atomic bodies are checked in the importing
  crate, since the library did not check them. They are checked for the instances of its generic
  functions that the importing crate lists, and for each function (generic or not) that code of the
  importing crate reaches, by a call, by naming it (as a function pointer, for example) or by
  making a closure, through the code of the importing crate and through the code of the library's
  verified functions that it reaches so, to any depth.
- Not followed to find such a function: the code of the library's functions that Verus does not
  verify, the entries of a `dyn` vtable, drop glue outside the places that rely on no unwinding,
  and function pointers in a `static` or `const` of the library. A verified function of the library
  that is reached only in one of these ways is not checked by anyone. A function that the
  importing crate does not reach is not checked by anyone either.

A call through a `dyn` value of a trait that an imported crate calls where Verus relies on no
unwinding is rejected if the check did not run on one of the imported crates (its vtables are not
known).

# Warning

As discussed in [the last section](./memory-safety.md), the memory safety of a verified
program is conditional on verification. **Therefore, calling verified code from unverified
code could be non-memory-safe if the unverified code fails to uphold these contracts.**

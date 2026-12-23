# const declarations

In Verus, `const` declarations are treated internally as 0-argument function calls. 
Thus just like functions, `const` declarations can be marked `spec`, `proof`, `exec`, 
or left without an explicit mode. 
By default, a `const` without an explicit mode is assigned a dual `spec/exec` mode. 
We'll go through what each of these modes mean.

## `spec` consts
A `spec const` is like a `spec` function with no arguments.
It is always ghost and cannot be used as an `exec` value. 

```rust
{{#include ../../../../examples/guide/const.rs:spec_const}}
```

## `proof` and `exec` consts
Just as `proof` and `exec` functions can have `ensures` clauses specifying a postcondition, 
`proof` and `exec` consts can have `ensures` clauses to tie the declaration to a `spec` expression. 
The syntax follows the syntax of a function definition. 

```rust
{{#include ../../../../examples/guide/const.rs:exec_const_syntax}}
```

Note here that we can also use `assert` when defining the const, 
and that we can define it using a call to another `const` function. 

```rust
{{#include ../../../../examples/guide/const.rs:exec_const_complicated}}
```

## `spec/exec` consts
A `const` without an explicit mode is dual-use:
it is usable as both an `exec` value and a `spec` value. 

```rust
{{#include ../../../../examples/guide/const.rs:spec_exec_const}}
```

Therefore, the `const` definition is restricted to obey the rules
for both `exec` code and `spec` code.
For example, as with `exec` code, its type must be compilable (e.g. `u8`, not `int`),
and, as with `spec` code, it cannot call any `exec` or `proof` functions. 

```rust
const fn foo() -> u64 { 1 }
const C: u64 = foo();  // FAILS with error "cannot call function `foo` with mode exec"
```

A `match`, `if` or `let` in the initializer of a free const or of an associated const of an
inherent impl is allowed as long as its parts are:
`const B: u8 = match K { 0 => 255, _ => 0 };` and `const C: u8 = { let x = K; x + 1 };`
are readable in `spec` code. A `match` on an `exec` value, or an arm or `let` that calls an
`exec` function, is rejected like such a call anywhere else in the initializer.

An explicit panic (`panic!`, `unreachable!`, `unimplemented!`, ...) as a branch or arm of the
initializer is allowed too. Evaluating the panic is a compilation error for the program
(or, in a generic impl, for the instance that uses the const), so no executable code sees the
value in that case. The `spec` value there is an arbitrary value of the type, about which nothing
is known: `const P: u8 = if K == 0 { panic!("zero") } else { 0 };` with `K == 3` gives `P == 0`,
and in `impl<const N: u8> S<N> { const V: u8 = if N == 3 { panic!() } else { 7 }; }`, `spec`
code knows `S::<N>::V == 7` for `N != 3` and nothing about it for `N == 3`. This adds no
assumption. (A panic in a statement, as in `{ assert!(K > 0); 5 }`, is not a branch or arm and is
still rejected.)

Because of that arbitrary value, a read of such a const in `proof` code has mode `spec`: it
cannot be bound with `let tracked`, passed as a `tracked` argument or used with
`use_type_invariant`, since no value of the type need exist for an instance that compiled code
does not read. The same holds for a const whose initializer reads such a const.
This applies to free consts and to associated consts of inherent impls. The initializer of an
associated const of a trait (a default, or in an impl) is checked as before: a `match`, a `let`
and a panic in it are still rejected, and so is a read of a const with a panic in it. Reads of trait consts are not affected,
so `T::N` and `<A as Tr>::N` have the same modes as without this rule. Uses in `spec` code are
unaffected.

## Using an `exec const` in a `spec` or `proof` context
Similar to functions, if you want to use an `exec const` in a `spec` or `proof` context, 
you can annotate the declaration with `#[verifier::when_used_as_spec(SPEC_DEF)]`, 
where `SPEC_DEF` is the name of a `spec const` or a `spec` function with no arguments. 

```rust
{{#include ../../../../examples/guide/const.rs:when_used_as_spec}}
```
In this example, without the annotation, Verus will give the error 
"cannot read const with mode exec." 

Moreover, attempting to use the annotation 
`#[verifier::when_used_as_spec(layout::size_of::<usize>)]`,
without defining `SPEC_USIZE_BYTES` separately,
will also result in an error: 
`when_used_as_spec` can only handle the case when two functions or consts have the same signature. 
It doesn't handle using something like `::<usize>` to coerce a function to a different signature.

## Trouble-shooting overflow errors
Verus may have difficulty proving that a `const` declaration does not overflow; 
using `#[verifier::when_used_as_spec(SPEC_DEF)]` 
or `#[verifier::nonlinear]` may help. 

For example, here `#[verifier::nonlinear]` is added to prevent the error 
"possible arithmetic underflow/overflow." 
This allows Verus to reason about the (seemingly) 
non-linear expression `BAR_PLUS_ONE * BAR`, 
instead of giving up immediately. 
See the [chapter on non-linear reasoning](nonlinear.md) for more details.

```rust
{{#include ../../../../examples/guide/const.rs:nonlinear}}
```
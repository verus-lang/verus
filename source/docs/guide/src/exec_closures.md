# Closures

In the previous chapter, we saw how to pass functions as values, which we did by referencing
function items by name. However, it is more common in Rust to create functions
using _closures_.

## Preconditions and postconditions on a closure

Verus allows you to specify `requires` and `ensures` on a closure just like you can for
any other function.
Here's an example, calling the `vec_map` function we defined in the
[previous chapter](./exec_funs_as_values.md):

```rust
{{#include ../../../../examples/guide/higher_order_fns.rs:vec_map_example_with_closure}}
```

A closure with `requires` or `ensures` needs a block body, and a named result needs a return
type, as in `|x: u32| -> (y: u32) requires x < 1000 ensures y == x + 1 { x + 1 }`.
To keep a closure's executable syntax as it is, put the specification in a
[`#[verus_spec]`](./exec_attr.md) attribute instead, also inside `verus!`:

```rust
let f = #[verus_spec(y: u32 => requires x < 1000, ensures y == x + 1)] |x| x + 1;
```

The attribute takes `requires` and `ensures`, and for `proof_fn` closures also
`opens_invariants`. The type in `y: u32 =>`
is used only for the specification: the closure does not get it as its return type, since the
compiled program does not have the attribute, and Verus checks that it is the closure's return
type. The compiled program has the closure as written, `|x| x + 1`. As with the closure's own
`requires`, a closure whose specification names no result needs no return type inside
`verus!`; outside `verus!`, the attribute needs one (`#[verus_spec(r: () => requires ..)]`).

## Closure capturing

One of the most challenging aspects of closures, in general, is that closures
can capture variables from the surrounding context.
Rust resolves this challenge through its hierarchy of function traits:
`FnOnce`, `FnMut`, and `Fn`.
The declaration of the closure and the details of its context capture determine
which traits it has. In turn,
the traits determine what capabilities the caller has: Can they call it more than
once? Can they call it in parallel?

See [the Rust documentation](https://doc.rust-lang.org/book/ch13-01-closures.html#moving-captured-values-out-of-closures-and-the-fn-traits) for a more detailed introduction.

In brief, the traits provide the following capabilities to callers and
restrictions on the context capture:

|          | Caller capability                            | Capturing                               |
|----------|----------------------------------------------|-----------------------------------------|
| `FnOnce` | May call once                                | May move variables from the context     |
| `FnMut`  | May call multiple times via `&mut` reference | May borrow _mutably_ from the context   |
| `Fn`     | May call multiple times via `&` reference    | May borrow _immutably_ from the context |

Verus does not yet support borrowing mutably from the context,
though it does handle moving and immutable borrows easily.
Therefore, Verus has better support for `Fn` and `FnOnce`---it does not yet take advantage of the
capturing capabilities supported by Rust's `FnMut`.

Fortunately, both move-captures and immutable-reference-captures are easy to handle,
as we can simply take their values inside the closure to be whatever they are at the program
point of the closure expression.

Example:

```rust
{{#include ../../../../examples/guide/higher_order_fns.rs:closure_capture}}
```

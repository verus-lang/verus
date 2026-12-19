# Panic specifications

In the previous section, we saw a piece of code that intentionally panics:

```rust
#[check_user_panics(false)]
fn checked_double(x: u8) -> (res: u8)
    ensures res == 2 * x,
{
    if x >= 128 {
        panic!("checked_double: overflow");
    }
    x * 2
}
```

That's great and all, but it leaves clients in the lurch.
The `checked_double` function contains the `panic!` as a purely internal detail. Nothing in
its specification says anything about panicking, so a client would have to conservatively assume
it can just panic for any reason whatosever.
In this section, we'll see how to write specifications that describe the panicking behaviors.

## Normal and abnormal exits

A function can exit by either a _normal exit_ or a _panicking exit_.

In a normal exit, the function returns a value of the appropriate return type,
and execution continues in the caller function.
The standard `ensures` clause, which we have been considering everywhere in the guide up until now,
concerns only the _normal exit_.

A _panicking exit_ occurs when the callee panics.
In fact, panicking exits can be divided further. When a panic occurs during execution of a Rust program,
the runtime first calls the [panic handler](https://doc.rust-lang.org/nomicon/panic-handler.html)
(which, e.g., might print a backtrace to `stderr`)
and then either [aborts the program](https://doc.rust-lang.org/std/process/fn.abort.html) or [unwinds](https://doc.rust-lang.org/nomicon/unwinding.html).
This is usually determined by the [`panic` codegen option](https://doc.rust-lang.org/rustc/codegen-options/index.html#panic).
There are thus two kinds of abnormal exits: aborting exits and unwinding exits.

The `ensures[panic]` clause can be used
to write postconditions that apply only on _panicking exits_.
You can also write `no_panic` as a shorthand for `ensures[panic] false`, i.e., an assurance
that the function will not panic.

You can also write postconditions specifically about unwindings exits—a subset of the panicking exits—via `ensures[unwind]` and `no_unwind`.
See [Unwinding and Recoverable Panics](./recoverable_panics.md) for more on this.

## Example

Here, we'll demonstrate the use of panicking-exit preconditions.

In all our examples, we'll keep the `#[check_user_panics(false)]`.
Thus, all panic-related errors will result from our explicit specifications.

```rust
#![check_user_panics(false)] // apply to the whole module
use vstd::prelude::*;

verus!{

fn checked_double(x: u8) -> (res: u8)
    ensures res == 2 * x,
    ensures[panic] x >= 128,
{
    if x >= 128 {
        panic!("checked_double: overflow");
    }
    x * 2
}

fn client()
    no_panic
{
    let r = checked_double(20);
    assert(r == 40);
}

}
```

First, we have `checked_double` again, this time with a new `ensures[panic]` line,
which says that _if_ `checked_double` panics, then `x >= 128`.
The `ensures` clause, as usual, only applies to the normal exit path, and it is unchanged from what
we had before.

Let's look carefully at how Verus checks each of the above functions.

First, let's look at `checked_double`. Verus has to check two different exit paths,
one from the `panic!` line, and one from the returned expression at the end of the block:

```rust
fn checked_double(x: u8) -> (res: u8)
    ensures res == 2 * x,
    ensures[panic] x >= 128,
{
    if x >= 128 {
        panic!("checked_double: overflow"); // checks the panicking-exit postcondition: `x >= 128`
    }
    x * 2 // checks the normal postcondition: `res == 2 * x`
}
```

Now let's look at `client`.

```rust
fn client()
    no_panic
{
    let r = checked_double(20);
    assert(r == 40);
}
```

The call to `checked_double(20)` has two exiting paths.

 * In the normal path, we get the return value `r` and postcondition `r == 2 * 20`. We then proceed to the next line `assert(r == 10)`.
 * In the panicking path, the panic bubbles up and `client` panics as well. However, `client` is marked `no_panic`, i.e., `ensures[panic] false`, so we need to prove `false`. Fortunately, the `ensures[panic]` clause on `checked_double` gives us `20 >= 128`, which lets us prove the contradiction.

### Panicking postconditions verus preconditions

In previous chapters, we would have defined `checked_double` with a `requires` clause.

```rust
fn checked_double(x: u8) -> (res: u8)
    requires res < 128,
    ensures res == 2 * x,
...
```

What's the difference?

 * With a `requires` clause, the condition `x < 128` is assumed at the beginning
   of the `checked_double` function. Only these paths are checked, and paths with `x >= 128`
   are not checked.
 * Without the `requires` clause, _all_ paths are checked, including the `x >= 128` paths.

In particular, this means that in the latter case, the `x >= 128` paths are still checked for
other properties like memory safety and freedom from undefined behavior, even when they
allow panicking behaviors. In some cases, this may mean having slightly more proof obligations.

To concretely see the difference, let's consider what happens when potential UB is inserted
into the code. We'll use [`std::hint::unreachable_unchecked`](https://doc.rust-lang.org/std/hint/fn.unreachable_unchecked.html), which Rust considers to be UB.

```rust
fn checked_double_1(x: u8) -> (res: u8)
    ensures res == 2 * x,
    ensures[panic] x >= 128,
{
    if x >= 128 {
        // this is an error; Verus requires UB-freedom even on panicking paths.
        unsafe { std::hint::unreachable_unchecked() }

        panic!("checked_double: overflow");
    }
    x * 2
}

fn checked_double_1(x: u8) -> (res: u8)
    requires x < 128,
    ensures res == 2 * x,
{
    if x >= 128 {
        // this is ok; because of the `requires`, this path is unchecked.
        unsafe { std::hint::unreachable_unchecked() }

        panic!("checked_double: overflow");
    }
    x * 2
}
```

If a function is intended to be called from unverified code
(which is of course unable to check the precondition), it may be more appropriate
to use `ensures[panic]`.

### Writing panicking postconditions as preconditions

We just explored the difference between `ensures[panic]` and `requires`.
However, one might want the stronger specification of `ensures[panic]` to be desirable
while still preferring the "precondition style".

Verus provides an equivalent form, `requires[no_panic] e`, which is equivalent to
`ensures[no_panic] !e`. The former says, "if `e` holds, then the function does not panic,"
while the latter says, "if a panic occurs, then `!e` holds".
These statements are contrapositives, i.e., they are equivalent.

This lets us write the panicking specification in a form that should look a little more familiar:

```rust
fn checked_double(x: u8) -> (res: u8)
    requires[no_panic] x < 128
    ensures res == 2 * x,
{
    if x >= 128 {
        panic!("checked_double: overflow");
    }
    return x * 2;
}
```

This can be more intuitive, since users of the function often want to know what precondition
they need to establish in order to correctly call the function. Don't get it confused with a
"normal" precondition, though. Verus still has to check the panicking paths for memory safety,
like we saw above.

Furthermore, the `requires[no_panic]` registers the condition as a [user panic](./user_panics.md), causing it to be checked if `check_user_panics` is enabled.

### Two-way implications

Sometimes you want to prove a two-way implication: if condition X holds, then the function will exit
normally, and if X doesn't hold, then it panics.
For this, we'd need to write _two_ postconditions, one for the normal exit, and one for the panicking exit:

```
fn example()
    ensures X,
    ensures[panic] !X,
```

Or equivalently:

```
fn example()
    requires[no_panic] X,
    ensures X,
```

However, both of these forms require us to repeat the `X` condition, which is unwieldy.
Thus, we have a shorthand:

```
fn example()
    requires[no_panic exact] X,
    ensures X,
```

## Summary

| Signature header             | Meaning                                                     | Considered "user panic"? |
|------------------------------|-------------------------------------------------------------|--------------------------|
| `ensures e`                  | Condition must hold on any normal exit                      |                          |
| `ensures[panic] e`           | Condition must hold on any panicking exit (unwind or abort) |                          |
| `ensures[unwind] e`          | Condition must hold on any unwinding panicking exit         |                          |
| `no_panic`                   | `ensures[panic] false`                                      |                          |
| `no_unwind`                  | `ensures[unwind] false`                                     |                          |
| `requires[no_panic] e`       | `ensures[panic] !e`                                         | ✓                        |
| `requires[no_panic exact] e` | `ensures e`, `ensures[panic] !e`                            | ✓                        |

> [!NOTE]
> Since unwinding panics are recoverable, it is possible that a function executes a panic handler,
> recovers from a panic, and returns. For the purposes of these specifications, this still counts
> as a normal exit, not a panicking exit.
> In other words, it is still possible for a `no_panic` function
> to execute the panic handler, which may have observable side effects
> (like printing a backtrace to stderr).

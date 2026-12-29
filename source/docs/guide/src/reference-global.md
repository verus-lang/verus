# The "global" directive

In most cases, Verus has no access to [layout information](https://doc.rust-lang.org/reference/type-layout.html), such as the size
([`std::mem::size_of::<T>()`](https://doc.rust-lang.org/std/mem/fn.size_of.html))
or alignment ([`std::mem::align_of::<T>()`](https://doc.rust-lang.org/std/mem/fn.align_of.html))
of a struct.
Such information is often unstable (i.e., it may vary between versions of Rust)
or may be platform-dependent (such as the size of `usize`).
Though vstd does provide some [axioms for stable, platform-independent layout information](https://verus-lang.github.io/verus/verusdoc/vstd/layout/index.html),
(e.g., for primitives and pointer types), in most cases you will need to deal with types that have unstable layouts.

This information can be provided to Verus as needed using the `global` directive.

For a type `T`, and integer literals `n` or `m`, the `global` directive is a Verus item
that takes the form:

```verus-grammar
V@[global_item] ::= global layout R@[T:type] is size == R@[n:int_literal], align == R@[m:int_literal]
              | global layout R@[T:type] is size == R@[n:int_literal]
              | global layout R@[T:type] is align == R@[m:int_literal]
```

The global directive both:

 * Exports one or both of the axioms `size_of::<T>() == n` and `align_of::<T>() == m` for use in Verus proofs, in every module of the crate
 * Creates a "static" check ensuring the given values are actually correct when compiled.

The second check happens when Verus compiles the erased program with rustc.
That is the case when codegen is run, and also in an ordinary verification run,
unless the lifetime or erasure checks are disabled.
The check is evaluated on the platform that compiles the program.

In order to keep the layout stable, it is recommended to use Rust attributes
like [`#[repr(C)]`](https://doc.rust-lang.org/reference/type-layout.html#reprc-structs).
Keep in mind that the Verus verifier gets no information from these attributes.
Layout information can only be provided to Verus via the `global` directive.

## Derived layout

With the option `-V derive-layout`, Verus uses the size and alignment that rustc computes for the
compilation target for concrete types (types without type parameters) that the crate mentions and
that have no `global` directive.
It is as if `global layout T is size == n, align == m` had been written.
For example, `size_of::<S>() == 16` can be proved for `struct S { a: u64, b: u32 }`
without a directive.
The size and alignment of a type parameter remain unknown.
A type with a `global` directive gets no derived fact in this crate.
The facts that an imported crate derived for such a type are not used either, if the directive is
in this crate or in a crate that this crate imports.
A crate that does not import the crate with the directive may use the derived facts of its
imports.
Without the option, derived facts exported by imported crates are not used either.

By using the option, you assume that the verified program is compiled by the same rustc,
for the same target and with the same flags as the verification.
The facts are those of that target.
They are not portable to other targets, whatever width `global layout usize` declares:
for example, `align_of::<u64>()` is 8 on `x86_64` and 4 on `i686`.
Unlike a `global` directive, a derived fact is not checked when the erased program is compiled.
The layout of a `repr(Rust)` type is not specified and may change between versions of rustc.
The crate records its target, and crates with derived facts for different targets cannot be
combined.

Layouts that contain `usize`, `isize`, or a pointer are derived only if the crate declares the
width of `usize` to be that of the target (`global layout usize is size == 8` on a 64-bit target).
`&mut T`, `Box<T>`, `Rc<T>` and `Arc<T>` get a fact only if their layout equals that of `&T`.
`-V axiom-usage-info` lists the facts that a function uses.

## With `usize` and `isize`

For the integer types `usize` and `isize`, the `global` directive has additional behavior.
Specifically, it influences the _integer range_ used in encoding `usize` and `isize` types.

For an integer literal `n`, the directive,

```
global layout usize is size == n;
```

Tells Verus that:
  * `usize::BITS == 8 * n` 
  * `isize::BITS == 8 * n` 
  * The integer range for `usize` (`usize::MIN ..= usize::MAX`) is <code>0 ..= 2<sup>8*n</sup> - 1</code>
  * The integer range for `isize` (`isize::MIN ..= isize::MAX`) is <code>-2<sup>8&#42;n-1</sup> ..= 2<sup>8*n-1</sup> - 1</code>

By default (i.e., in the absence of a `global` directive regarding `usize` or `isize`),
Verus assumes that the size is either 4 or 8, i.e., that the integer range is
either 32 bits or 64 bits.

### Example

```
global layout usize is size == 4;

fn test(x: usize) {
    // This passes because Verus assumes x is a 32-bit integer:
    assert(x <= 0xffffffff);
    assert(usize::BITS == 32);
}
```

# What Verus guarantees

When Verus successfully runs on your program without reporting an error, what does that tell you?
First, note that Verus only examines Rust code that the developer explicitly indicates
should be verified, either by wrapping it in the [`verus!` macro](verus_macro_intro.md),
or by adding the [`#[verus_spec]`](exec_attr.md) or [`#[verus_verify]`](exec_attr.md) attributes.  Verus does not
inspect and hence cannot provide any guarantees for code that hasn't opted into
verification.

For code that *has* opted into verification, a successful Verus verification promises:
1. The code is memory safe and free of [undefined behavior (UB)](https://doc.rust-lang.org/reference/behavior-considered-undefined.html).
2. The code is panic free, modulo resource exhaustion (see below).
3. The code is correct, in the sense that it meets its specification.

Note that the last guarantee is only as strong as the specification itself.  A weak spec may not provide
the guarantees you expect.  For example, given a function that returns an `Option<T>`, if the specification
only ensures interesting properties when the function returns `Some`, then the implementation might always
return `None`, satisfying the spec, but likely not satisfying the caller.

Equally important are the properties that Verus does not guarantee, even when it successfully verifies code:
1. Verus does not verify the performance of the code, so it can still be horribly slow.
2. Verus does not verify the absence of resource exhaustion,
   so your program might still run out of memory or stack space,
   but even then, Verus ensures exception safety: Verus verifies code 
   defensively against unwinding panics that might result from out-of-memory conditions 
   or from unverified code.
3. While Verus enforces termination of specification and proof code
   (since this is crucial for soundness), Verus does not verify
   that your executable code will terminate.  While Verus verifies 
   [decreases clauses](recursion.md#recursive-functions-decreases-fuel), 
   this only provides lightweight termination checking, not a guarantee of
   program termination.  

   Proving termination of Rust programs is quite challenging.
   Even single-threaded programs may not terminate if 
   they happen to a call into a Rust standard library
   function that never returns.  Single-threaded programs 
   can also encode recursion (e.g., [via `Rc` and interior mutability](https://stackoverflow.com/questions/78094196/how-to-implement-landins-knot-in-rust-with-closures)),
   without explicit recursive calls.
   Proving termination for concurrent programs is even more complex 
   and still requires significant research and development.
4. Verus is not (and cannot be) defensive against UB in unverified code.   

The guarantees Verus does provide are contingent on the following:
1. The invocation of Verus is trusted.  Verus supports flags like
   `--verify-function` and `--no-verify` that disable some or all verification
   checks during development.  Verification results should only be trusted when
   flags like these are not included in the invocation of Verus.  Verus's
   [no-cheating mode](tcb.md#no-cheating-mode) will report an error if these specific flags are provided,
   but even then, the invocation of Verus is still a trusted action.
2. Verus supports various ways to introduce [assumptions](tcb.md),
   since assumptions are often necessary in realistic verification projects.
   If these assumptions are wrong or violated, then that undermines the verification guarantees.
   To control for this, please see the discussion of Verus's [no-cheating mode](tcb.md#no-cheating-mode).
3. Verus's standard library, `vstd`, provides assumed specifications for various aspects of the Rust
   standard library.  At present, these specifications are intended for the version of Rust
   [pinned by the Verus toolchain](https://github.com/verus-lang/verus/blob/main/rust-toolchain.toml),
   so they may not be accurate for other versions of the Rust standard library.
4. As discussed later in this chapter, verified code that expects to be called
   from unverified code needs to [take additional precautions](call-from-unverified-code.md).
   Verus provides the (experimental) `-V check-api-safety` flag to help with this.
5. Rust proc-macros can make arbitrary changes to Rust source code before Verus sees the code,
   or they can change what code Verus sees during verification compared to what a normal Rust compile
   sees.  Verus does not prevent such shenanigans.
   The guarantees are about the program that Verus verifies and, with `--compile` (as in
   `cargo verus build`), the binary that Verus builds from it. A plain `cargo build` builds
   without Verus, where the cfgs that Verus sets (`verus_keep_ghost`, `verus_only`) are not set,
   so code under them differs and is outside the guarantees. Within Verus's runs, the cfg
   `verus_keep_ghost_body` is set when verifying and not when compiling; Verus warns about it in
   the crate's source and [no-cheating mode](tcb.md#no-cheating-mode) rejects it there, except
   on ghost fields of the attribute syntax.
6. Verus does not typically support unstable Rust features.  It attempts to reject uses of such
   features, but we cannot guarantee that we will catch them all.
7. The correctness of Verus, the solvers it depends on, and on Rust itself (including `rustc`,
   `cargo`, etc.).

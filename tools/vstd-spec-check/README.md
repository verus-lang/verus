# vstd-spec-check: checking vstd's std specifications with Verus SpecCheck

vstd's `assume_specification`s of the Rust standard library are trusted: Verus never checks
them against what std does, and a wrong one lets verified code prove false facts. This tool
runs [Verus SpecCheck](https://github.com/verus-lang/verus-spec-check) on them: for each
specification, SpecCheck generates a harness that calls the std function and checks the
specification's contract against what it returns, with proptest (random inputs) and with
[Kani](https://github.com/model-checking/kani) (all inputs).

It checks the vstd of this checkout, without changing it. `COVERAGE.md` lists every
specification and what was found, and why SpecCheck does not accept the ones it does not
check. The specifications that SpecCheck cannot check with Kani yet, and the regression
harnesses for fixed specification bugs, are in `tools/vstd-kani`.

## How it works

`vstd_spec_check.py` does the following, in `work/`:

1. **capture**: compiles each vstd module with `capture_macros` standing in for `verus!`, and
   prints it with `rustc -Zunpretty=expanded`. This expands vstd's `macro_rules!` macros (which
   generate most of the integer specifications) and leaves the tokens of each `verus!` block in
   a string constant.
2. **generate**: `extract` (which parses Verus syntax with this checkout's `verus_syn`) turns
   each `std_specs` module into a module of the crate `work/crate`. Each `assume_specification`
   with a contract gets its own submodule, with `#[vcheck(mode = "proptest", T = u8, ..)]`
   (type parameters are instantiated with `u8`, allocators with `Global`), and copies of the
   vstd spec functions it calls. The crate depends on this checkout's vstd, built with
   SpecCheck's `verus!` (its overlay of `verus_builtin_macros`). `sanity.rs` adds a few
   deliberately wrong specifications.
3. **prune**: compiles the crate and removes each specification that a compile error points
   into, recording the error (SpecCheck does not accept the specification), until the crate
   compiles.
4. **proptest**: runs the harnesses with `cargo nextest`, one process per harness.
5. **kani** (with `--kani`): switches the harnesses to `mode = "kani"` and runs
   `cargo kani` on each, with a time limit per harness (`--kani-timeout`, 120 s) and a memory
   limit per process (`--kani-mem`). Kani unrolls loops and recursion, so a specification over
   collections gets `collection_max = 2` (generated collections have at most 2 elements under
   Kani) and an unwinding bound above it, and one that calls a recursive spec function (with
   `decreases`) gets an unwinding bound above the width of its integers. Kani's unwinding
   assertions check that a bound suffices. These options need a verus-spec-check with
   `unwind` and `collection_max`; with an older one, the script leaves them out, and those
   harnesses time out.
6. **report**: writes `work/COVERAGE.md` (and, with `--write-coverage`, `COVERAGE.md`).

The run fails if a harness fails (a specification that disagrees with std, or a harness
problem) other than as `expected.tsv` says, or if SpecCheck does not refute each
specification of `sanity.rs`. Under Kani, some results mean that the specification is not
verified, not that it is wrong: a timeout; running out of memory; an intermediate value
beyond SpecCheck's fixed-width model of `int` under Kani; an unwinding bound that does not
suffice; a construct that Kani does not support; and a panic in std, which a specification
without `no_unwind` allows. `COVERAGE.md` explains each.

## Running

```
# the verus-spec-check revision of the nightly workflow (see below)
git init /tmp/sc && cd /tmp/sc
git fetch --depth 1 https://github.com/tautschnig/verus-spec-check.git <rev> && git checkout FETCH_HEAD
cd -

cargo install --locked cargo-nextest
python3 vstd_spec_check.py --spec-check /tmp/sc            # proptest only, a few minutes

cargo install --locked kani-verifier --version 0.68.0 && cargo kani setup
python3 vstd_spec_check.py --spec-check /tmp/sc --kani     # about an hour with --jobs 6
```

The verus-spec-check checkout must be built on the `verus_builtin_macros` and `verus_builtin`
of this checkout's vstd, since its `verus!` is an overlay of `verus_builtin_macros`; the
script checks this. Its vstd is replaced by this checkout's, which may be newer: Verus
publishes vstd more often than the macros. The nightly workflow names the revision it uses:
for now, the head of the branch `kani-bounds-and-wide-int` of
https://github.com/tautschnig/verus-spec-check, since no release has the Kani options and
the `int` model that the Kani step relies on. A release of verus-spec-check is a tag
`verus-YYYY-MM-DD`; `source/vstd_ext/Cargo.toml` shows the macro versions it is built on.

The script sets `RUSTC_BOOTSTRAP=1`, since the specified std functions and vstd's
specifications use unstable features. The nightly workflow
`.github/workflows/nightly-vstd-spec-check.yml` runs it with `--kani`.

To check a single generated specification by hand, run `cargo test` or
`cargo kani --tests --harness <name>` in `work/crate` (after a run).

## Limits

- About a third of the specifications have no contract of their own: they claim nothing (many
  atomic operations), or their meaning comes from a trait specification
  (`external_trait_specification`: comparisons, conversions, ...), which SpecCheck does not
  support yet.
- Of those with a contract, SpecCheck does not accept the ones that call vstd spec functions
  it cannot execute (uninterpreted ones, such as the well-formedness of `HashMap`, or ones over
  `int`), or that take types it cannot generate (atomics, closures, references to some std
  types); see "Why SpecCheck does not accept a specification" in `COVERAGE.md`.
- Under Kani, collections have at most 2 elements; some harnesses over collections need
  more memory or time than the limits, or reach constructs that Kani does not support (such
  as the allocation-error handler). Most divisions and remainders of 16-bit and wider
  integers time out, and so do the multiplications of signed 64-bit and of 128-bit integers.
  verus-spec-check releases up to verus-2026-11-22 model `int` as `i128` under Kani, which
  128-bit arithmetic and 64-bit multiplication exceed.
- Each type parameter is instantiated with `u8` only.

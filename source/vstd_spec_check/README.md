# Testing `vstd` with Verus SpecCheck

[Verus SpecCheck](https://github.com/verus-lang/verus-spec-check) turns Verus contracts into
 executable tests. vstd can carry its labels directly in its source:

```rust
verus! {

#[vcheck]
#[verifier::external_body]
pub exec fn u16_from_le_bytes(s: &[u8]) -> (x: u16)
    requires s@.len() == 2,
    ensures x == spec_u16_from_le_bytes(s@),
{ ... }

#[vcheck(T = u32)]
#[verifier::external_body]
pub exec fn slice_to_vec<T: Copy>(slice: &[T]) -> (out: alloc::vec::Vec<T>)
    ensures out@ == slice@,
{ ... }

}
```

The labels are `#[vcheck]`, `#[vcheck_provide]`, `#[vcheck_axiom]`, `#[vcheck_view]`,
`#[vcheck_cov_mutate]`, `#[vcheck_cov_fuzz]`, `#[vcheck] assert(...)` and
`external_vcheck_provide! { ... }`, as described in the
[Verus SpecCheck usage guide](https://github.com/verus-lang/verus-spec-check/blob/main/USAGE.md).
Labels must be inside `verus!`.

## Running the tests

From the repository root:

```sh
cargo test --manifest-path source/vstd_spec_check/Cargo.toml --workspace
```

or from `source/vstd_spec_check`, `cargo test --workspace`. This runs the harnesses generated
from vstd's labels and the unit tests of the `vstd_spec_check` bridge crate. The usual vcheck
knobs apply (`PROPTEST_CASES=10000`, `VERUS_SPEC_CHECK_PRINT_EXPANSION=1`, ...).

This directory is a separate cargo workspace, not part of the Verus one:

- `bridge/`: the `vstd_spec_check` proc-macro crate (see below)
- `test/`: compiles vstd's own sources (`source/vstd/vstd.rs`) as its library, with the
  `spec-check` feature and verus-spec-check. Its build script sets `VSTD_KIND=IsVstd`, since
  `verus_builtin_macros` otherwise recognizes vstd by its package name.

vstd's own manifest (`source/vstd/Cargo.toml`) has no `spec-check` feature and no
verus-spec-check dependencies. Cargo resolves a package's dev-dependencies for every command
(`cargo build` and `cargo verus build` included), so keeping the git dependencies here means
normal vstd builds never fetch verus-spec-check, and a version mismatch with verus-spec-check
can only break this workspace. Without the feature, `verus!` strips the labels, so verification
is unchanged.

## `verus_spec_check_vstd_ext`

The generated harnesses refer to `verus_spec_check_vstd_ext`, which re-exports the *published*
vstd's `contrib::exec_spec`. Those types and traits are distinct from this vstd's, so
`vstd_spec_check` points most of those paths at `vstd::contrib::spec_check`
(`source/vstd/contrib/spec_check.rs`), which re-exports this vstd's `contrib::exec_spec` instead.

The exception is the tracked-permission support (`resource` and `exec_mem_contents_from_option`),
which comes from the real crate, a dependency of `test/`. It lets fns taking
`Tracked<&PointsTo<V>>` or `Tracked<&mut PointsTo<V>>` next to their pointer be labeled, like
`raw_ptr::ptr_mut_write`, `ptr_mut_read` and `ptr_ref`. Its guards are generic over the pointer
and are handed this vstd's constructors, so the only published-vstd value in those harnesses is
the sampled `ExecMemContents<V>`. `V` must implement the published vstd's `DeepView`, as
primitives and std types do.

Depending on that crate means the tests also build the published vstd the tag pins, with its
`verus_builtin` and `verus_builtin_macros`. Those bring a second `verus_prettyplease`, which
sets `links`, so `Cargo.toml` here patches it, and the `verus_syn` it's built on, to the
in-tree copies. That only works while the in-tree copies have the exact versions the published
crates pin. Otherwise this workspace doesn't resolve (vstd itself is unaffected).

## Path rewriting

The engine writes `::verus_spec_check_vstd_ext::...` and
`::verus_spec_check::verus_spec_check_{un,}verified!`, the paths a standalone verus-spec-check
project uses. `bridge/` rewrites them to `crate::contrib::spec_check::...` wherever they occur,
whatever token precedes them (`->`, `=>`, `>`, `ensures`, ...). Both are crate names, so they
can only start a path.

## Updating verus-spec-check

The release is set once, in `[workspace.dependencies]` in `Cargo.toml` here: the `tag` of the
three verus-spec-check crates, and `verus_syn`, which must be the version that tag pins in its
own `[workspace.dependencies]`. `bump.sh` maintains both:

```sh
source/vstd_spec_check/bump.sh          # newest release that resolves against this repository
source/vstd_spec_check/bump.sh TAG      # a specific release
source/vstd_spec_check/bump.sh --check  # does the current release still resolve?
```

A release resolves when its published `verus_builtin_macros` uses the same `verus_prettyplease`
as `dependencies/` here (see above). Verus bumps those versions when it publishes crates, and
verus-spec-check follows with a matching release within days, so the pinned release can fall
behind for a while. `bump.sh` only moves to a release that resolves.

## CI

`.github/workflows/vstd-spec-check.yml`:

- PRs and the merge queue run the tests against the pinned release. If that release no longer
  resolves (`bump.sh --check` exits 3), the job warns and passes rather than blocking.
- Nightly runs do the same with `PROPTEST_CASES=10000`.
- A weekly job (Wednesdays, after verus-spec-check's Monday/Tuesday release, or manually with
  the `bump` input) runs `bump.sh`, runs the tests, and opens a PR. It isn't auto-merged.

## Known gaps

- The engine only pairs a permission with a pointer *parameter*, and rejects owned
  `Tracked<PointsTo<V>>` permissions, so `PPtr`'s methods (pointer as `self`) and
  `free` / `into_inner` can't be labeled yet.
- Labels in `verus_impl!` / `verus_trait_impl!` are stripped, not tested (the engine has no
  pass for bare impl item lists)
- verus-spec-check can't yet generate a harness for some contract shapes, e.g. a returned
  slice reference compared against a subrange (`slice_subrange`).

# spec_infer

Infers specifications for the loop-free exec functions of a Verus file and writes them into
the source, callees first.

```
spec_infer --verus <path to verus> <file.rs> [-- <extra verus arguments>]
```

The file (and the files of its modules) is edited **in place**. A JSON report of what was done
to each function is printed to standard output.

## How it works

The tool repeatedly runs Verus with the `spec-infer` observer (`-V observer=spec-infer`), which
reports an inferred `requires`, `ensures` and `returns` for each function that has no
specification. In each round the tool writes the clauses of every function whose callees are
all specified. That makes those functions' callers ready for the next round. It stops when no
function is ready.

Each run of Verus also verifies the file, which checks the specifications written in the
previous round.

## JSON Report

Each function is reported with its `name` and `file` as fields. If a specification was applied, then `requires`, `ensures`, and `returns` fields are present. 

Each function also has a `status`, and optionally `round`, `check`, `errors`, `reason` and `blocked_on` fields. Here are the different cases for `status`:
- `applied`: the inferred specification was written. 
  `round` contains the round at which the spec was applied, 
  and `check` is either `verified` or `failed` (in the latter case, with Verus's `errors`). 
  A `failed` specification is left in the source file.
- `already_specified`: the function already had a specification before the tool was run and was left alone.
- `unsupported`: the tool cannot analyze the function for the reason specified in `reason`.
- `blocked`: a callee (listed in `blocked_on`) has no specification and the tool cannot apply one, so no specification was applied to this function.

A specification that stops Verus before it verifies anything (for example a quantifier that
Verus cannot choose a trigger for) is reported as `failed`, and its callers are `blocked`.

## Tests

The tests need a built Verus (`vargo build --release`). Run them with plain `cargo test` from
this directory, in a shell where `tools/activate` has not been sourced.

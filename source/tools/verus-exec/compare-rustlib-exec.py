#!/usr/bin/env python3
"""Compare the executable source in two rustlib library trees."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


SOURCE_DIRS = (Path("core/src"), Path("alloc/src"))


def raise_walk_error(error):
    raise error


def rust_sources(root):
    for source_dir in SOURCE_DIRS:
        for directory, dirs, files in os.walk(
            root / source_dir, onerror=raise_walk_error
        ):
            directory = Path(directory)
            dirs.sort()
            for name in dirs:
                if (directory / name).is_symlink():
                    raise ValueError(f"symlinked source directory: {directory / name}")
            for name in sorted(files):
                if name.endswith(".rs"):
                    source = directory / name
                    if source.is_symlink() or not source.is_file():
                        raise ValueError(f"expected a regular Rust source file: {source}")
                    yield source


def compare(args):
    inputs = {
        "before": args.before.resolve(strict=True),
        "after": args.after.resolve(strict=True),
    }
    output = args.output.resolve()
    for root in inputs.values():
        if output.is_relative_to(root):
            raise ValueError(f"output must be outside the input tree: {root}")
        for subdir in SOURCE_DIRS:
            if (root / subdir).resolve(strict=True) != root / subdir:
                raise ValueError(f"symlinked source directory: {root / subdir}")
            if not (root / subdir / "lib.rs").is_file():
                raise ValueError(f"missing crate root: {root / subdir / 'lib.rs'}")

    extractor = args.extractor.resolve(strict=True)
    output.mkdir()
    failures = 0
    with (output / "extraction-errors.log").open("wb") as log:
        for label, root in inputs.items():
            count = 0
            for source in rust_sources(root):
                destination = output / label / source.relative_to(root)
                destination.parent.mkdir(parents=True, exist_ok=True)
                result = subprocess.run(
                    [extractor, source, "--output", destination],
                    capture_output=True,
                )
                if result.returncode:
                    failures += 1
                    path = f"{label}/{source.relative_to(root)}"
                    log.write(os.fsencode(f"{path} (status {result.returncode})\n"))
                    log.write(result.stderr)
                    log.write(b"\n")
                else:
                    count += 1
            print(f"{label}: extracted {count} Rust files")

    if failures:
        print(
            f"{failures} extraction failures. See {output / 'extraction-errors.log'}",
            file=sys.stderr,
        )
        return 2

    diff_file = output / "exec.diff"
    with diff_file.open("wb") as diff:
        result = subprocess.run(
            ["diff", "-ru", "before", "after"],
            cwd=output,
            stdout=diff,
        )
    if result.returncode == 0:
        print("Executable source snapshots match.")
    elif result.returncode == 1:
        print(f"Executable source snapshots differ. See {diff_file}")
    return result.returncode if result.returncode in (0, 1) else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path, help="baseline rustlib library tree")
    parser.add_argument("after", type=Path, help="candidate rustlib library tree")
    parser.add_argument("output", type=Path, help="new directory for snapshots and diff")
    parser.add_argument("--extractor", required=True, type=Path, help="path to verus-exec")
    try:
        return compare(parser.parse_args())
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())

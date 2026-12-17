#!/usr/bin/env python3
"""Compare the executable source in two rustlib library trees."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys


SOURCE_DIRS = (Path("core/src"), Path("alloc/src"))
BASELINE_HEADER = b"# rustlib executable snapshot baseline v1\n"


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


def snapshot_digest(root):
    digest = hashlib.sha256()
    # Include both the relative path and the contents of every snapshot file.
    for source in rust_sources(root):
        digest.update(os.fsencode(source.relative_to(root).as_posix()))
        digest.update(b"\0")
        digest.update(hashlib.sha256(source.read_bytes()).digest())
    return digest.hexdigest()


def read_baseline(path):
    with path.open("rb") as baseline:
        header = baseline.readline()
        fingerprints = re.fullmatch(
            rb"# before ([0-9a-f]{64})\n# after ([0-9a-f]{64})\n",
            baseline.readline() + baseline.readline(),
        )
    if header != BASELINE_HEADER or fingerprints is None:
        raise ValueError(f"invalid executable snapshot baseline: {path}")
    return tuple(value.decode("ascii") for value in fingerprints.groups())


def compare(args):
    inputs = {
        "before": args.before.resolve(strict=True),
        "after": args.after.resolve(strict=True),
    }
    output = args.output.resolve()
    accepted = read_baseline(args.check_baseline) if args.check_baseline else None
    save_path = args.save_baseline.resolve() if args.save_baseline else None
    for root in inputs.values():
        if output.is_relative_to(root):
            raise ValueError(f"output must be outside the input tree: {root}")
        if save_path and save_path.is_relative_to(root):
            raise ValueError(f"baseline file must be outside the input tree: {root}")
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
    if result.returncode not in (0, 1):
        return 2

    if save_path or accepted:
        before_digest = snapshot_digest(output / "before")
        after_digest = snapshot_digest(output / "after")
        if save_path:
            header = f"# before {before_digest}\n# after {after_digest}\n".encode("ascii")
            report = diff_file.read_bytes()
            with save_path.open("xb") as baseline:
                baseline.write(BASELINE_HEADER + header + report)
            print(f"Saved executable snapshot baseline to {save_path}")
            return 0
        if before_digest != accepted[0]:
            raise ValueError(f"before snapshot differs from {args.check_baseline}")
        if after_digest == accepted[1]:
            print(f"Executable source matches the accepted snapshot in {args.check_baseline}")
            return 0
        print(f"Executable source has changed since {args.check_baseline}. See {diff_file}")
        return 1

    if result.returncode == 0:
        print("Executable source snapshots match.")
    else:
        print(f"Executable source snapshots differ. See {diff_file}")
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path, help="baseline rustlib library tree")
    parser.add_argument("after", type=Path, help="candidate rustlib library tree")
    parser.add_argument("output", type=Path, help="new directory for snapshots and diff")
    parser.add_argument("--extractor", required=True, type=Path, help="path to verus-exec")
    baseline = parser.add_mutually_exclusive_group()
    baseline.add_argument(
        "--save-baseline", type=Path, metavar="FILE", help="save the current diff as a new baseline"
    )
    baseline.add_argument(
        "--check-baseline", type=Path, metavar="FILE", help="check for changes since a saved baseline"
    )
    try:
        return compare(parser.parse_args())
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Check vstd's specifications of the Rust standard library with Verus SpecCheck.

    python3 vstd_spec_check.py --spec-check DIR [--work DIR] [--kani] [--jobs N]
                               [--kani-timeout SECONDS] [--write-coverage]

DIR is a checkout of https://github.com/verus-lang/verus-spec-check built on the same
`verus_builtin_macros` and `verus_builtin` as this checkout's vstd. The steps (see README.md):

1. capture: compile each vstd module with `capture_macros` as `verus!` and print it with
   `rustc -Zunpretty=expanded`, which expands vstd's `macro_rules!` macros and leaves the
   tokens of each `verus!` block in a string constant;
2. generate: `extract` turns each `std_specs` module into a module of the crate WORK/crate,
   with one submodule per `assume_specification`, marked `#[vcheck]`;
3. prune: compile the crate, and remove each specification module that a compile error points
   into (SpecCheck does not accept it), until the crate compiles;
4. proptest: run the harnesses (`cargo nextest`, one process per harness);
5. kani (with --kani): switch the harnesses to `mode = "kani"` and run `cargo kani`;
6. report: write WORK/COVERAGE.md (and, with --write-coverage, ./COVERAGE.md).

Fails if a harness fails other than as `expected.tsv` says, or if a deliberately wrong
specification of `sanity.rs` is not refuted.
"""
import argparse
import collections
import concurrent.futures
import datetime
import json
import os
import re
import resource
import shutil
import subprocess
import sys

TOOL = os.path.dirname(os.path.abspath(__file__))
VERUS = os.path.dirname(os.path.dirname(TOOL))
SOURCE = os.path.join(VERUS, 'source')
VSTD = os.path.join(SOURCE, 'vstd')
DEPS = os.path.join(VERUS, 'dependencies')
CRATE = 'vstd_spec_check'
# std_specs modules whose names clash with crates
RENAMED = {'core': 'core_', 'alloc': 'alloc_', 'std': 'std_'}
# the unstable features of std that the specified functions need, besides vstd's own
EXTRA_FEATURES = {'allocator_api', 'btree_cursors', 'try_trait_v2', 'core_intrinsics'}
# features that vstd enables but that only Verus's build of std has
NO_FEATURES = {'allocator_ext'}


def log(msg):
    print(msg, flush=True)


def run(cmd, cwd, out=None, env=None, timeout=None, mem_kib=None):
    """Runs `cmd`; returns (exit code, stdout+stderr), writing stdout to `out` if given"""
    e = dict(os.environ, RUSTC_BOOTSTRAP='1')
    if env:
        e.update(env)

    def limit():
        if mem_kib:
            resource.setrlimit(resource.RLIMIT_AS, (mem_kib * 1024, mem_kib * 1024))

    try:
        if out:
            with open(out, 'w') as f:
                p = subprocess.run(cmd, cwd=cwd, env=e, stdout=f, stderr=subprocess.PIPE,
                                   text=True, timeout=timeout, preexec_fn=limit)
            return p.returncode, p.stderr
        p = subprocess.run(cmd, cwd=cwd, env=e, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, timeout=timeout,
                           preexec_fn=limit)
        return p.returncode, p.stdout
    except subprocess.TimeoutExpired:
        return 124, f'timed out after {timeout}s: {" ".join(cmd)}'


def vstd_version():
    for line in open(os.path.join(VSTD, 'Cargo.toml')):
        if line.startswith('version'):
            return line.split('"')[1]
    sys.exit('cannot read the version of vstd')


def pinned(manifest, crate):
    """The exact version `=V` of `crate` that `manifest` depends on"""
    m = re.search(r'^%s = (?:\{ version = )?"=([^"]+)"' % re.escape(crate),
                  open(manifest).read(), re.M)
    return m.group(1) if m else None


def spec_check_vstd(spec_check):
    """The vstd version that the verus-spec-check checkout depends on. Its `verus!` (an overlay
    of `verus_builtin_macros`) must be that of this checkout's vstd; its vstd is replaced by
    this checkout's, whose version may be newer, since Verus publishes vstd more often than
    the macros."""
    ext = os.path.join(spec_check, 'source', 'vstd_ext', 'Cargo.toml')
    for c in ('verus_builtin_macros', 'verus_builtin'):
        ours, theirs = pinned(os.path.join(VSTD, 'Cargo.toml'), c), pinned(ext, c)
        if ours != theirs:
            sys.exit(f'{spec_check} is built on {c} {theirs}, but this vstd on {ours}; check out '
                     f'a verus-spec-check revision built on {c} {ours} (see README.md)')
    return pinned(ext, 'vstd')


# --------------------------------------------------------------------------------------------
# 1. capture


def capture_all(work):
    """Captures every vstd module; returns {path relative to vstd: captured file}"""
    harness = os.path.join(work, 'capture')
    os.makedirs(os.path.join(harness, 'src'), exist_ok=True)
    with open(os.path.join(harness, 'Cargo.toml'), 'w') as f:
        f.write('[package]\nname = "capture"\nversion = "0.0.0"\nedition = "2021"\n'
                '[dependencies]\ncapture_macros = { path = "%s" }\n[workspace]\n'
                % os.path.join(TOOL, 'capture_macros'))
    out_dir = os.path.join(work, 'captured')
    os.makedirs(out_dir, exist_ok=True)
    captured = {}
    for d, _, files in sorted(os.walk(VSTD)):
        for fn in sorted(files):
            if not fn.endswith('.rs'):
                continue
            path = os.path.join(d, fn)
            rel = os.path.relpath(path, VSTD)
            # the module at its depth in vstd, so that its `super::..::prelude` resolves
            parents = rel.split('/')[:-1]
            with open(os.path.join(harness, 'src', 'lib.rs'), 'w') as f:
                f.write('#![allow(unused)]\npub mod prelude {\n    pub use capture_macros::verus;\n}\n')
                for p in parents:
                    f.write('pub mod %s {\n' % p)
                f.write('#[path = "%s"]\npub mod __captured;\n' % path)
                f.write('}\n' * len(parents))
            out = os.path.join(out_dir, rel.replace('/', '__'))
            # name resolution errors are expected (the rest of vstd is missing); the expanded
            # output is printed anyway
            run(['cargo', 'rustc', '--lib', '-q', '--', '-Zunpretty=expanded'], harness, out)
            captured[rel] = out
    return captured


# --------------------------------------------------------------------------------------------
# 2. generate


def build_extractor(work):
    target = os.path.join(work, 'extract-target')
    rc, out = run(['cargo', 'build', '--release', '-q', '--target-dir', target],
                  os.path.join(TOOL, 'extract'))
    if rc != 0:
        sys.exit('cannot build the extractor:\n' + out)
    return os.path.join(target, 'release', 'vstd_spec_extract')


def write_crate_files(crate, spec_check, mods):
    # vstd from this checkout, but with the macros of SpecCheck's overlay of
    # verus_builtin_macros (patched in below), and with the version that SpecCheck depends on,
    # so that the patch applies to SpecCheck's dependency on vstd too
    version = spec_check_vstd(spec_check)
    shim = os.path.join(crate, 'vstd-shim')
    os.makedirs(shim, exist_ok=True)
    s = open(os.path.join(VSTD, 'Cargo.toml')).read()
    s = re.sub(r'^version = "[^"]*"', f'version = "{version}"', s, count=1, flags=re.M)
    s = s.replace('path = "vstd.rs"', 'path = "%s"' % os.path.join(VSTD, 'vstd.rs'))
    s = re.sub(r'(verus_builtin_macros = \{ version = "=[^"]*"), path = "[^"]*" \}', r'\1 }', s)
    s = s.replace('path = "../', 'path = "%s/' % SOURCE)
    s = re.sub(r'readme = "[^"]*"\n', '', s)
    open(os.path.join(shim, 'Cargo.toml'), 'w').write(s)
    sc = os.path.abspath(spec_check)
    with open(os.path.join(crate, 'Cargo.toml'), 'w') as f:
        f.write(f'''# generated by vstd_spec_check.py
[package]
name = "{CRATE}"
version = "0.0.0"
edition = "2021"
publish = false

[lib]
path = "src/lib.rs"

[features]
default = ["std", "alloc"]
std = ["alloc"]
alloc = []

[dependencies]
vstd = "={version}"
verus_spec_check = {{ path = "{sc}/source/verus_spec_check" }}
verus_spec_check_vstd_ext = {{ path = "{sc}/source/vstd_ext" }}

[patch.crates-io]
vstd = {{ path = "vstd-shim" }}
verus_builtin_macros = {{ path = "{sc}/source/builtin_macros_overlay" }}
verus_syn = {{ path = "{DEPS}/syn" }}
verus_prettyplease = {{ path = "{DEPS}/prettyplease" }}

[workspace]
exclude = ["vstd-shim"]

[lints.rust]
unused_features = "allow"
unexpected_cfgs = "allow"
''')
    lock = os.path.join(sc, 'examples', 'readme', 'Cargo.lock')
    if os.path.exists(lock) and not os.path.exists(os.path.join(crate, 'Cargo.lock')):
        # start from the versions SpecCheck's examples are tested with
        shutil.copy(lock, os.path.join(crate, 'Cargo.lock'))
    feats = set(re.findall(r'feature\(([a-z_0-9]+)\)', open(os.path.join(VSTD, 'vstd.rs')).read()))
    feats = (feats | EXTRA_FEATURES) - NO_FEATURES
    with open(os.path.join(crate, 'src', 'lib.rs'), 'w') as f:
        f.write('// generated by vstd_spec_check.py\n')
        f.write('#![allow(unused, internal_features)]\n')
        f.write('#![feature(%s)]\n' % ', '.join(sorted(feats)))
        f.write('extern crate alloc;\n\n')
        for m in mods:
            f.write(f'pub mod {m};\n')


def generate(work, spec_check, captured):
    crate = os.path.join(work, 'crate')
    if os.path.exists(crate):
        shutil.rmtree(os.path.join(crate, 'src'), ignore_errors=True)
        shutil.rmtree(os.path.join(crate, 'report'), ignore_errors=True)
    os.makedirs(os.path.join(crate, 'src'))
    os.makedirs(os.path.join(crate, 'report'))
    extract = build_extractor(work)
    specs = sorted(r for r in captured if r.startswith('std_specs/') and r != 'std_specs/mod.rs')
    mods = []
    for rel in specs:
        name = rel[len('std_specs/'):-3]
        mod = RENAMED.get(name, name)
        helpers = [c for r, c in sorted(captured.items()) if r != rel]
        target = os.path.join(crate, 'src', mod + '.rs')
        rc, err = run([extract, captured[rel], 'proptest', 'u8'] + helpers, TOOL, target)
        if rc != 0:
            sys.exit(f'extraction of {rel} failed:\n{err}')
        open(os.path.join(crate, 'report', mod + '.tsv'), 'w').write(err)
        if 'assume_specification' in open(target).read():
            mods.append(mod)
        else:
            os.remove(target)
    shutil.copy(os.path.join(TOOL, 'sanity.rs'), os.path.join(crate, 'src', 'sanity.rs'))
    mods.append('sanity')
    write_crate_files(crate, spec_check, mods)
    return crate


# --------------------------------------------------------------------------------------------
# 3. prune

LOC = re.compile(r'^(src/[A-Za-z0-9_]+\.rs):(\d+):\d+: (error[^:]*): (.*)$')
MOD_START = re.compile(r'^mod __s(\d+) \{$')


def module_range(lines, line):
    """(index, first line, last line) of the module `__s<i>` containing 0-based `line`"""
    for n in range(line, -1, -1):
        m = MOD_START.match(lines[n])
        if m:
            for k in range(n + 1, len(lines)):
                if lines[k] == '}' and lines[k - 1] == '} // verus!':
                    return int(m.group(1)), n, k
            return None
    return None


def errors(out):
    """(file, 0-based line, kind, message) of each error, in rustc's short or human format"""
    lines = out.splitlines()
    for n, l in enumerate(lines):
        m = LOC.match(l)
        if m:
            yield m.group(1), int(m.group(2)) - 1, m.group(3), m.group(4)
            continue
        m = re.match(r'^(error(?:\[E\d+\])?): (.*)$', l)
        if m and n + 1 < len(lines):
            at = re.match(r'^\s*--> (src/[A-Za-z0-9_]+\.rs):(\d+):\d+', lines[n + 1])
            if at:
                yield at.group(1), int(at.group(2)) - 1, m.group(1), m.group(2)


def prune(crate, cmd, tag, rounds=40, env=None):
    """Removes what `cmd` (a compilation of the crate) reports errors in; returns the removed
    (module, index, name, message), also appended to report/pruned.tsv with `tag`"""
    pruned = []
    for r in range(rounds):
        rc, out = run(cmd, crate, env=env)
        if rc == 0:
            log(f'prune ({tag}): the crate compiles after {r} round(s)')
            break
        failing = collections.defaultdict(dict)  # file -> {index or ('use', line): message}
        stray = []
        for f, line, kind, msg in errors(out):
            if f == 'src/sanity.rs':
                sys.exit('sanity.rs does not compile:\n' + out[-4000:])
            lines = open(os.path.join(crate, f)).read().split('\n')
            rng = module_range(lines, line)
            if rng:
                failing[f].setdefault(rng[0], f'{kind}: {msg}')
            elif re.match(r'^(pub )?use ', lines[line]):
                failing[f].setdefault(('use', line), f'{kind}: {msg}')
            else:
                stray.append(f'{f}:{line + 1}: {kind}: {msg}')
        if not failing:
            sys.exit('prune: compile errors outside the specification modules:\n'
                     + '\n'.join(stray[:40] or out.splitlines()[-40:]))
        for f, mods in failing.items():
            path = os.path.join(crate, f)
            lines = open(path).read().split('\n')
            mod = os.path.basename(f)[:-3]
            for key, msg in mods.items():
                if isinstance(key, tuple):
                    pruned.append((mod, 'use', lines[key[1]], msg, tag))
                    lines[key[1]] = '// removed: ' + lines[key[1]]
            for idx in sorted((k for k in mods if not isinstance(k, tuple)), reverse=True):
                n = lines.index(f'mod __s{idx} {{')
                _, start, end = module_range(lines, n)
                doc = start - 1 if lines[start - 1].startswith('/// ') else start
                name = lines[start - 1][4:] if doc < start else '?'
                pruned.append((mod, idx, name, mods[idx], tag))
                lines[doc:end + 1] = [f'// {name}', f'// __s{idx}: not accepted: {mods[idx][:200]}']
            open(path, 'w').write('\n'.join(lines))
        log(f'prune ({tag}): round {r}: removed {sum(len(m) for m in failing.values())}')
    else:
        sys.exit(f'prune ({tag}): the crate still does not compile')
    with open(os.path.join(crate, 'report', 'pruned.tsv'), 'a') as f:
        for p in pruned:
            f.write('\t'.join(str(x).replace('\t', ' ') for x in p) + '\n')
    return pruned


# --------------------------------------------------------------------------------------------
# 4. proptest, 5. kani

HARNESS = re.compile(r'^([A-Za-z0-9_]+)::(?:__s(\d+)::)?__verus_spec_check_\d+::vcheck_(\w+)$')
# under Kani, the collections that the harnesses generate have at most this many elements
KANI_COLLECTION_MAX = 2
COLLECTION = re.compile(r'\b(Vec|VecDeque|HashMap|HashSet|BTreeMap|BTreeSet|String|str)\b|\[ *T *\]')
INT_WIDTH = re.compile(r'\b[ui](8|16|32|64|128|size)\b')
# the statuses of a harness that Kani did not verify, without refuting the specification
NOT_VERIFIED = ('timeout', 'out of memory', 'solver error', 'int model range', 'unwinding bound',
                'may panic', 'unsupported by Kani', 'Kani error')


def harness_key(hid):
    """(module, spec index or None, harness name) of a harness id"""
    m = HARNESS.match(hid)
    return (m.group(1), int(m.group(2)) if m.group(2) else None, m.group(3)) if m else (hid, None, hid)


def proptest(crate, jobs):
    rc, out = run(['cargo', 'nextest', 'run', '--lib', '--no-fail-fast', '-j', str(jobs),
                   '--status-level', 'all', '--final-status-level', 'none'], crate,
                  timeout=3600)
    if 'no such command' in out or 'no such subcommand' in out:
        sys.exit('cargo-nextest is needed: cargo install cargo-nextest --locked')
    open(os.path.join(crate, 'report', 'proptest.log'), 'w').write(out)
    return parse_proptest(out)


def parse_proptest(out):
    results = {}
    for l in out.splitlines():
        m = re.match(r'^\s+(PASS|FAIL|SIGABRT|SIGSEGV|SIGKILL|SIGBUS|TIMEOUT|ABORT|LEAK\S*)'
                     r'\s+\[[^\]]*\]\s+(?:\([^)]*\)\s+)?' + CRATE + r' (\S+)', l)
        if m:
            results[m.group(2)] = 'passed' if m.group(1) in ('PASS', 'LEAK') else m.group(1).lower()
    if not results:
        sys.exit('proptest: no results:\n' + out[-4000:])
    return results


def spec_modules(crate):
    """{(module, index): text} of the specification modules `__s<i>` of the crate"""
    out = {}
    for fn in sorted(os.listdir(os.path.join(crate, 'src'))):
        lines = open(os.path.join(crate, 'src', fn)).read().split('\n')
        for n, l in enumerate(lines):
            if MOD_START.match(l):
                rng = module_range(lines, n)
                if rng:
                    out[(fn[:-3], rng[0])] = '\n'.join(lines[rng[1]:rng[2] + 1])
    return out


def kani_options(text):
    """The Kani options for the specification module `text`: Kani unrolls loops and recursion,
    so a specification over collections gets a bound on their length and an unwinding bound
    above it, and one with a recursive spec function (with `decreases`) over integers an
    unwinding bound above their width. Kani's unwinding assertions check that the bound
    suffices."""
    spec = next((l for l in text.split('\n') if 'assume_specification' in l), '')
    opts = []
    unwind = 0
    if COLLECTION.search(spec):
        opts.append(f'collection_max = {KANI_COLLECTION_MAX}')
        # enough for comparing the concatenation of two collections (`memcmp`)
        unwind = 2 * KANI_COLLECTION_MAX + 2
    if re.search(r'\bdecreases\b', text):
        widths = [64 if w == 'size' else int(w) for w in INT_WIDTH.findall(text)]
        unwind = max(unwind, max(widths, default=KANI_COLLECTION_MAX) + 2)
    if unwind:
        opts.insert(0, f'unwind = {unwind}')
    return opts


def kani_options_supported(spec_check):
    config = os.path.join(spec_check, 'source', 'attr', 'src', 'config.rs')
    return 'collection_max' in open(config).read()


def kani(crate, spec_check, jobs, timeout, mem_kib, skip_modules):
    # the same harnesses, for Kani
    supported = kani_options_supported(spec_check)
    if not supported:
        log(f'kani: {spec_check} has no `unwind` and `collection_max` options; recursive '
            'specifications and ones over collections will time out')
    for fn in os.listdir(os.path.join(crate, 'src')):
        path = os.path.join(crate, 'src', fn)
        lines = open(path).read().split('\n')
        for n, l in enumerate(lines):
            if not l.startswith('#[vcheck(mode = "proptest"'):
                continue
            opts = []
            if supported:
                for k in range(n, -1, -1):
                    if MOD_START.match(lines[k]):
                        _, start, end = module_range(lines, k)
                        opts = kani_options('\n'.join(lines[start:end + 1]))
                        break
            lines[n] = l.replace('#[vcheck(mode = "proptest"',
                                 ', '.join(['#[vcheck(mode = "kani"'] + opts))
        open(path, 'w').write('\n'.join(lines))
    lib = os.path.join(crate, 'src', 'lib.rs')
    s = open(lib).read()
    for m in skip_modules:
        s = s.replace(f'pub mod {m};\n', f'// pub mod {m}; (not checked with Kani)\n')
    open(lib, 'w').write(s)
    # Kani compiles with its own nightly toolchain, whose std may lack what the other has
    pruned = prune(crate, ['cargo', 'kani', '--tests', '--only-codegen'], 'kani')
    rc, out = run(['cargo', 'kani', '--tests', 'list', '--format', 'json'], crate)
    listing = os.path.join(crate, 'kani-list.json')
    if rc != 0 or not os.path.exists(listing):
        sys.exit('kani: cannot list the harnesses:\n' + out[-4000:])
    harnesses = sorted(h for hs in json.load(open(listing))['standard-harnesses'].values()
                       for h in hs)
    # one process per harness: when CBMC runs out of memory, Kani 0.68 can crash, losing the
    # results of a run of all harnesses
    out_dir = os.path.join(crate, 'report', 'kani')
    shutil.rmtree(out_dir, ignore_errors=True)
    os.makedirs(out_dir)

    def check(i_h):
        i, h = i_h
        js = os.path.join(out_dir, f'{i}.json')
        rc, out = run(['cargo', 'kani', '--tests', '-Z', 'unstable-options', '--exact',
                       '--harness', h, '--harness-timeout', f'{timeout}s', '--export-json', js,
                       '--output-format', 'terse'], crate, timeout=timeout + 600,
                      mem_kib=mem_kib)
        open(os.path.join(out_dir, f'{i}.log'), 'w').write(out)
        result = None
        if os.path.exists(js):
            d = json.load(open(js))
            rs = [r for r in d['verification_results']['results'] if r['harness_id'] == h]
            if rs:
                result = {'result': rs[0], 'details': [e for e in d.get('error_details', [])
                                                       if e['harness_id'] == h]}
        if result is None:
            # no result: Kani or CBMC failed
            why = ('out of memory' if 'Out of memory' in out or 'std::bad_alloc' in out
                   else 'timeout' if rc == 124 else 'Kani error')
            result = {'result': {'harness_id': h, 'status': 'Failure', 'checks': []},
                      'details': [], 'no_result': why}
        return result

    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(check, enumerate(harnesses)))
    js = os.path.join(crate, 'report', 'kani.json')
    json.dump({'harnesses': results}, open(js, 'w'), indent=1)
    return parse_kani(js, crate), pruned


def kani_failure(check, no_unwind):
    """Why a failed Kani check does not refute the specification, or None if it does"""
    desc = check.get('description', '')
    file = check.get('location', {}).get('file', '')
    if check.get('status') == 'Error':
        if check.get('category') == 'unsupported_construct':
            # a construct that Kani does not support is reachable
            return 'unsupported by Kani'
        # CBMC could not decide the check; it does this for the checks it has not decided yet
        # when it runs out of memory while solving
        return 'solver error'
    if 'unwinding assertion' in desc:
        # a loop or a recursion needs more iterations than the unwinding bound
        return 'unwinding bound'
    if 'spec_int_kani.rs' in file:
        # SpecCheck models `int` with a fixed width under Kani, and reports values beyond it
        return 'int model range'
    if not no_unwind and '/rustlib/src/rust/library/' in file:
        # a panic in std (Kani reports each panic as a failed check), which a specification
        # without `no_unwind` allows; the harness checks the contract where the call returns
        return 'may panic'
    return None


def parse_kani(js, crate):
    no_unwind = {k for k, t in spec_modules(crate).items()
                 if re.search(r'\bno_unwind\b', next(
                     (l for l in t.split('\n') if 'assume_specification' in l), ''))}
    results = {}
    for h in json.load(open(js))['harnesses']:
        r = h['result']
        hid = r['harness_id']
        if 'no_result' in h:
            results[hid] = h['no_result']
            continue
        if r['status'] == 'Success':
            results[hid] = 'verified'
            continue
        if any(e.get('exit_status') == 'timeout' for e in h['details']):
            results[hid] = 'timeout'
            continue
        mod, idx, _ = harness_key(hid)
        failed = [c for c in r.get('checks', []) if c.get('status') in ('Failure', 'Error')]
        if not failed:
            # CBMC stopped without a result: status 6 is how it reports running out of memory
            codes = {e.get('exit_status') for e in h['details']}
            results[hid] = 'out of memory' if 'exit_code_6' in codes else 'Kani error'
            continue
        why = [kani_failure(c, (mod, idx) in no_unwind) for c in failed]
        if failed and None not in why:
            why = set(why)
            if 'solver error' in why:
                # then the checks of unsupported constructs are undecided too
                why.discard('unsupported by Kani')
            results[hid] = ' + '.join(sorted(why))
        else:
            results[hid] = 'failed: ' + '; '.join(
                sorted({c.get('description', '?') for c, w in zip(failed, why) if w is None}))[:200]
    return results


def not_verified(status):
    """Whether `status` is that of a harness that Kani did not verify, without a refutation"""
    return all(s in NOT_VERIFIED for s in status.split(' + '))


# --------------------------------------------------------------------------------------------
# 6. report


def normalize(msg):
    msg = re.sub(r'^error(\[E\d+\])?: (verus_spec_check: )?', '', msg)
    msg = re.sub(r'`[^`]*`', '`..`', msg)
    msg = re.sub(r'(Supported:|Hint:).*', r'\1 ..', msg)
    return msg[:110]


def report(work, crate, spec_check, pruned, pt, kn, expected, kani_skipped):
    specs = collections.OrderedDict()  # (module, index or name) -> [name, status]
    no_contract = 0
    for fn in sorted(os.listdir(os.path.join(crate, 'report'))):
        if not fn.endswith('.tsv') or fn == 'pruned.tsv':
            continue
        mod = fn[:-4]
        for line in open(os.path.join(crate, 'report', fn)):
            parts = line.rstrip('\n').split('\t')
            if parts[0] == 'EMIT':
                specs[(mod, int(parts[1]))] = [parts[2], 'accepted']
            elif parts[0] == 'SKIP':
                specs[(mod, parts[2] + '#' + str(len(specs)))] = [parts[2], 'no contract']
                no_contract += 1
    by_spec = collections.defaultdict(dict)
    for mod, idx, name, msg, tag in pruned:
        if idx == 'use' or (mod, int(idx)) not in specs:
            continue
        if tag == 'kani':
            by_spec[(mod, int(idx))]['kani'] = 'does not compile with Kani: ' + msg
        else:
            specs[(mod, int(idx))][1] = 'not accepted: ' + msg
    unexpected = []
    sanity = collections.defaultdict(dict)
    for tier, results in (('proptest', pt), ('kani', kn)):
        for hid, st in results.items():
            mod, idx, h = harness_key(hid)
            key = f'{mod}::{h.removeprefix("__vcheck_assume_")}'
            if mod == 'sanity':
                sanity[key][tier] = st
                continue
            ok = st in ('passed', 'verified') or not_verified(st)
            if not ok:
                if st == 'fail':
                    st = 'failed'
                elif not st.startswith('failed'):
                    st = f'failed ({st})'
                if (tier, key) in expected:
                    st += ' (expected)'
                else:
                    unexpected.append(f'{tier}: {hid}: {st}')
            if idx is not None:
                by_spec[(mod, idx)][tier] = st
    for key, tiers in sanity.items():
        for tier, st in tiers.items():
            if st in ('passed', 'verified') or not_verified(st):
                unexpected.append(f'{tier}: {key}: a deliberately wrong specification was not refuted ({st})')
    if len(sanity) < 2 or any(len(t) < (2 if kn else 1) for t in sanity.values()):
        unexpected.append('the deliberately wrong specifications of sanity.rs did not all run')
    accepted = [k for k, v in specs.items() if v[1] == 'accepted']
    count = collections.Counter()
    for k in accepted:
        for tier in ('proptest', 'kani'):
            st = by_spec[k].get(tier, 'not run')
            if st.startswith('failed'):
                st = 'failed, as expected.tsv says' if st.endswith('(expected)') else 'failed'
            elif st.startswith('does not compile'):
                st = 'does not compile with Kani'
            count[(tier, st)] += 1
    reasons = collections.Counter(normalize(v[1][len('not accepted: '):])
                                  for v in specs.values() if v[1].startswith('not accepted'))
    def stdout(cmd, cwd):
        return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True).stdout.strip()

    sc_rev = stdout(['git', 'describe', '--tags', '--always'], spec_check)
    kv = stdout(['cargo', 'kani', '--version'], TOOL).split('\n')[0] if kn else ''
    out = []
    w = out.append
    w('# vstd specifications checked with Verus SpecCheck\n')
    w(f'Generated by `vstd_spec_check.py` on {datetime.date.today()}, for vstd {vstd_version()}, '
      f'with verus-spec-check {sc_rev}' + (f' and {kv}' if kn else '') + '.\n')
    w('| | specifications |\n|---|---:|')
    w(f'| `assume_specification`s in `std_specs` (after macro expansion) | {len(specs)} |')
    w(f'| without a contract of their own (they claim nothing, or a trait specification gives their meaning) | {no_contract} |')
    w(f'| with a contract | {len(specs) - no_contract} |')
    w(f'| accepted by SpecCheck | {len(accepted)} |')
    for (tier, st), n in sorted(count.items()):
        if st != 'not run':
            w(f'| {tier}: {st} | {n} |')
    w('')
    if kani_skipped:
        w('Not checked with Kani: ' + ', '.join(f'`{m}` ({r})' for m, r in kani_skipped.items()) + '.\n')
    w('Under Kani, these results mean "not verified", but not refuted either:\n')
    w('- `timeout`, `out of memory`: Kani did not finish within the limits of the run;')
    w('- `int model range`: SpecCheck models `int` with a fixed width under Kani, and an '
      'intermediate value exceeded it;')
    w('- `unwinding bound`: a loop or a recursion needed more iterations than the unwinding '
      'bound of the harness;')
    w('- `may panic`: std panicked, which a specification without `no_unwind` allows; the '
      'contract holds on the paths without a panic, but a panic while evaluating the contract '
      'would leave it unchecked on its path;')
    w('- `solver error`: CBMC reported checks as errors, which it does for the checks it has '
      'not decided yet when it runs out of memory while solving;')
    w('- `unsupported by Kani`: Kani does not support a construct that it may reach;')
    w('- `Kani error`: Kani stopped without a result.\n')
    w(f'Collections have at most {KANI_COLLECTION_MAX} elements under Kani, and at most 16 with '
      'proptest.\n')
    w('## Why SpecCheck does not accept a specification\n')
    w('| specifications | first compile error (normalized) |\n|---:|---|')
    for r, n in reasons.most_common():
        w(f'| {n} | {r.replace("|", "/")} |')
    w('\n## Each specification\n')
    cur = None
    for (mod, idx), (name, status) in specs.items():
        if mod != cur:
            cur = mod
            orig = {v: k for k, v in RENAMED.items()}.get(mod, mod)
            w(f'\n### `std_specs/{orig}.rs`\n')
            w('| specification | result |\n|---|---|')
        if status == 'accepted':
            t = by_spec.get((mod, idx), {})
            status = 'proptest: ' + t.get('proptest', 'not run') + ', Kani: ' + t.get('kani', 'not run')
        w(f'| `{name.replace("|", "/")}` | {status[:160].replace("|", "/")} |')
    text = '\n'.join(out) + '\n'
    open(os.path.join(work, 'COVERAGE.md'), 'w').write(text)
    return unexpected, text


def read_expected():
    expected, kani_skip = {}, {}
    for line in open(os.path.join(TOOL, 'expected.tsv')):
        if not line.strip() or line.startswith('#'):
            continue
        tier, key, reason = line.rstrip('\n').split('\t')
        if tier == 'kani-skip-module':
            kani_skip[key] = reason
        else:
            expected[(tier, key)] = reason
    return expected, kani_skip


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--spec-check', required=True, help='a checkout of verus-spec-check')
    ap.add_argument('--work', default=os.path.join(TOOL, 'work'))
    ap.add_argument('--kani', action='store_true', help='also run the harnesses with Kani')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--kani-timeout', type=int, default=120, help='seconds per Kani harness')
    ap.add_argument('--kani-mem', type=int, default=4 * 1024 * 1024,
                    help='address-space limit (KiB) of each Kani process')
    ap.add_argument('--write-coverage', action='store_true', help='update ./COVERAGE.md')
    ap.add_argument('--report-only', action='store_true',
                    help='only write the report, from the results of the last run in WORK')
    a = ap.parse_args()
    spec_check_vstd(a.spec_check)
    os.makedirs(a.work, exist_ok=True)
    expected, kani_skip = read_expected()
    if a.report_only:
        crate = os.path.join(a.work, 'crate')
        rep = os.path.join(crate, 'report')
        pruned = [tuple(l.rstrip('\n').split('\t')) for l in open(os.path.join(rep, 'pruned.tsv'))]
        pt = parse_proptest(open(os.path.join(rep, 'proptest.log')).read())
        js = os.path.join(rep, 'kani.json')
        kn = parse_kani(js, crate) if a.kani and os.path.exists(js) else {}
        finish(a, crate, pruned, pt, kn, expected, kani_skip)
        return
    log('capture')
    captured = capture_all(a.work)
    log('generate')
    crate = generate(a.work, a.spec_check, captured)
    log('prune')
    open(os.path.join(crate, 'report', 'pruned.tsv'), 'w').close()
    pruned = prune(crate, ['cargo', 'test', '--lib', '--no-run', '--message-format', 'short'],
                   'proptest')
    log('proptest')
    pt = proptest(crate, a.jobs)
    kn = {}
    if a.kani:
        log('kani')
        kn, kani_pruned = kani(crate, a.spec_check, a.jobs, a.kani_timeout, a.kani_mem,
                               kani_skip)
        pruned += kani_pruned
    finish(a, crate, pruned, pt, kn, expected, kani_skip)


def finish(a, crate, pruned, pt, kn, expected, kani_skip):
    unexpected, text = report(a.work, crate, a.spec_check, pruned, pt, kn, expected,
                              kani_skip if a.kani else {})
    if a.write_coverage:
        open(os.path.join(TOOL, 'COVERAGE.md'), 'w').write(text)
    log(text[:text.find('## Why')])
    if unexpected:
        log('unexpected results:\n' + '\n'.join(unexpected))
        sys.exit(1)


if __name__ == '__main__':
    main()

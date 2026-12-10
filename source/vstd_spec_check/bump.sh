#!/usr/bin/env bash
# Manages the verus-spec-check release that vstd's Verus SpecCheck tests run against
# (the `tag`s and `verus_syn` in this directory's Cargo.toml). See README.md.
#
#   bump.sh          move to the newest `verus-*` release that resolves against this
#                    repository, if newer than the current one
#   bump.sh TAG      move to TAG (if it resolves)
#   bump.sh --check  check that the current release still resolves
#
# A release resolves when its published verus_builtin_macros uses the same verus_prettyplease
# as dependencies/ here (see the [patch.crates-io] in Cargo.toml). Verus bumps those versions
# when it publishes, and verus-spec-check follows a few days later, so a release can fall
# behind: --check then exits 3 rather than failing, and the next bump catches up.
#
# Exit status: 0 = done (bumped, or the current release resolves), 3 = nothing to do (no newer
# release resolves; for --check: the current one no longer does), anything else = error.

set -euo pipefail

dir="$(dirname "$(realpath "${BASH_SOURCE[0]}")")"
manifest="$dir/Cargo.toml"
# Scratch files stay in this directory's (ignored) target dir
scratch="$dir/target/bump"
mkdir -p "$scratch"
repo="verus-lang/verus-spec-check"

current_tag() {
    sed -n 's/^verus_spec_check_engine = .*tag = "\([^"]*\)".*/\1/p' "$manifest"
}

current_syn() {
    sed -n 's/^verus_syn = { version = "=\([^"]*\)".*/\1/p' "$manifest"
}

# Resolves the workspace. Returns 0 if it resolves, 3 on a version conflict with the in-tree
# crates, 1 on any other failure (network, malformed manifest, ...).
resolve() {
    local log
    log="$scratch/resolve.log"
    if cargo metadata --manifest-path "$manifest" --format-version 1 >/dev/null 2>"$log"; then
        return 0
    fi
    if grep -qE "links|failed to select a version" "$log"; then
        sed 's/^/    /' "$log" | head -20 >&2
        return 3
    fi
    cat "$log" >&2
    return 1
}

curl_github() {
    local auth=()
    if [[ -n "${GH_TOKEN:-}" ]]; then
        auth=(-H "Authorization: Bearer $GH_TOKEN")
    fi
    curl -fsSL "${auth[@]}" "$@"
}

# `verus-YYYY-MM-DD` tags, newest first
release_tags() {
    curl_github "https://api.github.com/repos/$repo/tags?per_page=100" |
        sed -n 's/.*"name": *"\(verus-[0-9]\{4\}-[0-9]\{2\}-[0-9]\{2\}\)".*/\1/p' |
        sort -r
}

# The verus_syn version a release pins in its `[workspace.dependencies]`
release_syn() {
    curl_github "https://raw.githubusercontent.com/$repo/$1/Cargo.toml" |
        sed -n 's/^verus_syn = { version = "=\([^"]*\)".*/\1/p'
}

set_release() {
    local tag="$1" syn="$2"
    sed -i.bak \
        -e "s/tag = \"verus-[0-9-]*\"/tag = \"$tag\"/" \
        -e "/^verus_syn = /s/version = \"=[^\"]*\"/version = \"=$syn\"/" \
        "$manifest"
    rm -f "$manifest.bak"
}

# Moves to TAG if it resolves; restores the manifest and returns 3 if it doesn't
try_release() {
    local tag="$1" syn backup status
    syn="$(release_syn "$tag")"
    if [[ -z "$syn" ]]; then
        echo "error: no verus_syn pin found in $repo's Cargo.toml at $tag" >&2
        return 1
    fi
    backup="$scratch/Cargo.toml.orig"
    cp "$manifest" "$backup"
    set_release "$tag" "$syn"
    status=0
    resolve || status=$?
    if [[ $status -ne 0 ]]; then
        cp "$backup" "$manifest"
    fi
    return $status
}

case "${1:-}" in
--check)
    status=0
    resolve || status=$?
    case $status in
    0) echo "verus-spec-check $(current_tag) resolves against this repository" ;;
    3) echo "verus-spec-check $(current_tag) no longer resolves against this repository's" \
        "verus_syn / verus_prettyplease; bump.sh will move to a newer release once one exists" >&2 ;;
    esac
    exit $status
    ;;
-h | --help)
    sed -n '2,/^$/s/^# \{0,1\}//p' "$0"
    exit 0
    ;;
"")
    from="$(current_tag)"
    for tag in $(release_tags); do
        if [[ ! "$tag" > "$from" ]]; then
            break
        fi
        echo "trying $tag"
        status=0
        try_release "$tag" || status=$?
        case $status in
        0)
            echo "bumped verus-spec-check $from -> $tag (verus_syn $(current_syn))"
            exit 0
            ;;
        3) echo "  $tag does not resolve against this repository" ;;
        *) exit $status ;;
        esac
    done
    echo "verus-spec-check $from is the newest release that resolves against this repository"
    exit 3
    ;;
-*)
    echo "usage: $0 [--check | TAG]" >&2
    exit 1
    ;;
*)
    from="$(current_tag)"
    status=0
    try_release "$1" || status=$?
    case $status in
    0) echo "bumped verus-spec-check $from -> $1 (verus_syn $(current_syn))" ;;
    3) echo "error: $1 does not resolve against this repository" >&2 ;;
    esac
    exit $status
    ;;
esac

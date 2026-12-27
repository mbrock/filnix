#!/usr/bin/env bash
# Compare x87 transfers on the stack and register-allocated backends.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
backend=${BACKEND:-$here/../nanofil-backend}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

run_cases() {
    local mode=$1
    shift
    "$backend" "$@" "$here/x87.ir" > "$work/$mode.s"
    if [[ $(grep -Fc 'fldt (%rax)' "$work/$mode.s") != 2 ]] ||
       [[ $(grep -Fc 'fstpt (%rax)' "$work/$mode.s") != 4 ]]; then
        echo "Expected both payload loads and all four stores in $mode." >&2
        exit 1
    fi
    "${CC:-cc}" -std=c11 -O2 -UNDEBUG "$here/x87.c" "$work/$mode.s" -o "$work/$mode"
    "$work/$mode" --list > "$work/cases"
    test -s "$work/cases"
    while read -r name; do
        "$work/$mode" "$name"
    done < "$work/cases" > "$work/$mode.out"
}

run_cases stack compile
run_cases reference compile-allocated --checks=reference
run_cases combined compile-allocated --checks=combined
cmp "$work/stack.out" "$work/reference.out"
cmp "$work/reference.out" "$work/combined.out"

# The combined pass should borrow the preceding store's check for the
# reload in reuse_extended. The reference compiler checks it separately.
guard=.Lreuse_extended..fail.10.0.8
if ! grep -Fq "$guard" "$work/reference.s" || grep -Fq "$guard" "$work/combined.s"; then
    echo "Expected only the reference build to recheck the ten-byte read." >&2
    exit 1
fi
cat "$work/combined.out"

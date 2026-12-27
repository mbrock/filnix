#!/usr/bin/env bash
# Run the emitted function with a stub thread and panic handler on Linux AMD64.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
backend=${BACKEND:-$here/../nanofil-backend}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

ir=$here/read-back.ir
"$backend" compile-allocated "$ir" > "$work/default.s"
"$backend" compile-allocated --checks=reference - < "$ir" | cmp "$work/default.s" -
for option in --checks --checks= --checks=unknown; do
    status=0
    "$backend" compile-allocated "$option" "$ir" > "$work/bad.s" 2> "$work/error" || status=$?
    if [[ $status != 2 || -s $work/bad.s || ! -s $work/error ]]; then
        echo "Expected the compiler to reject $option with exit 2." >&2
        exit 1
    fi
done

"$backend" compile-allocated --checks=combined "$ir" > "$work/read.s"
if cmp -s "$work/default.s" "$work/read.s"; then
    echo "Expected the combined checks to shorten the second guard." >&2
    exit 1
fi
"${CC:-cc}" -std=c11 -O2 -UNDEBUG "$here/gimso.c" "$work/read.s" -o "$work/read"
for p in 8192 8184 8200; do
    "$work/read" "$p"
done

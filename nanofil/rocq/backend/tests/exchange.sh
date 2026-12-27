#!/usr/bin/env bash
# Compile and run the boxed pointer exchange with the three proof inputs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
backend=${BACKEND:-$here/../nanofil-backend}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

"$backend" compile-allocated --checks=combined "$here/exchange.ir" > "$work/exchange.s"
"${CC:-cc}" -std=c11 -O2 -UNDEBUG "$here/exchange.c" "$work/exchange.s" -o "$work/exchange"
for case in match mismatch unaligned; do
    "$work/exchange" "$case"
done

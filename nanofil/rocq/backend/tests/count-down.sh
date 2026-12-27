#!/usr/bin/env bash
# Run the loop from Amd64ProcedureLoopCount on Linux AMD64.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
backend=${BACKEND:-$here/../nanofil-backend}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

"$backend" compile-allocated --checks=combined "$here/count-down.ir" > "$work/count-down.s"
"${CC:-cc}" -std=c11 -O2 -UNDEBUG "$here/count-down.c" "$work/count-down.s" -o "$work/count-down"
for case in once three many poll unaligned edge below above readonly protect; do
    "$work/count-down" "$case"
done

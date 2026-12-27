#!/usr/bin/env bash
# Compile the unchecked pointer example and test all three guards.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
backend=${BACKEND:-$here/../nanofil-backend}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

"$backend" compile-allocated --checks=combined "$here/round-trip.ir" > "$work/trip.s"
"${CC:-cc}" -std=c11 -O2 -UNDEBUG "$here/round-trip.c" "$work/trip.s" -o "$work/trip"
for case in reuse both past-end unaligned no-lower; do
    "$work/trip" "$case"
done

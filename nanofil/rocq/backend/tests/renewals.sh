#!/usr/bin/env bash
# The optimized proof map must describe the same code that runs on the CPU.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
backend=${BACKEND:-$here/../nanofil-backend}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

for mode in reference combined hull; do
    echo "Testing renewals with --checks=$mode"
    "$backend" compile-allocated --checks="$mode" "$here/renewals.ir" > "$work/ordinary.s"
    "$backend" compile-audited --checks="$mode" "$here/renewals.ir" > "$work/audited.s"
    cmp "$work/ordinary.s" "$work/audited.s"
    "$backend" audit-report --checks="$mode" "$here/renewals.ir" > "$work/report"
    python3 - "$work/report" "$mode" <<'PY'
import json
import sys

with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["accepted"]
expected = {
    "reference": ["check"] * 5,
    "combined": ["check", "renew", "check", "upper", "upper"],
    "hull": ["check", "renew", "check", "upper", "renew_hull"],
}
assert [a["reason"] for a in report["accesses"]] == expected[sys.argv[2]]
PY
    "${CC:-cc}" -std=c11 -O2 -UNDEBUG "$here/renewals.c" "$work/audited.s" -o "$work/renewals"
    for f in field middle; do
        for case in live readonly short; do
            "$work/renewals" "$f" "$case"
        done
    done
done

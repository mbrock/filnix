#!/usr/bin/env bash
# A repeated load can reuse sentences with or without a changed suffix.
# The report must use only this worker's replies and leave them unchanged.
set -euo pipefail
rq=$(cd "$(dirname "$0")" && pwd)/rq
work=$(mktemp -d)
export RQ_DIR=$work/sessions
trap '"$rq" stop all >/dev/null; rm -rf "$work"' EXIT
mkdir "$work/src"
echo 'Definition private_name := 1. Goal True. Proof.' > "$work/src/A.v"
"$rq" open --vo --tree "$work/src" A.v >/dev/null
"$rq" goals R1 >/dev/null
"$rq" step R1 -e 'Check private_name.' >/dev/null
"$rq" step R1 -e 'idtac. exact I.' >/dev/null
"$rq" back R1 >/dev/null
"$rq" try R1 -e 'fail.' -e 'exact I.' --commit >/dev/null
"$rq" check R1 >/dev/null
"$rq" reload R1 >/dev/null
echo 'exact I. Qed.' >> "$work/src/A.v"
"$rq" reload R1 >/dev/null
if "$rq" step R1 -e 'exact I.' >/dev/null; then exit 1; fi

"$rq" stats R1 --json > "$work/live"
"$rq" stats R1 > "$work/table"
if grep -q 'private_name' "$work/live" "$work/table"; then exit 1; fi
"$rq" stop R1 --keep >/dev/null
"$rq" --json stats R1 | cmp "$work/live" -
python3 - "$work/live" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    rows = json.load(f)["commands"]
assert rows["load"]["committed"] == 3
r = rows["reload"]
assert r["jobs"] == r["with_reuse"] == 2 and r["reuse_and_replay"] == 1
assert r["reused_sentences"] == 6 and r["committed"] == 2
assert rows["query_or_empty"]["jobs"] == rows["goals"]["jobs"] == 1
assert rows["try"]["candidates"] == 2 and rows["try"]["accepted"] == 1
assert rows["step"]["max_batch"] == 2 and rows["step"]["errors"] == 1
assert all(v["worker_seconds"] >= v["median_seconds"] >= 0 for v in rows.values())
PY
if "$rq" stats all >/dev/null 2>&1; then exit 1; fi

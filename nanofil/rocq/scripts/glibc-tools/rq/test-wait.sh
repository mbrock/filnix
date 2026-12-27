#!/usr/bin/env bash
# An idle session has no running job. Waiting without a number should
# still return the last reply, including a failed proof step.
set -euo pipefail
rq=$(cd "$(dirname "$0")" && pwd)/rq
work=$(mktemp -d)
export RQ_DIR=$work/sessions
trap '"$rq" stop all >/dev/null; rm -rf "$work"' EXIT
mkdir "$work/src"
echo 'Goal True. Proof.' > "$work/src/A.v"
"$rq" open --vo --tree "$work/src" A.v >/dev/null
timeout 5 "$rq" wait R1 --json > "$work/idle"
"$rq" wait R1 1 --json | cmp "$work/idle" -

"$rq" step R1 -e 'exact 1.' --json > "$work/failure"
timeout 5 "$rq" wait R1 --json | cmp "$work/failure" -
status=0
timeout 5 "$rq" wait R1 >/dev/null || status=$?
[[ $status == 1 ]]
status=0
timeout 5 "$rq" wait R1 0 >/dev/null 2>&1 || status=$?
[[ $status == 2 ]]

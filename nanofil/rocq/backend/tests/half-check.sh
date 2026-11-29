#!/usr/bin/env bash
# The extracted half-check pass against half_check.pl: for each IR or
# C file, `nanofil --checks=$BEFORE checked-terms` prints the checked
# module before half_checks/2 and `--checks=$AFTER` prints the module
# after it; the extracted backend runs HalfCheck.v on the first and
# must produce the second identically.
#
#   BACKEND=.../nanofil-backend half-check.sh FILE...
#   NANOFIL_OPT=-O half-check.sh FILE...
#   BEFORE=renew AFTER=half half-check.sh FILE...
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../../src"
nanofil="$here/../../../bin/nanofil"
backend=${BACKEND:-$here/../nanofil-backend}
before=${BEFORE:-forward}
after=${AFTER:-combined}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

status=0
for f in "$@"; do
  t0=$SECONDS
  f=$(cd "$(dirname "$f")" && pwd)/$(basename "$f")
  tag="opt=${NANOFIL_OPT:-plain} pair=${before}->${after} file=$f"
  echo "@@nanofil-backend $(date -u +%FT%TZ) start half-check $tag"
  if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks="$before" checked-terms "$f" </dev/null) >"$work/before" 2>"$work/err"; then
    echo "skip $f: $(head -c 100 "$work/err" | head -1)"
    continue
  fi
  if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks="$after" checked-terms "$f" </dev/null) >"$work/after" 2>"$work/err"; then
    echo "skip $f: $(head -c 100 "$work/err" | head -1)"
    continue
  fi
  cat "$work/before" "$work/after" >"$work/terms"
  if ! "$backend" half-check <"$work/terms" >"$work/out" 2>"$work/err"; then
    echo "DIFFER $f: $(cat "$work/out")"
    head -c 4000 "$work/err"
    status=1
  else
    echo "same $f: $(tr '\n' ' ' <"$work/out")"
  fi
  echo "@@nanofil-backend $(date -u +%FT%TZ) done half-check $tag seconds=$((SECONDS - t0))"
done
exit $status

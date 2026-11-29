#!/usr/bin/env bash
# The extracted unified check-optimization driver against checks.pl:
# for each IR or C file, `nanofil --checks=reference checked-terms`
# prints the freshly pizlonated checked module and `--checks=$MODE`
# prints the module after checks_module/3; the extracted backend runs
# Checks.v on the first and must produce the second identically.
#
#   BACKEND=.../nanofil-backend checks.sh FILE...
#   MODE=extended checks.sh FILE...
#   NANOFIL_OPT=-O MODE=combined checks.sh FILE...
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../../src"
nanofil="$here/../../../bin/nanofil"
backend=${BACKEND:-$here/../nanofil-backend}
mode=${MODE:-combined}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

status=0
for f in "$@"; do
  t0=$SECONDS
  f=$(cd "$(dirname "$f")" && pwd)/$(basename "$f")
  tag="mode=$mode opt=${NANOFIL_OPT:-plain} file=$f"
  echo "@@nanofil-backend $(date -u +%FT%TZ) start checks $tag"
  if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks=reference checked-terms "$f" </dev/null) >"$work/before" 2>"$work/err"; then
    echo "skip $f: $(head -c 100 "$work/err" | head -1)"
    continue
  fi
  if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks="$mode" checked-terms "$f" </dev/null) >"$work/after" 2>"$work/err"; then
    echo "skip $f: $(head -c 100 "$work/err" | head -1)"
    continue
  fi
  cat "$work/before" "$work/after" >"$work/terms"
  if ! "$backend" checks "$mode" <"$work/terms" >"$work/out" 2>"$work/err"; then
    echo "DIFFER $f: $(cat "$work/out")"
    head -c 4000 "$work/err"
    status=1
  else
    echo "same $f: $(tr '\n' ' ' <"$work/out")"
  fi
  echo "@@nanofil-backend $(date -u +%FT%TZ) done checks $tag seconds=$((SECONDS - t0))"
done
exit $status

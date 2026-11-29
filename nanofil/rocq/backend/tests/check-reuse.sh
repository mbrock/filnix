#!/usr/bin/env bash
# The extracted check-reuse pass against check_reuse.pl: for each IR or
# C file, `nanofil --checks=reference checked-terms` prints the checked
# module before reuse_checks/3 and check_reuse:reuse_checks(Mode, M0, M)
# (or `--checks=reuse` for plain mode) computes the module after it;
# the extracted backend runs CheckReuse.v on the first and must produce
# the second identically.
#
#   BACKEND=.../nanofil-backend check-reuse.sh FILE...
#   MODE=forward check-reuse.sh FILE...
#   MODE=getter NANOFIL_OPT=-O check-reuse.sh FILE...
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../../src"
nanofil="$here/../../../bin/nanofil"
backend=${BACKEND:-$here/../nanofil-backend}
mode=${MODE:-forward}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

status=0
for f in "$@"; do
  t0=$SECONDS
  f=$(cd "$(dirname "$f")" && pwd)/$(basename "$f")
  tag="opt=${NANOFIL_OPT:-plain} mode=${mode} file=$f"
  echo "@@nanofil-backend $(date -u +%FT%TZ) start check-reuse $tag"
  if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks=reference checked-terms "$f" </dev/null) >"$work/before" 2>"$work/err"; then
    echo "skip $f: $(head -c 100 "$work/err" | head -1)"
    continue
  fi
  if [ "$mode" = "plain" ]; then
    if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks=reuse checked-terms "$f" </dev/null) >"$work/after" 2>"$work/err"; then
      echo "skip $f: $(head -c 100 "$work/err" | head -1)"
      continue
    fi
  else
    if ! (cd "$src" && swipl -q -s check_reuse.pl -g "open('$work/before', read, S), read(S, M0), close(S), once(reuse_checks($mode, M0, M)), format('~k.~n', [M]), halt" -t "halt(1)") >"$work/after" 2>"$work/err"; then
      echo "skip $f: $(head -c 100 "$work/err" | head -1)"
      continue
    fi
  fi
  cat "$work/before" "$work/after" >"$work/terms"
  if ! "$backend" check-reuse "$mode" <"$work/terms" >"$work/out" 2>"$work/err"; then
    echo "DIFFER $f: $(cat "$work/out")"
    head -c 4000 "$work/err"
    status=1
  else
    echo "same $f: $(tr '\n' ' ' <"$work/out")"
  fi
  echo "@@nanofil-backend $(date -u +%FT%TZ) done check-reuse $tag seconds=$((SECONDS - t0))"
done
exit $status

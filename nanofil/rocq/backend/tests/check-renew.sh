#!/usr/bin/env bash
# The extracted check-renewal pass against check_reuse.pl: for each IR or
# C file, prepares the post-reuse checked module (plain reuse for zero,
# forward reuse for any/hull), runs check_reuse:renew_checks(Dist, M0, M)
# (or `--checks=renew` for zero), and checks that CheckRenew.v produces
# the exact same module term on every core-subset item.
#
#   BACKEND=.../nanofil-backend check-renew.sh FILE...
#   MODE=zero check-renew.sh FILE...
#   MODE=hull NANOFIL_OPT=-O check-renew.sh FILE...
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../../src"
nanofil="$here/../../../bin/nanofil"
backend=${BACKEND:-$here/../nanofil-backend}
mode=${MODE:-any}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

status=0
for f in "$@"; do
  t0=$SECONDS
  f=$(cd "$(dirname "$f")" && pwd)/$(basename "$f")
  tag="opt=${NANOFIL_OPT:-plain} mode=${mode} file=$f"
  echo "@@nanofil-backend $(date -u +%FT%TZ) start check-renew $tag"
  if [ "$mode" = "zero" ]; then
    if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks=reuse checked-terms "$f" </dev/null) >"$work/before" 2>"$work/err"; then
      echo "skip $f: $(head -c 100 "$work/err" | head -1)"
      continue
    fi
    if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks=renew checked-terms "$f" </dev/null) >"$work/after" 2>"$work/err"; then
      echo "skip $f: $(head -c 100 "$work/err" | head -1)"
      continue
    fi
  else
    if ! (cd "$src" && "$nanofil" ${NANOFIL_OPT:-} --checks=reference checked-terms "$f" </dev/null) >"$work/ref" 2>"$work/err"; then
      echo "skip $f: $(head -c 100 "$work/err" | head -1)"
      continue
    fi
    if ! (cd "$src" && swipl -q -s check_reuse.pl -g "open('$work/ref', read, S), read(S, M0), close(S), once(reuse_checks(forward, M0, M1)), open('$work/before', write, S1), format(S1, '~k.~n', [M1]), close(S1), once(renew_checks($mode, M1, M2)), open('$work/after', write, S2), format(S2, '~k.~n', [M2]), close(S2), halt" -t "halt(1)") 2>"$work/err"; then
      echo "skip $f: $(head -c 100 "$work/err" | head -1)"
      continue
    fi
  fi
  cat "$work/before" "$work/after" >"$work/terms"
  if ! "$backend" check-renew "$mode" <"$work/terms" >"$work/out" 2>"$work/err"; then
    echo "DIFFER $f: $(cat "$work/out")"
    head -c 4000 "$work/err"
    status=1
  else
    echo "same $f: $(tr '\n' ' ' <"$work/out")"
  fi
  echo "@@nanofil-backend $(date -u +%FT%TZ) done check-renew $tag seconds=$((SECONDS - t0))"
done
exit $status

#!/usr/bin/env bash
# Compare Comphack's C path with nanofil on Emacs's lisp/emacs-lisp.
#
#   ./run.sh                      build, compile, test, time, summarize
#   FILES="seq rx" ./run.sh       only these files and their tests
#   STEPS="compile test" ./run.sh only these steps (compile test time)
#
# CNF_WORK (default /tmp/emacs-comphack-nanofil) holds the builds, the
# ELNs under corpus/MODE and the logs; JOBS (default 8) files compile or
# test at once; ROUNDS (default 5) rounds of the timed workloads.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=${CNF_WORK:-/tmp/emacs-comphack-nanofil}
jobs=${JOBS:-8}
rounds=${ROUNDS:-5}
steps=${STEPS:-compile test time}
mkdir -p "$work/out" "$work/corpus" "$work/logs"

cd "$root"
for b in emacs:pkgsFilc.emacs src:pkgsFilc.emacs.src filcc:filcc-staging \
         backend:checks.x86_64-linux.nanofil-backend.backendBuild; do
  nix build -o "$work/out/${b%%:*}" ".#${b#*:}"
done
# The library's regex stress test exhausts the default 2^28-word slab.
nix build -o "$work/out/lib" --impure --expr \
  '(builtins.getFlake (toString ./.)).checks.x86_64-linux.nanofil-anf-lib.overrideAttrs { ANF_SLAB = "1073741824"; }'
nix build -o "$work/out/binutils" --impure --expr \
  '(import (builtins.getFlake (toString ./.)).inputs.nixpkgs { system = "x86_64-linux"; }).binutils-unwrapped'

export CNF_WORK=$work CNF_SRC=$work/out/src
export NANOFIL_BACKEND=$work/out/backend/bin/nanofil-backend NANOFIL_AS=$work/out/binutils/bin/as
# Use the same arena as the gate unless the caller requests more.
export ANF_SLAB=${ANF_SLAB:-$((1 << 30))}
export CNF_MODULE=$work/comphack-nanofil-module.so CNF_EMITTER=$work/comphack-nanofil.eln
# Fil-C sizes the main stack from this limit; Comphack's build raises it too.
ulimit -S -s 65536
emacs=$work/out/emacs/bin/emacs

"$work/out/filcc/bin/clang" -shared -fPIC -O2 -I "$work/out/emacs/include" -I "$work/out/lib" \
  "$here/comphack-nanofil-module.c" -L "$work/out/lib" -lnanofil -Wl,-rpath,"$work/out/lib" \
  -o "$CNF_MODULE"
# The emitter itself, natively compiled by the C path.
CNF_EMITTER= "$emacs" --batch -Q --eval "(progn (require 'comphack)
  (setq native-comp-eln-load-path (list \"$work/eln-cache/\"))
  (native-compile \"$here/comphack-nanofil.el\" \"$CNF_EMITTER\"))" 2>&1 | grep -i error || true

if [[ -n ${FILES:-} ]]; then
  # The timed workloads load these libraries' ELNs (drive.el).
  timed="macroexp cconv byte-opt bytecomp cl-macs cl-seq cl-extra seq subr-x map rx gv pcase"
  files=$(for f in $(printf '%s\n' $FILES $timed | sort -u); do echo "$CNF_SRC/lisp/emacs-lisp/$f.el"; done)
else
  files=$(ls "$CNF_SRC"/lisp/emacs-lisp/*.el)
fi
# Test only what FILES names, not the libraries added for timing.
names=$(for f in ${FILES:-$files}; do n=$(basename "$f" .el); [[ -f $CNF_SRC/test/lisp/emacs-lisp/$n-tests.el ]] && echo "$n"; done)
drive() {
  local log="$CNF_WORK/logs/$1-$2-$(basename "${3:-round-$r}").log"
  # Keep going after a trap, but identify the missing result and retain the backtrace.
  if ! "$emacs" --batch -Q -l "$here/drive.el" "$@" >"$log" 2>&1; then
    echo "FAIL $* (see $log)" >&2
  fi
  grep -E '^(RESULT|FAIL|TEST|TIME) ' "$log" || true
}
export -f drive; export emacs here

if [[ $steps == *compile* ]]; then
  for m in c1 nf nl; do
    mkdir -p "$work/corpus/$m"
    echo "$(date -u +%T) compile $m"
    printf '%s\n' $files "$here/bench-lib.el" |
      xargs -P "$jobs" -I{} bash -c "drive compile $m {} $work/corpus/$m" > "$work/logs/compile-$m.log"
  done
fi
if [[ $steps == *test* ]]; then
  for m in base c1 nf nl; do
    echo "$(date -u +%T) test $m"
    printf '%s\n' $names | (cd "$CNF_SRC/test/lisp/emacs-lisp" &&
      xargs -P "$jobs" -I{} bash -c "drive test $m {}") > "$work/logs/test-$m.log"
  done
fi
if [[ $steps == *time* ]]; then
  : > "$work/logs/time.log"
  for r in $(seq "$rounds"); do
    for m in base c1 nf nl; do
      echo "$(date -u +%T) time $m round $r"
      drive time $m >> "$work/logs/time.log"
    done
  done
fi
python3 "$here/summarize.py" "$work/logs"

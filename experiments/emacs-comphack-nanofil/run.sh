#!/usr/bin/env bash
# Compare Comphack's C path with nanofil on Emacs's lisp/emacs-lisp.
#
#   ./run.sh                      build, compile, test, time, summarize
#   FILES="seq rx" ./run.sh       only these files and their tests
#   STEPS="compile test" ./run.sh only these steps (compile test time)
#
# CNF_WORK (default /tmp/emacs-comphack-nanofil) holds the builds, the
# ELNs under corpus/MODE and the logs; JOBS (default 8) files compile or
# test at once; ROUNDS (default 5) rounds of the timed workloads. Run it
# on swa: Fil-C Emacs, the nanofil backend and libnanofil come from the
# binary cache there.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=${CNF_WORK:-/tmp/emacs-comphack-nanofil}
jobs=${JOBS:-8}
rounds=${ROUNDS:-5}
steps=${STEPS:-compile test time}
mkdir -p "$work/out" "$work/corpus" "$work/logs"

cd "$root"
for b in emacs:pkgsFilc.emacs src:pkgsFilc.emacs.src backend:checks.x86_64-linux.nanofil-backend \
         lib:checks.x86_64-linux.nanofil-anf-lib filcc:filcc-staging; do
  nix build -o "$work/out/${b%%:*}" ".#${b#*:}"
done
nix build -o "$work/out/binutils" --impure --expr \
  '(import (builtins.getFlake (toString ./.)).inputs.nixpkgs { system = "x86_64-linux"; }).binutils-unwrapped'

export CNF_WORK=$work CNF_SRC=$work/out/src
export NANOFIL_BACKEND=$work/out/backend/bin/nanofil-backend NANOFIL_AS=$work/out/binutils/bin/as
# libnanofil's arena reserves 2^28 words by default, too few for the
# largest units (comp.el is 11 MB of IR).
export ANF_SLAB=$((1 << 30))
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
drive() { "$emacs" --batch -Q -l "$here/drive.el" "$@" 2>&1 | grep --line-buffered -E '^(RESULT|FAIL|TEST|TIME) ' || true; }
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

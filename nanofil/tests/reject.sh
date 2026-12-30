#!/usr/bin/env bash
# Rejection tests: each tests/c/reject/NAME.c starts with "// error: TEXT"
# and nanofil must refuse it with a message containing TEXT. Needs FILCC
# (for target macro and include-path discovery). A "// no-vectors" line
# turns GNU vector types off (--no-vectors), as in progtest.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../src"
nanofil="$here/../bin/nanofil"
export FILCC=${FILCC:?set FILCC to a filcc clang}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
status=0
n=0
command=cc-ir
if [[ ${NANOFIL_COMPILER:-prolog} == gallina ]]; then command=cc; fi
for f in "$here"/c/reject/*.c; do
  want=$(sed -n '1s|^// error: ||p' "$f")
  vectors=; if grep -q '^// no-vectors' "$f"; then vectors=--no-vectors; fi
  if (cd "$src" && "$nanofil" $vectors "$command" "$f" </dev/null) >"$work/out" 2>"$work/err"; then
    echo "ACCEPTED $f (wanted: $want)"; status=1
  elif ! grep -qF -- "$want" "$work/err"; then
    echo "WRONG ERROR $f: $(cat "$work/err") (wanted: $want)"; status=1
  fi
  n=$((n + 1))
done
echo "reject: $n cases checked"
if [[ $command == cc ]]; then
  # Prove the input works before asking for a refusal on the same file.
  asm=$here/c/prog/asm-symver.c
  "$nanofil" -O --memcpy=call cc "$asm" >"$work/out"
  grep -qF .symver "$work/out"
  if "$nanofil" -O --audited cc "$asm" >"$work/out" 2>"$work/err"; then
    echo 'audit accepted file-scope assembly'; exit 1
  fi
  [[ ! -s $work/out ]] && grep -qF 'file-scope assembly' "$work/err" || exit 1
  # Exercise automatic dispatch, including the path without -O.
  unset NANOFIL_COMPILER
  echo 'void *identity(void *p) { return p; }' >"$work/id.c"
  cp "$work/id.c" "$work/id.i"
  echo 'func(identity, export, p, [param(p, tmp(x))], [block(start, [], [], ret(tmp(x)))]).' >"$work/id.ir"
  echo 'func(answer, export, w, [], [block(start, [], [], ret(const(42)))]).' >"$work/plain.ir"
  cp "$work/id.c" "$work/late.c"
  echo 'unsigned ticks(void) { unsigned lo, hi; __asm__ volatile("rdtsc" : "=a"(lo), "=d"(hi)); return lo; }' >>"$work/late.c"
  refuse() {
    local want=$1; shift
    if "$nanofil" --certified "$@" >"$work/out" 2>"$work/err" ||
       [[ -s $work/out ]] || ! grep -qF -- "$want" "$work/err"; then
      echo "expected certified refusal without output: $*"; cat "$work/err"; exit 1
    fi
  }
  for opt in '' -O; do
    for ext in c i ir; do
      cmd=cc; if [[ $ext == ir ]]; then cmd=compile; fi
      NANOFIL_COMPILER=gallina "$nanofil" $opt --registers=pointers "$cmd" "$work/id.$ext" >"$work/ordinary"
      "$nanofil" --certified $opt "$cmd" "$work/id.$ext" >"$work/out"
      grep -q identity "$work/out"
      cmp "$work/ordinary" "$work/out"
    done
    NANOFIL_COMPILER=gallina "$nanofil" $opt --registers=pointers cc "$work/late.c" >"$work/out"
    grep -q rdtsc "$work/out"
    refuse 'GIMSO' $opt cc "$work/late.c"
    refuse 'Fil-C IR' $opt compile "$work/plain.ir"
  done
  refuse 'file-scope assembly' -O cc "$asm"
  refuse 'allocated assembly' --registers=stack cc "$work/id.c"
  refuse 'audit options' --audited cc "$work/id.c"
  NANOFIL_COMPILER=prolog refuse 'extracted compiler' cc "$work/id.c"
  export NANOFIL_COMPILER=gallina
  for option in registers=temps registers-limit=4000 operands=regions slow-calls=save \
                branches=selected bounds=merged share=upper lowers=shared memcpy=inline; do
    key=${option%=*}; key=NANOFIL_${key^^}; key=${key//-/_}
    if "$nanofil" -O "--$option" cc "$asm" >"$work/out" 2>"$work/err"; then
      echo "ignored --$option"; exit 1
    fi
    grep -qF -- "--$option" "$work/err"
    if env "$key=${option#*=}" "$nanofil" -O cc "$asm" >"$work/out" 2>"$work/err"; then
      echo "ignored $key"; exit 1
    fi
    grep -qF 'does not support' "$work/err"
  done
fi
exit $status

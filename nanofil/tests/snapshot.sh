#!/usr/bin/env bash
# Snapshot gate: compare the working tree's compiler with REV's (default
# HEAD) on the same inputs, output for output, error messages included.
#
#   NANOFIL_COMPILER=prolog snapshot.sh [REV]
#   NANOFIL_COMPILER=gallina snapshot.sh [REV]
#
# Gallina compares assembly only, in stack and allocated modes. Nix
# builds each revision's frontend so the two sides never share a binary
# just because NANOFIL_GALLINA points to one.
#
# Inputs are the working tree's tests (cc-ir and cc of tests/c and
# tests/filc C files, compile and print of every tests .ir) and the
# pinned cproc and c-testsuite corpora, and cc of each C file and
# compile of each .ir again through the middle end in four fixed modes
# ($OPT, $TMP, $INL and $PTR below: the stack reference and temps, the -O
# default's registers, both without inlining, temps with inlining, and
# pointers, temps with pointer address homes, with inlining).
# The corpora come from nix/corpus.nix; set CPROC and CTS to their roots
# to skip the nix build. Needs FILCC and the bin/nanofil host (SWIPL,
# or NANOFIL_HOST=trealla with TPL). Baselines are cached per commit under ${SNAPSHOT_CACHE:-/tmp/nanofil-snapshot}.
# Exits 1 and lists the differing outputs if any differ.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
rev=$(git -C "$root" rev-parse "${1:-HEAD}")
cache=${SNAPSHOT_CACHE:-/tmp/nanofil-snapshot}
export FILCC=${FILCC:?set FILCC to a filcc clang}
# Both revisions run from their sources; a saved state is one revision.
# The modes come from the command line only, the same for both.
export NANOFIL_COMPILER=${NANOFIL_COMPILER:-prolog}
unset NANOFIL_{STATE,REGISTERS,REGISTERS_LIMIT,BRANCHES,CHECKS,MEMCPY,INLINE,SIMPLIFY,LOWERS,OPERANDS,SHARE,SLOW_CALLS,BOUNDS,VECTORS,STD,COMMON,MATH_ERRNO}
# Every mode spelled out, so the -O outputs keep one mode when a
# default changes.
OPT="-O --registers=stack --branches=selected --checks=reference --share=none --memcpy=inline --inline=none --simplify=none"
TMP="-O --registers=temps --branches=selected --checks=reference --share=none --memcpy=inline --inline=none --simplify=none"
INL="-O --registers=temps --branches=selected --checks=reference --share=none --memcpy=inline --inline=small --simplify=none"
PTR="-O --registers=pointers --branches=selected --checks=reference --share=none --memcpy=inline --inline=small --simplify=none"
case $NANOFIL_COMPILER in
  prolog) ;;
  gallina)
    OPT="-O --registers=stack --checks=reference --memcpy=call --inline=none --simplify=none"
    PTR="-O --registers=pointers --checks=combined --memcpy=call --inline=wide --simplify=full"
    TMP= INL= ;;
  *) echo 'snapshot: choose prolog or gallina' >&2; exit 2 ;;
esac
mkdir -p "$cache"

# corpus NAME: the store path of the pinned corpus NAME.
corpus() {
  nix build --no-link --print-out-paths --impure --expr "
    let pkgs = import (builtins.getFlake \"$root\").inputs.nixpkgs { system = \"x86_64-linux\"; };
    in (import $root/nanofil/nix/corpus.nix { inherit pkgs; }).$1"
}
CPROC=${CPROC:-$(corpus cproc)}
CTS=${CTS:-$(corpus c-testsuite)}
for d in "$CPROC/test" "$CTS/tests/single-exec"; do
  [[ -d $d ]] || { echo "snapshot: no corpus at $d" >&2; exit 2; }
done

# The inputs, one "COMMAND FILE" per line, absolute paths from the
# working tree, so both compilers see the same files and messages.
inputs() {
  local t=$root/nanofil/tests f
  for f in "$t"/c/*.c "$t"/c/prog/*.c "$t"/c/reject/*.c "$t"/filc/*.c \
           "$CPROC"/test/*.c "$CTS"/tests/single-exec/*.c; do
    if [[ $NANOFIL_COMPILER == prolog ]]; then
      echo "cc-ir $f"; echo "$TMP cc $f"; echo "$INL cc $f"
    fi
    echo "cc $f"; echo "$OPT cc $f"; echo "$PTR cc $f"
  done
  find "$t" -name '*.ir' | sort | while read -r f; do
    if [[ $NANOFIL_COMPILER == prolog ]]; then
      echo "compile $f"; echo "print $f"; echo "$TMP compile $f"; echo "$INL compile $f"
    fi
    echo "$OPT compile $f"; echo "$PTR compile $f"
  done
}

# run SRC OUT: every input's output from the nanofil in SRC, into OUT.
run() {
  if [[ $NANOFIL_COMPILER == gallina ]]; then
    local compiler
    compiler=$(nix build --no-link --print-out-paths "$1#checks.x86_64-linux.nanofil-frontend.compiler")
    export NANOFIL_GALLINA=$compiler/bin/nanofil-frontend
  fi
  mkdir -p "$2"
  # The output of "OPTIONS... COMMAND FILE" is named COMMAND-FILE, with
  # O. (stack), T. (temps), I. (temps with inlining) or P. (pointers)
  # before it for the -O modes.
  inputs | SRC=$1 OUT=$2 xargs -P "$(nproc)" -L1 bash -c '
    set -- "$0" "$@"
    f=${!#} c=${@:$#-1:1}
    n="$c-$(tr / _ <<<"$f")"
    case "$*" in
      *registers=pointers*) n="P.$n" ;;
      *inline=small*) n="I.$n" ;;
      *registers=temps*) n="T.$n" ;;
      *registers=stack*) n="O.$n" ;;
    esac
    (cd "$SRC/nanofil/src" && timeout 300 ../bin/nanofil "$@" </dev/null) >"$OUT/$n" 2>&1
    echo "exit=$?" >>"$OUT/$n"'
}

key=$(printf '%s\n' "$OPT" "$TMP" "$INL" "$PTR" "$root" "$CPROC" "$CTS" "$FILCC" "${NANOFIL_HOST:-swi}" | sha256sum)
base=$cache/$rev.$NANOFIL_COMPILER.${key%% *}
if [[ ! -d $base ]]; then
  tree=$(mktemp -d)
  git -C "$root" worktree add -q --detach "$tree" "$rev"
  run "$tree" "$base.tmp"
  git -C "$root" worktree remove --force "$tree"
  mv "$base.tmp" "$base"
fi
new=$(mktemp -d)
trap 'rm -rf "$new"' EXIT
run "$root" "$new"

n=$(ls "$new" | wc -l)
if diff -rq "$base" "$new" >"$new.diff" 2>&1; then
  echo "snapshot: $n outputs identical to ${rev:0:12}"
  rm -f "$new.diff"
else
  sed "s|^Files $base/\(.*\) and .* differ\$|differs: \1|; s|$base|$rev|; s|$new|working tree|" "$new.diff"
  echo "snapshot: $(wc -l <"$new.diff") of $n outputs differ from ${rev:0:12}"
  rm -f "$new.diff"
  exit 1
fi

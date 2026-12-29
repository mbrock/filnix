#!/usr/bin/env bash
# Run with Rocq and SWI-Prolog on PATH, a compiled rocq tree and the terms
# from .#checks.x86_64-linux.nanofil-rocq-gate.packages.hello. This checks
# selection coverage, not the runtime or the addresses in a linked image.
set -euo pipefail
tree=${1:?usage: gimso-hello.sh ROCQ_TREE HELLO_TERMS}
terms=${2:?missing Hello terms directory}
tests=$(dirname "$0")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

compile() {
  python3 "$tests/watch.py" --label "$1" --timeout 14400 -- \
    rocq c -q -R "$tree/theories" Nanofil -R "$tree/backend" Backend \
    -R "$work" Probe "$work/$1.v"
}

sed -n '/^Definition retains /,/^Defined\./p' "$tests/gimso-coverage.v.in" > "$work/retains"
sed -e "/^@RETAINS@/r $work/retains" -e '/^@RETAINS@/d' "$tests/gimso-hello.v.in" > "$work/Check.v"
compile Check

while read -r object count; do
  inputs=("$terms"/*-"$object".o.terms)
  [[ ${#inputs[@]} == 1 && -f ${inputs[0]} ]] || { echo "Expected one $object input" >&2; exit 1; }
  name=${object#libhello_a-}
  input=In${name//-/}
  swipl "$tests/../rocq/scripts/gallina.pl" --chunk "$input" "$name" tests/gimso-hello.sh \
    < "${inputs[0]}" > "$work/$input.v"
  compile "$input" </dev/null
  cat > "$work/Case$input.v" <<EOF
(* The Hello runner generated this proof. Do not edit. *)
From Probe Require Import Check $input.
Example selection : certified ${input}_term $count.
Proof. apply complete; vm_compute; reflexivity. Qed.
Print Assumptions selection.
EOF
  compile "Case$input" </dev/null | tee "$work/log"
  grep -qx 'Closed under the global context' "$work/log"
done <<'EOF'
libhello_a-quotearg 8
libhello_a-propername 1
libhello_a-cloexec 3
libhello_a-closeout 2
libhello_a-xalloc-die 1
libhello_a-fcntl 9
hello 7
libhello_a-version-etc 17
EOF

#!/usr/bin/env bash
set -euo pipefail
export PATH="@coreutils@/bin${PATH:+:$PATH}"
usage() {
  echo "usage: ${0##*/} [-c|-S${backend:+|--emit-ir|--checked-ir}] input.c -o output"
  exit "${1:-2}"
}

backend='@backend@'
mode='link'
case ${1-} in
  --version) echo "${0##*/} @version@ (experimental Fil-C target, x86-64 Linux)"; exit ;;
  --help) usage 0 ;;
  -c) mode=object; shift ;;
  -S) mode=asm; shift ;;
  --emit-ir) mode=ir; shift ;;
  --checked-ir) mode=checked; shift ;;
esac
[[ $# == 3 && $1 == *.c && $1 != [-@]* && $2 == -o && $3 != -* ]] || usage >&2
[[ ! $1 -ef $3 ]] || usage >&2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export FTLC_NOCACHE=1
if [[ -z $backend ]]; then
  [[ $mode != ir && $mode != checked ]] || usage >&2
  @frontend@ -O0 -S --emit-filc "$1" >"$work/output.s"
else
  @frontend@ -O0 -S --emit-filc "$1" >"$work/input.ir"
  if [[ $mode == ir ]]; then
    cp "$work/input.ir" "$3"
    exit
  fi
  "$backend" "$mode" <"$work/input.ir" >"$work/output.s"
fi
case $mode in
  checked|asm) cp "$work/output.s" "$3" ;;
  object) @filcc@/as "$work/output.s" -o "$3" ;;
  link)
    @filcc@/as "$work/output.s" -o "$work/output.o"
    @filcc@/clang "$work/output.o" -lm -o "$3"
    ;;
esac

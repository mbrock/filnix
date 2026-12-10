#!/usr/bin/env bash
# Test AnfNative.v (--native-sfi) on the 14 lower-gate programs against ocamlopt.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
lower=$(cd "$here/.." && pwd)
anf=$(cd "$lower/.." && pwd)
nanofil=$(cd "$anf/.." && pwd)
tests="$lower/tests"
stress=${ANF_STRESS_NURSERY:-256}
: "${CERTIROCQ_SRC:?the CertiRocq source, for its tests/lib}"
programs=${ANF_PROGRAMS:-demo1 demo2 list_sum vs_easy vs_hard binom color clos rec_clos rec_clos2 sha_fast order asm selftest}
work=${ANF_WORK:-/tmp/anf-sfi-lower-work}
mkdir -p "$work"
echo "work: $work"
stamp() { date -u +%H:%M:%S; }

make -C "$nanofil/rocq/backend" -j8 Asm.vo Order.vo Text.vo IrText.vo ../theories/core/Maps.vo >"$work/backend.log"
make -C "$lower" >"$work/anf-lower.log"

if [[ ! -f "$work/t/AnfTests.Programs.selftest_out.ir" ]]; then
  echo "$(stamp) tapping the 14 programs"
  mkdir -p "$work/lib" "$work/t"
  cp "$CERTIROCQ_SRC"/tests/lib/{vs,Binom,Color,sha256}.v "$work/lib/"
  chmod u+w "$work/lib"/*.v
  (cd "$work/lib" && for f in Binom Color vs sha256; do
     rocq compile -w -all -R . CertiRocq.Tests.lib "$f.v"
   done)
  cp "$tests"/{Show,Programs,Tap,Ref}.v "$lower/Prims.v" "$work/t/"
  flags=(-w -all -R "$work/lib" CertiRocq.Tests.lib -R "$nanofil/rocq/theories" Nanofil
         -R "$nanofil/rocq/backend" Backend -R . AnfTests)
  (cd "$work/t" && rocq compile "${flags[@]}" Show.v && rocq compile "${flags[@]}" Programs.v &&
     rocq compile "${flags[@]}" Prims.v && rocq compile "${flags[@]}" Tap.v)
  echo "$(stamp) building OCaml references"
  (cd "$work/t" && rocq compile "${flags[@]}" Ref.v && rm -f ref_*.mli &&
     for p in $programs; do
       v=${p}_out; [[ $p == selftest ]] && v=selftest_vm
       printf 'let rec go = function\n  | Ref_%s.Nil -> ()\n  | Ref_%s.Cons (b, r) -> print_char (Char.chr (Obj.magic b : int)); go r\nlet () = go Ref_%s.%s\n' \
         "$p" "$p" "$p" "$v" >"main_$p.ml"
       ocamlfind ocamlopt -w -a -O3 "ref_$p.ml" "main_$p.ml" -o "ref_$p" 2>/dev/null ||
         ocamlfind ocamlopt -w -a "ref_$p.ml" "main_$p.ml" -o "ref_$p"
     done)
fi

echo "$(stamp) compiling native runtime"
cc=${CC:-gcc}
"$cc" -O2 -c -I"$anf" -o "$work/anf_arena.o" "$anf/anf_arena.c"
"$cc" -O2 -c -I"$here" -I"$anf" -o "$work/rt.o" "$lower/anf_lower_rt.c"
"$cc" -O2 -c -I"$here" -I"$anf" -o "$work/prims.o" "$lower/anf_prims.c"
"$cc" -O2 -c -I"$anf" -o "$work/native_rt.o" "$here/anf_native_rt.c"
"$cc" -O2 -c -I"$anf" -o "$work/driver.o" "$lower/driver.c"

big_stack=${ANF_STACK_KB:-1048576}
best_ms() {
  local best=
  for _ in 1 2 3; do
    local t0 t1
    t0=$(date +%s%N); "$@" >/dev/null 2>&1; t1=$(date +%s%N)
    local ms=$(((t1 - t0) / 1000000))
    [[ -z $best || $ms -lt $best ]] && best=$ms
  done
  echo "$best"
}

bad=0
printf '%-10s %9s %9s %8s %8s %8s %8s %s\n' program asm-lines out-bytes gcs stress-gcs sfi-ms ocaml-ms verdict
for p in $programs; do
  ir=$(ls "$work"/t/*."${p}_out.ir" 2>/dev/null | head -1)
  if [[ -z $ir ]]; then echo "$p: no λANF"; bad=$((bad + 1)); continue; fi
  if ! "$lower/anf-lower" --native-sfi "$ir" >"$work/$p.s" 2>"$work/$p.lower.err"; then
    echo "$p: anf-lower refuses: $(cat "$work/$p.lower.err")"; bad=$((bad + 1)); continue
  fi
  if ! as -o "$work/$p.o" "$work/$p.s" 2>"$work/$p.as.err"; then
    echo "$p: as failed: $(head -n 5 "$work/$p.as.err")"; bad=$((bad + 1)); continue
  fi
  "$cc" -o "$work/$p" "$work/driver.o" "$work/rt.o" "$work/prims.o" "$work/anf_arena.o" "$work/native_rt.o" "$work/$p.o"
  (ulimit -s "$big_stack"; "$work/t/ref_$p" >"$work/$p.ref")
  verdict=same
  (ulimit -s "$big_stack"; ANF_SLAB=2147483648 "$work/$p" >"$work/$p.out" 2>"$work/$p.err") || verdict="EXIT $?"
  cmp -s "$work/$p.out" "$work/$p.ref" || verdict="DIFFER"
  (ulimit -s "$big_stack"; ANF_SLAB=2147483648 ANF_NURSERY=$stress "$work/$p" >"$work/$p.stress.out" 2>"$work/$p.stress.err") ||
    verdict="$verdict, stress EXIT $?"
  cmp -s "$work/$p.stress.out" "$work/$p.ref" || verdict="$verdict, stress DIFFER"
  [[ $verdict == same ]] || bad=$((bad + 1))
  sfi_ms=$(ulimit -s "$big_stack"; ANF_SLAB=2147483648 best_ms "$work/$p")
  ocaml_ms=$(ulimit -s "$big_stack"; best_ms "$work/t/ref_$p")
  printf '%-10s %9s %9s %8s %8s %8s %8s %s\n' "$p" \
    "$(wc -l <"$work/$p.s")" "$(wc -c <"$work/$p.ref")" \
    "$(sed -n 's/^anf: \([0-9]*\) minor.*/\1/p' "$work/$p.err")" \
    "$(sed -n 's/^anf: \([0-9]*\) minor.*/\1/p' "$work/$p.stress.err")" "$sfi_ms" "$ocaml_ms" "$verdict"
done
echo "$(stamp) $bad of $(echo $programs | wc -w) programs differ or fail"
exit $((bad > 0))

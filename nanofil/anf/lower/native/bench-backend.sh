#!/usr/bin/env bash
# Build the full Gallina backend (nanofil/anf/backend) through AnfNative.v
# (--native-sfi), verify 100% parity on all 162 fixture runs (default + 4096-word
# stress nursery), and benchmark rx.ir (and any ANF_BENCH files) pinned to core 0
# interleaved against ocamlopt (nanofil-backend).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
lower=$(cd "$here/.." && pwd)
anf=$(cd "$lower/.." && pwd)
nanofil=$(cd "$anf/.." && pwd)
be="$anf/backend"
backend=${NANOFIL_BACKEND:-$nanofil/rocq/backend/nanofil-backend}
stress=${ANF_STRESS_NURSERY:-4096}
work=${ANF_WORK:-/tmp/anf-sfi-backend-work}
mkdir -p "$work/t"
echo "work: $work"
stamp() { date -u +%H:%M:%S; }

if [[ ! -x "$backend" ]]; then
  echo "$(stamp) building OCaml nanofil-backend"
  make -C "$nanofil/rocq/backend" -j"${NIX_BUILD_CORES:-16}" >"$work/backend.log"
fi
make -C "$nanofil/rocq/backend" -j"${NIX_BUILD_CORES:-16}" Compile.vo Layout.vo Asm.vo IrText.vo NfbTerm.vo Encode.vo Elf.vo \
  ../theories/core/Maps.vo >>"$work/backend.log"
make -C "$lower" >"$work/anf-lower.log"

if [[ ! -f "$work/t/AnfBackend.Drive.run.ir" ]]; then
  echo "$(stamp) tapping the Gallina backend to λANF"
  cp "$lower/Prims.v" "$anf/rx/Rx.v" "$be"/{Drive,Tap}.v "$work/t/"
  flags=(-w -all -R "$nanofil/rocq/theories" Nanofil -R "$nanofil/rocq/backend" Backend -R . AnfBackend)
  t0=$SECONDS
  (cd "$work/t" && rocq compile "${flags[@]}" Prims.v && rocq compile "${flags[@]}" Rx.v &&
     rocq compile "${flags[@]}" Drive.v && rocq compile "${flags[@]}" Tap.v)
  echo "$(stamp) tapped in $((SECONDS - t0)) s"
fi

ulimit -s "${ANF_STACK_KB:-1048576}"

echo "$(stamp) lowering backend with --native-sfi"
t0=$SECONDS
"$lower/anf-lower" --native-sfi "$work/t/AnfBackend.Drive.run.ir" >"$work/backend-sfi.s" 2>"$work/lower.err"
echo "$(stamp) lowered in $((SECONDS - t0)) s: $(cat "$work/lower.err") ($(wc -l <"$work/backend-sfi.s") asm lines)"

t0=$SECONDS
as -o "$work/backend-sfi.o" "$work/backend-sfi.s"
cc=${CC:-gcc}
"$cc" -O2 -c -I"$anf" -o "$work/anf_arena.o" "$anf/anf_arena.c"
"$cc" -O2 -c -I"$here" -I"$anf" -o "$work/rt.o" "$lower/anf_lower_rt.c"
"$cc" -O2 -c -I"$here" -I"$anf" -o "$work/prims.o" "$lower/anf_prims.c"
"$cc" -O2 -c -I"$anf" -o "$work/native_rt.o" "$here/anf_native_rt.c"
"$cc" -O2 -c -I"$anf" -o "$work/driver.o" "$be/driver.c"
"$cc" -o "$work/anf-backend-sfi" "$work/driver.o" "$work/rt.o" "$work/prims.o" "$work/anf_arena.o" "$work/native_rt.o" "$work/backend-sfi.o"
echo "$(stamp) assembled and linked in $((SECONDS - t0)) s"

ulimit -s "${ANF_STACK_KB:-1048576}"

shopt -s nullglob
fixtures=("$nanofil"/tests/filc/*.ir "$nanofil"/rocq/backend/tests/{edge,pizlonate,compile,promote,regs}/*.ir)
bad=0 runs=0
for f in "${fixtures[@]}"; do
  for cmd in compile compile-promoted compile-allocated; do
    runs=$((runs + 1))
    ref_status=0 status=0 stress_status=0
    "$backend" "$cmd" "$f" >"$work/ref.out" 2>"$work/ref.err" || ref_status=$?
    ANF_SLAB=2147483648 "$work/anf-backend-sfi" "$cmd" "$f" >"$work/sfi.out" 2>"$work/sfi.err" || status=$?
    ANF_SLAB=2147483648 ANF_NURSERY=$stress "$work/anf-backend-sfi" "$cmd" "$f" >"$work/stress.out" 2>/dev/null || stress_status=$?
    why=
    [[ $status == "$ref_status" ]] || why="$why status $status, not $ref_status;"
    cmp -s "$work/sfi.out" "$work/ref.out" || why="$why output differs;"
    cmp -s "$work/sfi.err" "$work/ref.err" || why="$why stderr differs;"
    [[ $stress_status == "$ref_status" ]] || why="$why stress status $stress_status;"
    cmp -s "$work/stress.out" "$work/ref.out" || why="$why stress output differs;"
    if [[ -n $why ]]; then
      bad=$((bad + 1))
      echo "DIFFER $cmd ${f#"$nanofil"/}:$why $(head -c 300 "$work/sfi.err")"
    fi
  done
done
echo "$(stamp) $bad of $runs runs ($((runs / 3)) fixtures) differ"
exit $((bad > 0))

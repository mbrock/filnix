#!/usr/bin/env bash
# Test SfiWasm.v (`anf-lower --wasm`) on the 14 lower-gate programs against ocamlopt
# reference outputs under both default and 256-word stress nurseries.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
lower=$(cd "$here/.." && pwd)
anf=$(cd "$lower/.." && pwd)
nanofil=$(cd "$anf/.." && pwd)
stress=${ANF_STRESS_NURSERY:-256}
big_stack=${ANF_STACK_KB:-1048576}
node_stack=${ANF_NODE_STACK_KB:-131072}
programs=${ANF_PROGRAMS:-demo1 demo2 list_sum vs_easy vs_hard binom color clos rec_clos rec_clos2 sha_fast order asm selftest}
work=${ANF_WORK:-/tmp/anf-sfi-lower-work}
out_dir=${ANF_WASM_WORK:-/tmp/anf-wasm-lower-work}
mkdir -p "$out_dir"
stamp() { date -u +%H:%M:%S; }

make -C "$lower" -j8 backend >"$out_dir/backend.log"
make -C "$lower" -j8 anf-lower >"$out_dir/anf-lower.log"

have_validate=0
if command -v wasm-validate >/dev/null 2>&1; then
  have_validate=1
fi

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
printf '%-10s %9s %9s %8s %8s %8s %8s %s\n' program wasm-bytes out-bytes gcs stress-gcs wasm-ms ocaml-ms verdict
for p in $programs; do
  ir=$(ls "$work"/t/*."${p}_out.ir" 2>/dev/null | head -1 || true)
  ref="$work/$p.ref"
  if [[ -z $ir ]]; then echo "$p: no tapped .ir in $work/t"; bad=$((bad + 1)); continue; fi
  if [[ ! -f $ref ]]; then echo "$p: no reference output $ref"; bad=$((bad + 1)); continue; fi

  if ! "$lower/anf-lower" --wasm "$ir" "$out_dir/$p.wasm" 2>"$out_dir/$p.lower.err"; then
    echo "$p: anf-lower --wasm failed: $(cat "$out_dir/$p.lower.err")"; bad=$((bad + 1)); continue
  fi

  verdict=same
  if [[ $have_validate -eq 1 ]]; then
    if ! wasm-validate --enable-tail-call "$out_dir/$p.wasm" 2>"$out_dir/$p.val.err"; then
      verdict="INVALID($(head -n 1 "$out_dir/$p.val.err"))"
    fi
  fi

  if [[ $verdict == same ]]; then
    (ulimit -s "$big_stack"; node --stack-size="$node_stack" "$here/run_wasm.mjs" "$out_dir/$p.wasm" >"$out_dir/$p.out" 2>"$out_dir/$p.err") || verdict="EXIT $?"
    cmp -s "$out_dir/$p.out" "$ref" || verdict="DIFFER"
    (ulimit -s "$big_stack"; ANF_NURSERY=$stress node --stack-size="$node_stack" "$here/run_wasm.mjs" "$out_dir/$p.wasm" >"$out_dir/$p.stress.out" 2>"$out_dir/$p.stress.err") ||
      verdict="$verdict, stress EXIT $?"
    cmp -s "$out_dir/$p.stress.out" "$ref" || verdict="$verdict, stress DIFFER"
  fi

  [[ $verdict == same ]] || bad=$((bad + 1))
  wasm_ms=$(ulimit -s "$big_stack"; best_ms node --stack-size="$node_stack" "$here/run_wasm.mjs" "$out_dir/$p.wasm")
  ocaml_ms=-
  if [[ -x "$work/t/ref_$p" ]]; then
    ocaml_ms=$(ulimit -s "$big_stack"; best_ms "$work/t/ref_$p")
  fi
  printf '%-10s %9s %9s %8s %8s %8s %8s %s\n' "$p" \
    "$(wc -c <"$out_dir/$p.wasm")" "$(wc -c <"$ref")" \
    "$(sed -n 's/^anf: \([0-9]*\) minor.*/\1/p' "$out_dir/$p.err" 2>/dev/null)" \
    "$(sed -n 's/^anf: \([0-9]*\) minor.*/\1/p' "$out_dir/$p.stress.err" 2>/dev/null)" \
    "$wasm_ms" "$ocaml_ms" "$verdict"
done
echo "$(stamp) $bad of $(echo $programs | wc -w) programs differ or fail"
exit $((bad > 0))

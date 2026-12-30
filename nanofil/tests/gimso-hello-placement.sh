#!/usr/bin/env bash
# Run gimso-hello-built.sh TREE ROOT/terms BUILT ROOT first, using the
# allocated image from gimso-hello-image.nix. Then run this script with
# TREE ROOT BUILT NEW_OUTPUT_DIR. Keep both outputs outside the source tree.
set -euo pipefail
tree=${1:?missing compiled Rocq tree}
root=${2:?missing image root}
built=${3:?missing Hello build}
out=${4:?missing new output directory}
tests=$(dirname "$0")
src=$tests/hello-placement
(cd "$root" && sha256sum --quiet -c SHA256SUMS)
sha256sum <"$root/SHA256SUMS" | cmp -s - "$built/image.sha256" || {
  echo 'Hello build and image do not match' >&2
  exit 1
}
mkdir -- "$out"
mkdir "$out/data" "$out/proofs"
python3 "$tests/watch.py" --label hello-lines -- python3 "$src/observe.py" "$root" "$built/objects" "$out/data"
python3 "$src/ranges.py" "$root" "$built/objects" "$out/data/layout.tsv" >"$out/data/FoldRanges.v"
for source in "$src"/*.v.in; do
  name=${source##*/}
  cp "$source" "$out/proofs/${name%.in}"
done

paths=(-R "$tree/theories" Nanofil -R "$tree/backend" Backend -R "$built" Hello
       -Q "$out/data" '' -Q "$out/proofs" '')
compile() {
  python3 "$tests/watch.py" --label "${1##*/}" --timeout 1800 -- \
    rocq c -q -w -abstract-large-number "${paths[@]}" "$1" </dev/null
}
for file in "$out"/data/Offsets*.v "$out"/data/{Observed,FoldRanges}.v; do
  compile "$file"
done
proofs() {
  for name; do compile "$out/proofs/$name.v"; done
}
proofs Owners OwnerProof & owners=$!
proofs ImageMiss ReplayDirect AllLines
proofs LabelCheck LocalSymbols & labels=$!
proofs Routes Bridge
proofs HelloFold & folds=$!
wait "$labels"
proofs HelloFiles
wait "$owners"
wait "$folds"
proofs Controls
proofs HelloPlacement | tee "$out/placement.log"
# An unrelated closed lemma in the same file cannot answer this query.
printf 'Require HelloPlacement.\nPrint Assumptions HelloPlacement.placement.\n' >"$out/Closure.v"
rocq repl -q "${paths[@]}" -batch -l "$out/Closure.v" 2>&1 | tee "$out/closure.log"
diff -u <(echo 'Closed under the global context') "$out/closure.log"

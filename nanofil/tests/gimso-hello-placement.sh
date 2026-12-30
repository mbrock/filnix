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
python3 -B "$tests/gimso-hello-origins.py" "$root/bin/hello" "$built/HelloOffsets.v" >"$out/data/OriginBytes.v"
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
tables() {
  for file; do compile "$file"; done
}
tables "$out"/data/Bytes*.v "$out"/data/Widths.v & widths=$!
tables "$out"/data/Offsets*.v "$out"/data/{Observed,Certificates,FoldRanges,GetterData,OriginBytes}.v
wait "$widths"
proofs() {
  for name; do compile "$out/proofs/$name.v"; done
}
proofs Owners OwnerProof & owners=$!
proofs WidthControl & control=$!
proofs ImageMiss ReplayDirect AllLines
proofs LabelCheck LocalSymbols & labels=$!
proofs Routes Bridge
proofs GetterAgreement & getters=$!
proofs HelloFold & folds=$!
wait "$labels"
proofs HelloFiles HelloBuilt
proofs HelloBytes & bytes=$!
wait "$owners"
proofs Decisions Declarations & declarations=$!
wait "$folds"
wait "$control"
proofs Controls
proofs HelloPlacement | tee "$out/placement.log"
wait "$getters"
proofs HelloTargets RouteChecks CopyChecks HelloLinks HelloImports HelloBindings & routes=$!
proofs OriginCheck PlanCompare & plans=$!
proofs Archive
wait "$declarations"
proofs Ordinary HelloLinked | tee "$out/linkage.log"
proofs Joint & joint=$!
wait "$routes"
proofs EntryCheck HelloEntries HelloDirect & direct=$!
proofs CompiledKeys FastWord & keys=$!
proofs PacketCheck & packets=$!
proofs FreeCalls Census HelloFree & free=$!
proofs HelloOrdinary HelloValues
proofs ServiceCheck HelloServices & services=$!
wait "$plans"
proofs HelloOrigins OriginMemory
wait "$joint"
wait "$keys"
proofs JointCheck JointMove & combined=$!
proofs OriginJoint
wait "$direct"
wait "$packets"
proofs HelloFast HelloPacketEntry
wait "$combined"
wait "$services"
wait "$free"
wait "$bytes"
# An unrelated closed lemma in the same file cannot answer this query.
closed() {
  printf 'Require %s.\nPrint Assumptions %s.%s.\n' "$1" "$1" "$2" >"$out/Closure.v"
  rocq repl -q "${paths[@]}" -batch -l "$out/Closure.v" 2>&1 | tee "$out/$3"
  diff -u <(echo 'Closed under the global context') "$out/$3"
}
closed HelloBytes continuation continuation.log
closed HelloBuilt built_at built.log
closed HelloLinks private_copies private.log
closed HelloLinks environments_at environments.log
closed HelloLinks outside outside.log
closed HelloImports resolves resolves.log
closed HelloBindings agreement agreement.log
closed HelloDirect direct direct-entry.log
closed FastWord fast_word fast-word.log
closed HelloFast indirect indirect-entry.log
closed HelloFast import_entry import-entry.log
closed HelloEntries generic generic-entry.log
closed HelloPacketEntry packet_entry packet-entry.log
closed JointMove library_entry combined-entry.log
closed HelloPlacement placement closure.log
closed HelloTargets targets_at targets.log
closed RouteChecks checked_at checked.log
closed HelloOrdinary ordinary ordinary-getters.log
closed HelloValues values values.log
closed HelloServices services_on services.log
closed HelloLinked linked linked.log
closed HelloLinked placement_at placement-at.log
closed HelloLinked unchanged_helper helper.log
closed Archive unchanged relocation.log
closed Archive exclusive archive.log
closed Decisions changed_override override.log
closed Joint joint joint.log
closed HelloFree external_free free.log
closed Census missing missing-free.log
closed Joint library_entry library-entry.log
closed Joint two_entries library-examples.log
closed Joint wrong_target library-control.log
closed Joint alignment alignment.log
closed Joint unaligned alignment-control.log
closed HelloOrigins links origin-links.log
closed HelloOrigins both origin-rows.log
closed OriginJoint joint origin-joint.log
closed OriginJoint disagreement origin-control.log
closed OriginMemory contents origin-memory.log
closed PlanCompare controls origin-mutations.log

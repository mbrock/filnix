#!/usr/bin/env bash
# Two modules can give their lemmas the same name. The second lemma
# must never hide an assumption that the first uses through an import.
set -euo pipefail
gate=$(cd "$(dirname "$0")"/.. && pwd)/closed.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cat > Bridge.v <<'EOF'
From Stdlib Require Import Logic.Classical_Prop.
Definition decide (P : Prop) : P \/ ~ P := classic P.
EOF
cat > Dependent.v <<'EOF'
From Backend Require Bridge.
Lemma shared (P : Prop) : P \/ ~ P.
Proof. exact (Bridge.decide P). Qed.
EOF
cat > Independent.v <<'EOF'
Lemma shared : True.
Proof. exact I. Qed.
EOF
cp Independent.v Other.v
for m in Bridge Dependent Independent Other; do
    rocq compile -q -R . Backend "$m.v"
done
sh "$gate" 'Other Independent' -R . Backend
for batch in 'Dependent Independent' 'Independent Dependent'; do
    if sh "$gate" "$batch" -R . Backend >log 2>&1; then
        echo "backend: accepted an open proof in $batch" >&2
        exit 1
    fi
    grep -Fq 'Dependent.shared' log
    grep -Fq 'classic' log
done
echo "backend: proof batches detect transitive assumptions in either import order"

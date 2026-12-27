#!/usr/bin/env bash
# Run after sourcing env.sh. Exercise cold open, transitive reload, failed
# imports, and scratch-only edits through the same CLI that an author uses.
set -euo pipefail
rq=$(cd "$(dirname "$0")" && pwd)/rq
work=$(mktemp -d)
export RQ_DIR=$work/sessions
trap '"$rq" stop all >/dev/null; rm -rf "$work"' EXIT
mkdir -p "$work/src/shared" "$work/cache"
if [[ -e $PE_CACHE/rq-worker ]]; then
    ln -s "$(realpath "$PE_CACHE/rq-worker")" "$work/cache/rq-worker"
    touch -hr "$PE_CACHE/rq-worker" "$work/cache/rq-worker"
fi
export PE_CACHE=$work/cache
export RQ_CACHE=$work/cache
cat > "$work/src/shared/Base.v" <<'EOF'
Definition value := 1.
Lemma opaque_proof : False.
Proof. exact I. Qed.
EOF
echo 'From Glibc Require Import Base. Definition seen := value.' > "$work/src/Mid.v"
echo 'From Glibc Require Import Mid. Goal seen = 1. Proof. reflexivity. Qed.' > "$work/src/Leaf.v"
echo 'Definition broken := true + 1.' > "$work/src/Unrelated.v"

"$rq" verify --tree "$work/src" Leaf.v
if "$rq" verify --tree "$work/src" shared/Base.v; then echo "verify skipped the target proof" >&2; exit 1; fi
"$rq" open --tree "$work/src" Leaf.v
# A second author can leave a source unfinished between edits. Rocq's
# dependency lexer rejects the trailing brace at EOF in this example.
echo 'Goal True. Proof. { exact I. }' > "$work/src/Draft.v"
if rocq dep -vos "$work/src/Draft.v" > /dev/null 2>&1; then
    echo "expected a dependency lexer error in the fixture" >&2
    exit 1
fi
"$rq" verify --tree "$work/src" Leaf.v
reply=$("$rq" reload R1 --json)
python3 -c 'import json,sys; r=json.loads(sys.argv[1]); assert r["reused"] > 0 and not r["committed"] and "restarted_for" not in r, r' "$reply"
"$rq" step R1 -e 'Definition scratch := 3.'
sed -i 's/value := 1/value := 2/' "$work/src/shared/Base.v"
if "$rq" reload R1; then echo "reload accepted a proof of the old value" >&2; exit 1; fi
grep -Fq 'Definition scratch := 3.' "$RQ_DIR/R1/dropped.v"
sed -i 's/seen = 1/seen = 2/' "$work/src/Leaf.v"
"$rq" reload R1
echo 'Definition value := missing_name.' > "$work/src/shared/Base.v"
if "$rq" reload R1; then echo "reload accepted a broken import" >&2; exit 1; fi
echo 'Definition value := 2.' > "$work/src/shared/Base.v"
"$rq" reload R1
cp "$work/src/Draft.v" "$work/src/shared/Base.v"
if "$rq" reload R1 > "$work/error" 2>&1; then
    echo "reload reused a stale interface for a syntactically broken import" >&2
    exit 1
fi
grep -q 'shared/Base.v' "$work/error"
if "$rq" verify --tree "$work/src" Draft.v > "$work/error" 2>&1; then
    echo "verify ignored a syntax error in the target" >&2
    exit 1
fi
grep -q 'Draft.v' "$work/error"
echo 'Definition value := 2.' > "$work/src/shared/Base.v"
"$rq" reload R1
[ -z "$(find "$work/src" \( -name '*.vos' -o -name '*.vo' \) -print -quit)" ]

# The compiler has read the import when a second author saves it. Force
# the old output to be newer than that edit, so make alone cannot recover.
mkdir -p "$work/racing" "$work/bin"
echo 'Definition fresh := 2.' > "$work/racing/New.v"
echo 'Definition observed := 1.' > "$work/racing/Source.v"
echo 'From Glibc Require Import Source. Definition again := observed.' > "$work/racing/Bridge.v"
echo 'From Glibc Require Import Bridge. Goal again = 2. Proof. reflexivity. Qed.' > "$work/racing/Read.v"
cat > "$work/bin/rocq" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
"$REAL_ROCQ" "$@"
if [[ $1 = c && ${!#} = */Source.v && (! -e $EDITED || -n ${KEEP_EDITING:-}) ]]; then
    echo 'From Glibc Require Import New. Definition observed := fresh.' > "${!#}"
    touch "$EDITED"
    while [[ $1 != -o ]]; do shift; done
    touch "$2"
fi
EOF
chmod +x "$work/bin/rocq"
(
    export REAL_ROCQ=$(command -v rocq) EDITED="$work/saved"
    export PATH="$work/bin:$PATH"
    "$rq" verify --tree "$work/racing" Read.v
    test -e "$EDITED"
    "$rq" verify --tree "$work/racing" Read.v
    touch "$work/racing/Source.v"
    if KEEP_EDITING=1 "$rq" verify --tree "$work/racing" Read.v >"$work/churn" 2>&1; then
        echo "verify published a repeatedly changing source" >&2
        exit 1
    fi
    grep -q 'kept changing during compilation' "$work/churn"
    "$rq" verify --tree "$work/racing" Read.v
)

# Standalone multi-root project with _RocqProject and no PE_MODEL or PE_CACHE.
mkdir -p "$work/standalone/lib" "$work/standalone/app"
cat > "$work/standalone/lib/Lib.v" <<'EOF'
Definition answer := 42.
EOF
cat > "$work/standalone/app/_RocqProject" <<'EOF'
-R ../lib Lib
-R . App
EOF
cat > "$work/standalone/app/Main.v" <<'EOF'
From Lib Require Import Lib.
Lemma check_answer : answer = 42.
Proof. reflexivity. Qed.
EOF
env -u PE_MODEL -u PE_CACHE RQ_CACHE="$work/standalone-cache" "$rq" verify "$work/standalone/app/Main.v"
sid=$(env -u PE_MODEL -u PE_CACHE RQ_CACHE="$work/standalone-cache" "$rq" open "$work/standalone/app/Main.v" --theorem check_answer --json | python3 -c 'import json,sys; print(json.load(sys.stdin)["session"])')
env -u PE_MODEL -u PE_CACHE RQ_CACHE="$work/standalone-cache" "$rq" step "$sid" -e 'reflexivity.'
env -u PE_MODEL -u PE_CACHE RQ_CACHE="$work/standalone-cache" "$rq" check "$sid"
env -u PE_MODEL -u PE_CACHE RQ_CACHE="$work/standalone-cache" "$rq" stop "$sid" >/dev/null
# Explicit -R/-Q flags without a project file.
rm -f "$work/standalone/app/_RocqProject"
env -u PE_MODEL -u PE_CACHE RQ_CACHE="$work/standalone-cache" "$rq" verify -Q "$work/standalone/lib" Lib -R "$work/standalone/app" App "$work/standalone/app/Main.v"
# Explicit --namespace override on a standalone tree.
mkdir -p "$work/custom"
echo 'Definition k := 7.' > "$work/custom/A.v"
echo 'From Custom Require Import A. Goal k = 7. Proof. reflexivity. Qed.' > "$work/custom/B.v"
env -u PE_MODEL -u PE_CACHE RQ_CACHE="$work/standalone-cache" "$rq" verify --tree "$work/custom" --namespace Custom B.v
[ -z "$(find "$work/standalone" "$work/custom" \( -name '*.vos' -o -name '*.vo' \) -print -quit)" ]

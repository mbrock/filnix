#!/bin/sh
# Rocq must find no open assumptions for any public proof in the batch.
# Make passes an optional namespace, module names and Rocq load paths.
set -eu
namespace=Backend
if [ "$1" = --namespace ]; then
    namespace=$2
    shift 2
fi
modules=$1
shift
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
source="$tmp/Closed.v"
output="$tmp/output"

# Avoid name clashes between modules that use the same theorem name.
printf 'From %s Require %s.\n' "$namespace" "$modules" > "$source"
for m in $modules; do
    awk -v m="$m" -v ns="$namespace" '
        /^(Theorem|Lemma|Corollary|Example|Proposition|Fact|Remark)[[:space:]]/ {
            sub(/:.*/, "", $2)
            print "Print Assumptions " ns "." m "." $2 "."
            count++
        }
        END { if (!count) exit 1 }
    ' "$m.v" >> "$source" || {
        echo "backend: could not read proof names in $m.v" >&2
        exit 1
    }
done

# Batch mode exits on a failed command. An open assumption does not
# fail the command, so insist on one closed result for each query.
if ! rocq repl -q "$@" -batch -l "$source" > "$output" 2>&1; then
    cat "$output" >&2
    exit 1
fi
awk '
    NR == FNR { if ($1 == "Print") name[++expected] = $3; next }
    $0 == "Closed under the global context" { closed++; next }
    !bad { print "backend: unexpected result for " name[closed + 1]; bad = 1 }
    { print }
    END {
        if (closed != expected)
            print "backend: closed " (closed+0) " of " expected " proofs"
        if (bad || closed != expected) exit 1
    }
' "$source" "$output" >&2

#!/usr/bin/env bash
# On demand, with the same Rocq tree and Hello gate terms as gimso-hello.sh:
#   gimso-hello-built.sh ROCQ_TREE HELLO_TERMS NEW_OUTPUT_DIR [ELF_ROOT]
# Keep the output outside the source tree. With -R NEW_OUTPUT_DIR Hello,
# `From Hello Require Inpropername.` exposes Inpropername.source, listing,
# decoded, valid, plain and compiled. The collector supplies environment_of.
# For the ELF check, use ROOT/terms and ROOT from gimso-hello-image.nix.
# Rocq checks each listing before it checks Hello.HelloOffsets.
set -euo pipefail
tree=${1:?missing compiled Rocq tree}
terms=${2:?missing Hello terms directory}
out=${3:?missing new output directory}
image=${4-}
tests=$(dirname "$0")
mkdir -- "$out"

# File numbers are positions in this manifest, not compilation order. Include
# the three data-only objects but omit unused members of the gnulib archive.
for object in libhello_a-{quotearg,mbsstr,c-ctype,propername,version-etc} hello \
  libhello_a-{trim,striconv,mbslen,xmalloc,mbsrtowcs,closeout,ialloc,progname,xstriconv,malloca,mbrtoc32,mbchar} \
  libhello_a-{setlocale_null-unlocked,mbrtowc,c-strcasecmp,close-stream,xalloc-die,hard-locale,localcharset,strnlen1,setlocale_null} \
  libhello_a-{memeq,streq,version-etc-fsf,mbszero,c32isspace,c32isalnum,c32isprint,c32iscntrl,c32width,exitfail,mbsrtowcs-state}; do
  inputs=("$terms"/*-"$object".o.terms)
  if [[ ${#inputs[@]} != 1 || ! -f ${inputs[0]} ]]; then
    echo "Expected one $object input" >&2
    exit 1
  fi
  printf '%s\n' "${inputs[0]##*/}"
done >"$out/objects"

if (( $# >= 4 )); then
  : "${image:?missing Hello image root}"
  (cd "$image" && sha256sum --quiet -c SHA256SUMS)
  while IFS= read -r file; do
    cmp "$terms/$file" "$image/terms/$file"
  done <"$out/objects"
  python3 "$tests/watch.py" --label hello-offsets -- \
    python3 "$tests/gimso-hello-offsets.py" "$terms" "$image" "$out"
fi

compile() {
  python3 "$tests/watch.py" --label "$1" --timeout 1800 -- \
    rocq c -q -R "$tree/theories" Nanofil -R "$tree/backend" Backend \
    -R "$out" Hello "$out/$1.v" </dev/null
}

# Reuse the counter's retained-read decision and the Hello selection proof.
{
  sed -n '1,/^From Backend Require Import LocatedAllocation\./p' "$tests/gimso-hello.v.in"
  sed -n '/^Definition retains /,/^Defined\./p' "$tests/gimso-coverage.v.in"
  sed -n '/^Definition plain_reads /,/^Qed\./p' "$tests/gimso-hello.v.in"
  cat <<'EOF'
From Stdlib Require Import ZArith.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler Amd64Labels Gimso.

Definition lines (g : option (list (list (list line)))) :=
  match g with Some os => output_lines os | None => nil end.

(* Share the generated listing between the length and label checks. *)
Definition inspect (g : option (list (list (list line)))) :=
  match g with
  | Some os => let xs := output_lines os in Some (unique_labels xs, Z.of_nat (List.length xs))
  | None => None end.

Lemma compile md : let g := force_pieces (Regs.module_code_allocated md) in
  (exists n, inspect g = Some (true,n)) -> compiles_to_amd64 md (lines g).
Proof.
  unfold compiles_to_amd64. generalize (force_pieces (Regs.module_code_allocated md)).
  intros [os|] [n Check]; [|discriminate].
  unfold inspect in Check. injection Check as Labels _.
  exists os. exact (conj eq_refl (conj eq_refl Labels)).
Qed.
EOF
} >"$out/Check.v"
if [[ -n $image ]]; then
  cat >>"$out/Check.v" <<'EOF'
From Stdlib Require Import Uint63 Ascii.

(* Hash the bytes the assembly printer emits, including tabs and newlines.
   The image manifest separately checks SHA-256 for the linked products. *)
Fixpoint hash_part (h : Uint63.int) (s : string) : Uint63.int :=
  match s with
  | EmptyString => h
  | String c rest => hash_part (h * 257 + Uint63.of_Z (Z.of_N (N_of_ascii c)))%uint63 rest
  end.
Definition fingerprint (xs : list line) :=
  (Z.of_nat (List.length xs), Uint63.to_Z (fold_left hash_part (lines_parts xs) 0%uint63)).
EOF
fi
compile Check

build() {
  local object=${1#*-} name input
  object=${object%.o.terms}
  name=${object#libhello_a-}
  input=In${name//-/}
  swipl "$tests/../rocq/scripts/gallina.pl" --chunk "$input" "$name" tests/gimso-hello-built.sh \
    <"$terms/$1" >"$out/$input.v"
  cat >>"$out/$input.v" <<EOF
From Nanofil Require Import Syntax Transport.
From Backend Require Import LocatedAllocation Amd64Compiled Gimso.
From Hello Require Import Check.

Definition source := match decode_module ${input}_term with Some m => m | None => [] end.
Lemma decoded : match decode_module ${input}_term with Some (_ :: _) => true | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma valid : validated source.
Proof. vm_compute. reflexivity. Qed.
Lemma plain : plain_module source /\\ no_dropped_reads source.
Proof. apply plain_ok. vm_compute. reflexivity. Qed.

Definition listing := lines (force_pieces (Regs.module_code_allocated source)).
Lemma compiled : compiles_to_amd64 source listing.
Proof.
  apply Check.compile. eexists. vm_compute.
  match goal with |- Some (true, ?n) = _ => idtac "$object.o lines:" n end.
  reflexivity.
Qed.
EOF
  if [[ -n $image ]]; then
    python3 - "$image/asm/$object.o.s" >>"$out/$input.v" <<'PY'
import sys
from pathlib import Path

data = Path(sys.argv[1]).read_bytes()
h = 0
for byte in data:
    h = (257 * h + byte) % (1 << 63)
lines = data.count(b'\n')
print(f'Example emitted : fingerprint listing = ({lines}, {h}).')
print('Proof. vm_compute. reflexivity. Qed.')
PY
  fi
  compile "$input"
}

jobs=()
while IFS= read -r file; do
  build "$file" &
  jobs+=("$!")
  if (( ${#jobs[@]} == 4 )); then
    for job in "${jobs[@]}"; do wait "$job"; done
    jobs=()
  fi
done <"$out/objects"
for job in "${jobs[@]}"; do wait "$job"; done

if [[ -n $image ]]; then
  compile HelloOffsets
  # Placement must read the same executable, listings and linker map.
  sha256sum <"$image/SHA256SUMS" >"$out/image.sha256"
fi

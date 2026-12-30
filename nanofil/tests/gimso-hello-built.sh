#!/usr/bin/env bash
# On demand, with the same Rocq tree and Hello gate terms as gimso-hello.sh:
#   gimso-hello-built.sh ROCQ_TREE HELLO_TERMS NEW_OUTPUT_DIR
# Keep the output outside the source tree. With -R NEW_OUTPUT_DIR Hello,
# `From Hello Require Inpropername.` exposes Inpropername.source, listing,
# decoded, valid, plain and compiled. The collector supplies environment_of.
set -euo pipefail
tree=${1:?missing compiled Rocq tree}
terms=${2:?missing Hello terms directory}
out=${3:?missing new output directory}
tests=$(dirname "$0")
mkdir -- "$out"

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
compile Check

build() {
  local object=$1 name input
  local inputs=("$terms"/*-"$object".o.terms)
  if [[ ${#inputs[@]} != 1 || ! -f ${inputs[0]} ]]; then
    echo "Expected one $object input" >&2
    return 1
  fi
  name=${object#libhello_a-}
  input=In${name//-/}
  swipl "$tests/../rocq/scripts/gallina.pl" --chunk "$input" "$name" tests/gimso-hello-built.sh \
    <"${inputs[0]}" >"$out/$input.v"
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
  compile "$input"
}

# The linked image includes three data-only objects. The gate also contains
# unused archive members, so enumerating every .terms file would overcount.
jobs=()
for object in hello libhello_a-{quotearg,mbsstr,c-ctype,propername,version-etc,trim,striconv,mbslen,xmalloc} \
  libhello_a-{mbsrtowcs,closeout,ialloc,progname,xstriconv,malloca,mbrtoc32,mbchar,setlocale_null-unlocked} \
  libhello_a-{mbrtowc,c-strcasecmp,close-stream,xalloc-die,hard-locale,localcharset,strnlen1,setlocale_null} \
  libhello_a-{memeq,streq,version-etc-fsf,mbszero,c32isspace,c32isalnum,c32isprint,c32iscntrl,c32width,exitfail,mbsrtowcs-state}; do
  build "$object" &
  jobs+=("$!")
  if (( ${#jobs[@]} == 4 )); then
    for job in "${jobs[@]}"; do wait "$job"; done
    jobs=()
  fi
done
for job in "${jobs[@]}"; do wait "$job"; done

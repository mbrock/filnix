(** These examples start with two unchecked IR procedures.
    One stores a four-byte integer inside a thirteen-byte
    local. The other stores a pointer there and reloads
    both its address and its [[lower]] word. The compiler
    pads each array to sixteen bytes.

    We then change one emitted instruction at a time. The
    audit must reject the first access that crosses into
    padding or lacks a prior initialization. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Emit Regs Checks Compile PizlonateEvidenceProof
  Amd64Compiled Amd64AuditInterface Amd64AuditSelected Amd64AuditExamples
  Amd64AuditDiagnostic Amd64AuditLocal Amd64AuditLocalInit Amd64AuditLocalRun
  Amd64AuditLocalCompiler.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Emitted code

    We request the combined check passes and the ordinary
    register allocator. In each example the checker has
    to follow both branches of the local test, including
    the failure call and its following trap. *)

Definition unchecked_local (pair : bool) :=
  let buf := TAtom "buf" in
  let ptr := TAtom "ptr" in
  let x := TAtom "x" in
  let y := TAtom "y" in
  let ops :=
    if pair then [ULocalStorePtr (Tmp ptr) buf 0; ULocalLoadPtr y buf 0]
    else [ULocalStore Ww (Tmp x) buf 8; ULocalLoad y W (LdNarrow Sw) buf 8] in
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom (if pair then "use_pair" else "use_local")) (TAtom "export")
      (RClass (if pair then P else W)) ((P,ptr) :: (if pair then [] else [(W,x)]))
      [mkUBlock (TAtom "start") [] (UCore (LocalAlloc buf 13) :: ops)
        (JRet (Tmp y))])].

Local Open Scope nat_scope.

Definition checked_local_piece pair :=
  let source := unchecked_local pair in
  match compile_allocated_checks CMCombined source, final_module CMCombined source with
  | Pieces ps, Some md =>
      match force_pieces ps with
      | Some outputs => select_entry_for local_helpers 2
          (Amd64AuditLocalCompiler.local_entry 2) md outputs 0
      | None => None
      end
  | _, _ => None
  end.

Example selected_locals :
  map (fun pair => option_map (fun e => local_objects (entry_function e))
    (checked_local_piece pair)) [false;true] =
    [Some [(TAtom "buf",13%Z)]; Some [(TAtom "buf",13%Z)]].
Proof. vm_compute. reflexivity. Qed.

(** ## Changing one instruction

    We ask for the first rejected line. The diagnostic
    checks the same table as the local audit. Its answer
    distinguishes an unsupported instruction from an
    operand whose permission is missing. *)

Local Definition mutation pair pc l :=
  match checked_local_piece pair with
  | Some e =>
      let spec := entry_spec e in
      let code := at_line (entry_code e) pc l in
      let a := bounds spec in
      let cx := context spec in
      diagnose_control code (symbol spec) local_start_row local_weaker
        (local_transfer a code cx) (local_rows 2 a code (symbol spec) cx)
  | None => Some (LengthMismatch 0 0)
  end.

Local Definition address d r := ins "lea" "q" [mem d "rbp";reg r].
Local Definition rejected pc := Some (RejectedLine pc RejectedTransfer).

(** A four-byte write at offset nine ends exactly at the
    declared boundary. Moving it one more byte would write
    into padding. A second mutation redirects it to the
    caller's return word. *)

Example last_four_bytes :
  mutation false 48 (address (-39) "rax") = None /\
  mutation false 48 (address (-38) "rax") = rejected 49 /\
  mutation false 48 (address 8 "rax") = rejected 49.
Proof. vm_compute. repeat split. Qed.

(** The store needs the second word zeroed. We change
    the initializer to write a nonzero value, then add a
    branch that skips the initialization on one path. *)

Example missing_initialization :
  mutation false 24 (ins "mov" "q" [imm 1;mem (-40) "rbp"]) = rejected 49 /\
  mutation false 23 (ins0 "jnz" [sym ".Luse_local.start..1.localok"]) = rejected 49.
Proof. vm_compute. repeat split. Qed.

(** The shadow word must start on a word boundary inside
    its own array. Zeroing only the payload is insufficient.
    The second half of a pointer store needs the payload
    initialization as well. *)

Example both_pointer_words :
  mutation true 47 (address (-47) "rdx") = rejected 50 /\
  mutation true 47 (address (-32) "rdx") = rejected 50 /\
  mutation true 25 (ins "mov" "q" [imm 1;mem (-48) "rbp"]) = rejected 50 /\
  mutation true 23 (ins "mov" "q" [imm 1;mem (-32) "rbp"]) = rejected 52.
Proof. vm_compute. repeat split. Qed.

(** The runtime needs the offset, the size and the static
    diagnostic record in the proper argument registers.
    Even a returning helper must lead directly to a trap. *)

Example reporter_arguments_and_trap :
  mutation false 41 (ins "mov" "q" [reg "rcx";reg "rdi"]) = rejected 44 /\
  mutation false 43 (ins "lea" "q" [rip ".Lother..chk.4.1.1";reg "rdx"]) = rejected 44 /\
  mutation false 45 (ins "mov" "q" [reg "rax";reg "rax"]) = rejected 44.
Proof. vm_compute. repeat split. Qed.

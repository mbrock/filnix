(** The allocated emitter can use a pointer in any of its
    general purpose registers for a raw word load or store.
    A previous [[check]] has already supplied permission. We
    produce the two rows for these instructions directly from
    the incoming facts, even if the load replaces the pointer.

    The first instruction computes the address in [%rax].
    The second uses that register and the home of the value
    being loaded or stored. Both rows use the ordinary ABI
    transfer, including its rules for saving registers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AllocatedHome Amd64EmitLinear.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition word_access need p off value :=
  match need with
  | Read => ALoad value L LdL off (AtValue (Tmp p))
  | Write => AStore Wl off (Tmp value) (AtValue (Tmp p))
  end.

Definition word_site i need p off value :=
  EPlain i (PInst (FReused (word_access need p off value))).

Definition address_line src off :=
  ins "lea" "q" [mem off (hreg64 src);reg "rax"].

Definition data_line need home :=
  match need with
  | Read => ins "mov" "q" [mem 0 "rax";reg (hreg64 home)]
  | Write => ins "mov" "q" [reg (hreg64 home);mem 0 "rax"]
  end.

Lemma selected_word rc b i need p off value src home :
  nm_find p (rc_reg rc) = Some src ->
  nm_find value (rc_reg rc) = Some home ->
  reinst_lines rc b (word_site i need p off value) =
    [address_line src off;data_line need home].
Proof.
  intros Pointer Value. destruct need; cbn [word_site word_access reinst_lines
    rpinst_lines access_place]; rewrite Pointer; cbn [rraw_access rraw_load rraw_store];
    rewrite Value; reflexivity.
Qed.

Definition address_op src off := Lea (mkAddress (home_register src) off) RAX.
Definition data_op need home :=
  match need with
  | Read => Ordinary (ILoad S64 (mkAddress RAX 0) (home_register home))
  | Write => Ordinary (IStore S64 (home_register home) (mkAddress RAX 0))
  end.

Lemma decode_home src off :
  fits_signed S32 off = true ->
  audit_decode (address_line src off) = Some (address_op src off).
Proof.
  intro Fits.
  assert (Addr : memory_operand (mem off (hreg64 src)) =
    Some (mkAddress (home_register src) off)).
  { destruct src; cbn [mem memory_operand]; now rewrite Fits. }
  change (option_map (fun addr => Lea addr RAX) (memory_operand (mem off (hreg64 src))) =
    Some (address_op src off)).
  now rewrite Addr.
Qed.

Lemma decode_data need home :
  audit_decode (data_line need home) = Some (data_op need home).
Proof. destruct need,home; reflexivity. Qed.

(** ## Retaining the earlier permission

    The ABI checker can learn more facts at either instruction.
    We use only the span already present at the start. In particular,
    the proof does not inspect the instructions immediately before
    the address calculation. *)

Lemma learning_preserves a code pc cx k :
  words (learn a code pc cx k) = words k /\
  incl (claims k) (claims (learn a code pc cx k)).
Proof.
  unfold learn, add_claim.
  repeat match goal with
  | |- context [if ?c then _ else _] => destruct c
  | |- context [match ?x with _ => _ end] => destruct x
  end; cbn [words claims]; split; auto using incl_refl, incl_tl.
Qed.

Definition covers_word k src off need :=
  exists start, offset_origin (known_reg (words k) (home_register src)) off = Some start /\
    exists c, In c (claims k) /\ covers start 8 need 1 c = true.

Definition after_address a code cx pc k src off :=
  propagate (address_op src off) None (learn a code pc cx k).

Lemma reuse_permission a code cx pc k src off need home :
  covers_word k src off need ->
  permission a (learn a code (S pc) cx (after_address a code cx pc k src off))
    (data_op need home) = Some None.
Proof.
  intros (start & Address & c & Member & Span).
  destruct (learning_preserves a code pc cx k) as [First Keep].
  set (mid := after_address a code cx pc k src off).
  destruct (learning_preserves a code (S pc) cx mid) as [Second More].
  set (facts := learn a code (S pc) cx mid).
  assert (OriginAt : address_origin (words facts) (mkAddress RAX 0) = Some start).
  { unfold facts. rewrite Second.
    change (offset_origin (offset_origin
      (known_reg (words (learn a code pc cx k)) (home_register src)) off) 0 = Some start).
    now rewrite offset_zero, First. }
  assert (Covered : existsb (covers start 8 need 1) (claims facts) = true).
  { apply existsb_exists. exists c. split; [apply More, Keep|]; assumption. }
  enough (Permit :
    (match address_origin (words facts) (mkAddress RAX 0) with
     | Some p => allow_origin a facts Payload p 8 need 1
     | None => None end = Some None)).
  { destruct need; exact Permit. }
  rewrite OriginAt; destruct start; cbn [allow_origin]; now rewrite Covered.
Qed.

(** ## Two rows from the emitter

    We supply the input row and the row after the address
    calculation. The postcondition describes what the next
    instruction can rely on, including the effect of replacing
    a register on a load. *)

Definition after_data a code cx pc mid need home :=
  propagate (data_op need home) None (learn a code (S pc) cx mid).

Theorem certify_word a code cx rc b i need p off value src home pc k :
  nm_find p (rc_reg rc) = Some src ->
  nm_find value (rc_reg rc) = Some home ->
  fits_signed S32 off = true ->
  covers_word k src off need ->
  let mid := after_address a code cx pc k src off in
  linear_rows (abi_transfer a code cx) pc k
    (reinst_lines rc b (word_site i need p off value)) =
  Some ([Some k;Some mid],after_data a code cx pc mid need home).
Proof.
  intros Pointer Value Fits Covered mid.
  rewrite (selected_word _ _ _ _ _ _ _ _ _ Pointer Value).
  cbn [linear_rows].
  assert (First : line_transfer (abi_transfer a code cx) pc k (address_line src off)
    = Some (mid,[None])).
  { unfold line_transfer. cbn [address_line ins]. rewrite (decode_home _ _ Fits).
    reflexivity. }
  assert (Next : line_transfer (abi_transfer a code cx) (S pc) mid (data_line need home)
    = Some (after_data a code cx pc mid need home,[None])).
  { pose proof (reuse_permission a code cx pc k src off need home Covered) as Permit.
    fold mid in Permit.
    pose proof (decode_data need home) as Decode.
    destruct need; cbn [line_transfer data_line ins] in Decode |- *; rewrite Decode;
      unfold abi_transfer, with_saves, audit_transfer, check_permission;
      rewrite Permit; reflexivity. }
  now rewrite First, Next.
Qed.

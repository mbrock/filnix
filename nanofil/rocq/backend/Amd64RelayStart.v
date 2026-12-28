(** We follow the native prologue to the start
    of the relay loop. Both frame layouts save
    the lower bound in a slot and keep the
    address in RBX. The loop reloads the lower
    bound before each guard. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64CopyStart Amd64CountedNative Amd64FipStoreExit Amd64Overlay Amd64RelayFuse
  Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard
  Amd64RelayPositions Amd64RelayPrepared.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_saves (inline : bool) :=
  let off := if inline then -24 else -16 in
  [Ordinary (IStore S64 RBX (mkAddress RBP (off - 16)));
   Ordinary (IStore S64 R12 (mkAddress RBP (off - 24)));
   Ordinary (IStore S64 RDI (mkAddress RBP off));
   clear_status;
   Ordinary (IStore S64 RAX (mkAddress RBP (off - 32)));
   Ordinary (ILoad S64 (mkAddress RDI 16) RAX);
   Ordinary (IStore S64 RAX (mkAddress RBP (off - 56)));
   Rip copy_origin RAX;
   Ordinary (IStore S64 RAX (mkAddress RBP (off - 48)));
   Lea (mkAddress RBP (off - 56)) RAX;
   Ordinary (IStore S64 RAX (mkAddress RDI 16));
   Ordinary (IMov S64 (SReg RDX) RBX);
   Ordinary (IStore S64 RCX (mkAddress RBP (relay_lower_slot inline)))].

Lemma relay_save inline d side ws w rt hs :
  checked_relay inline d side ws w rt -> copy_linked rt ->
  exists v, walk rt hs (relay_listing inline d side ws) 0 5 (initial w) [] 18 23 v /\
    same_payload w v /\ get_reg S64 R8 v = copy_input w.
Proof.
  intros Checked Linked.
  refine (counted_save _ _ (relay_saves inline) _ _ _ (relay_prepared _ _ _ _ _ _ Checked)
    (relay_begin inline d side ws w rt hs) _ _ _ _ eq_refl).
  - change (24 <= 104). lia.
  - destruct inline; vm_compute; reflexivity.
  - destruct inline; vm_compute; reflexivity.
  - repeat constructor. exact Linked.
Qed.

Theorem relay_enter inline d side ws w rt hs :
  checked_relay inline d side ws w rt -> copy_linked rt ->
  exists v, walk rt hs (relay_listing inline d side ws) 0 5 (initial w) [] 19 26 v /\
    same_payload w v /\ get_reg S64 R12 v = copy_input w.
Proof.
  intros Checked Linked.
  refine (counted_bind _ _ _ _ _ _ (relay_save _ _ _ _ _ _ hs Checked Linked) _ _ _).
  all: destruct inline; vm_compute; reflexivity.
Qed.

Definition relay_lower_op inline :=
  Ordinary (ILoad S64 (mkAddress RBP (relay_lower_slot inline)) RCX).

Definition relay_load_ops inline :=
  [Ordinary (IMov S64 (SReg RBX) RAX);relay_lower_op inline].

Lemma relay_reload_read inline d side ws w rt hs tick v :
  checked_relay inline d side ws w rt -> relay_seen inline d side ws w rt hs tick 26 v ->
  exists u, walk rt hs (relay_listing inline d side ws) tick 26 v [] (tick + 2) 28 u /\
    keeps_payload w v u /\ get_reg S64 R12 u = get_reg S64 R12 v /\
    holds_all relay_bounds w (relay_ready inline) u.
Proof.
  intros Checked Seen.
  assert (Load : decoded_at (relay_listing inline d side ws) 26 (relay_load_ops inline)).
  { apply decoded_range_at. destruct inline; vm_compute; reflexivity. }
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ (relay_prepared _ _ _ _ _ _ Checked)
    Seen Load ltac:(repeat constructor)) as (u & Reload & Bytes & Regs).
  exists u. split; [exact Reload|]. split; [exact Bytes|]. split; [exact (Regs R12 eq_refl)|].
  exact (relay_read_known _ _ _ _ _ _ _ _ _ Checked (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Reload Seen)).
Qed.


(** ## Moving from the load to the store

    The loaded word stays in R10 through the
    address calculation. The checker supplies
    the new address in RAX, including when
    the addition wraps. *)

Definition relay_shift_ops (inline : bool) d :=
  if inline then relay_load_ops true
  else [relay_sum_op d; Ordinary (IMov S64 (SReg R11) RAX);relay_lower_op false].

Lemma relay_shift_decoded inline d side ws :
  -2147483648 <= d <= 2147483647 ->
  decoded_at (relay_listing inline d side ws) 38 (relay_shift_ops inline d).
Proof.
  intro Fits. apply decoded_range_at. unfold decoded_range.
  assert (At : firstn (List.length (relay_shift_ops inline d))
    (skipn 38 (relay_listing inline d side ws)) = relay_next inline d).
  { destruct inline; vm_compute; reflexivity. }
  rewrite At. destruct inline; [reflexivity|].
  cbn [relay_next relay_shift_ops map].
  rewrite decode_relay_sum; [reflexivity|].
  rewrite fits_signed_iff. change (-2147483648 <= d < 2147483648). lia.
Qed.

Lemma relay_reload_write inline d side ws w rt hs tick v :
  checked_relay inline d side ws w rt -> relay_seen inline d side ws w rt hs tick 38 v ->
  exists k u, walk rt hs (relay_listing inline d side ws) tick 38 v [] k (write_guard_pc inline) u /\
    keeps_payload w v u /\ get_reg S64 R12 u = get_reg S64 R12 v /\
    get_reg S64 R10 u = get_reg S64 R10 v /\
    holds_all relay_bounds w (relay_pending inline d) u.
Proof.
  intros Checked Seen.
  assert (Private : Forall (private_op rt) (relay_shift_ops inline d)).
  { unfold relay_shift_ops, relay_sum_op. destruct inline, (d =? 0); repeat constructor. }
  pose proof (relay_shift_decoded inline d side ws (checked_offset _ _ _ _ _ _ Checked)) as Decode.
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ (relay_prepared _ _ _ _ _ _ Checked)
    Seen Decode Private) as (u & Reload & Bytes & Regs).
  assert (Size : (38 + List.length (relay_shift_ops inline d))%nat = write_guard_pc inline).
  { now destruct inline. }
  rewrite Size in Reload.
  exists (tick + List.length (relay_shift_ops inline d))%nat,u.
  split; [exact Reload|]. split; [exact Bytes|].
  split; [|split].
  - apply Regs. unfold relay_shift_ops, relay_sum_op. now destruct inline, (d =? 0).
  - apply Regs. unfold relay_shift_ops, relay_sum_op. now destruct inline, (d =? 0).
  - exact (relay_write_known _ _ _ _ _ _ _ _ _ Checked
      (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Reload Seen)).
Qed.

(** We start each trip with no range claims.
    The read guard establishes the first interval.
    The write guard uses it to justify a missing
    comparison, then supplies a write permission
    for the derived pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks Amd64EmitGraph Amd64EmitJump
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry
  Amd64EmitLiteral Amd64PatchStore Amd64EmitWords Amd64EmitWordStep Amd64EmitWordRun
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64EmitBranch Amd64CopyBackedge Amd64Overlay Amd64TwinWords
  Amd64Relay Amd64RelayFuse Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry
  Amd64AuditWriteAccess Amd64EmitHalf Amd64EmitGuardWord Amd64TwinValid Amd64TwinBody Amd64RelayEvidence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition relay_read_span := Span RCX (Origin RDX 0) 8 Read 1.
Definition relay_write_span d := Span RCX (Origin RDX d) 8 Write 1.

Definition relay_loaded inline :=
  Knowledge (words (relay_start inline)) [relay_read_span].

Definition relay_pending (inline : bool) d :=
  Knowledge (relay_words inline (Some (Origin RDX d)) (Some (Origin RCX 0))
    (if inline then None else Some (Origin RDX d))) [relay_read_span].

Definition relay_authorized (inline : bool) d :=
  Knowledge (relay_words inline None None (if inline then None else Some (Origin RDX d)))
    [relay_write_span d;relay_read_span].

Definition relay_read_rows inline :=
  guarded_data_rows (relay_ready inline) RCX (relay_cx inline) None 8 Read 1.
Definition relay_write_rows inline d side :=
  guarded_data_rows (relay_pending inline d) RCX (relay_cx inline) side 8 Write 1.

Lemma relay_support : supported_check 8 1.
Proof. split; [lia|now left]. Qed.

Theorem guarded_read inline code table pc :
  checked_edge weaker table (relay_start inline)
    (label_pc code (relay_failure inline read_kind)) = true ->
  segment relay_bounds code (relay_cx inline) table pc (relay_ready inline)
    (relay_read inline ++ [data_line Read HR10]) (relay_read_rows inline)
    (Some (relay_loaded inline)).
Proof.
  intro Failure.
  eapply segment_weaken.
  - apply (guarded_data _ _ _ _ _ _ RCX RDX 0 None 8 Read 1);
      try reflexivity; try apply relay_support; try lia.
    eapply stronger_edge; [|exact Failure]. destruct inline; reflexivity.
  - destruct inline; reflexivity.
Qed.


Lemma justifies_relay inline d side :
  justified_second d side ->
  justifies (relay_pending inline d) RCX (Origin RDX d) (GuardTest side 8 Write 1) = true.
Proof.
  destruct side as [b|]; [|reflexivity].
  intro Known. eapply prior_justifies with (i := 0%Z) (rights := Read)
    (alignment := 1%Z) (old := 8%Z); [now left|].
  rewrite Z.sub_0_r. exact Known.
Qed.

Theorem guarded_write inline d side code table pc :
  justified_second d side ->
  checked_edge weaker table (relay_start inline)
    (label_pc code (relay_failure inline (patch_kind 8))) = true ->
  segment relay_bounds code (relay_cx inline) table pc (relay_pending inline d)
    (relay_guard inline side ++ [data_line Write HR10]) (relay_write_rows inline d side)
    (Some (relay_authorized inline d)).
Proof.
  intros Prior Failure.
  eapply segment_weaken.
  - apply (guarded_data _ _ _ _ _ _ RCX RDX d side 8 Write 1);
      try reflexivity; try apply relay_support; try lia.
    + now apply justifies_relay.
    + eapply stronger_edge; [|exact Failure]. destruct inline; reflexivity.
  - apply knowledge_order. split; [split|apply incl_refl].
    + intros r o Known. destruct r; try discriminate; exact Known.
    + intros slot o Known. exact Known.
Qed.


(** ## Moving the first permission through the addition

    The destination is a copy when the offset is
    zero. Otherwise the address calculation adds
    the signed displacement. Both paths restore
    the lower bound in RCX before the next test. *)

Definition relay_sum_op d :=
  if (d =? 0)%Z then Ordinary (IMov S64 (SReg RBX) R11)
  else Lea (mkAddress RBX d) R11.

Lemma decode_relay_sum d :
  fits_signed S32 d = true -> audit_decode (relay_sum d) = Some (relay_sum_op d).
Proof.
  intro Fits. unfold relay_sum, relay_sum_op.
  destruct (d =? 0)%Z; [reflexivity|]. lazy -[fits_signed]. now rewrite Fits.
Qed.

Definition after_sum d := propagate (relay_sum_op d) None (relay_loaded false).
Definition sum_reload := [relay_use_reg HR11;relay_reload false].

Lemma sum_checked d code table pc :
  fits_signed S32 d = true ->
  segment relay_bounds code (relay_cx false) table pc (relay_loaded false)
    [relay_sum d] [Some (relay_loaded false)] (Some (after_sum d)).
Proof.
  intro Fits. apply segment_next.
  replace ([None] : list (option string)) with (successors (relay_sum_op d))
    by (unfold relay_sum_op; now destruct (d =? 0)%Z).
  eapply explain_instruction; [exact (decode_relay_sum d Fits)|apply learned_extends|].
  unfold after_sum, relay_sum_op. now destruct (d =? 0)%Z.
Qed.

Lemma reaches_sum d :
  reaches relay_bounds (after_sum d) sum_reload (relay_pending false d) = true.
Proof.
  unfold after_sum, relay_sum_op. destruct (d =? 0)%Z eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d. vm_compute. reflexivity.
  - unfold reaches. lazy -[weaker]. apply knowledge_order.
    split; [split|apply incl_refl].
    + intros r o Known. destruct r; exact Known.
    + intros slot o Known. exact Known.
Qed.


Definition relay_next_rows (inline : bool) d :=
  if inline then local_rows relay_bounds (relay_loaded true) (relay_setup true)
  else Some (relay_loaded false) :: local_rows relay_bounds (after_sum d) sum_reload.

Lemma second_setup_checked inline d code table pc :
  (-2147483648 <= d <= 2147483647)%Z ->
  (inline = true -> d = 0%Z) ->
  segment relay_bounds code (relay_cx inline) table pc (relay_loaded inline)
    (relay_next inline d) (relay_next_rows inline d) (Some (relay_pending inline d)).
Proof.
  intros Fits Folded. destruct inline.
  - rewrite (Folded eq_refl). apply reaches_segment. vm_compute. reflexivity.
  - eapply segment_cons.
    + apply sum_checked. rewrite fits_signed_iff. change (-2147483648 <= d < 2147483648)%Z. lia.
    + apply reaches_segment, reaches_sum.
Qed.

Definition relay_first_rows inline := relay_setup_rows inline ++ relay_read_rows inline.
Definition relay_second_rows inline d side :=
  relay_next_rows inline d ++ relay_write_rows inline d side.

Theorem both_guards d ws code table pc :
  valid (relay_module d ws) = Some true -> relay_shape d ws ->
  let inline := relay_inline d ws in
  let side := relay_side d in
  let k := relay_start inline in
  checked_edge weaker table k (label_pc code (relay_failure inline read_kind)) = true ->
  checked_edge weaker table k (label_pc code (relay_failure inline (patch_kind 8))) = true ->
  segment relay_bounds code (relay_cx inline) table pc k
    (relay_first inline ++ relay_second inline d side)
    (relay_first_rows inline ++ relay_second_rows inline d side)
    (Some (relay_authorized inline d)).
Proof.
  intros Valid [Fits Folded] inline side k ReadFail WriteFail.
  eapply segment_join.
  - eapply segment_join; [apply begin_relay|now apply guarded_read].
  - eapply segment_join.
    + apply second_setup_checked; [exact Fits|]. intro Yes. exact (proj1 (Folded Yes)).
    + apply guarded_write; [exact (relay_justified d ws Fits Valid)|exact WriteFail].
Qed.

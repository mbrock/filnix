(** The [[check]] has to justify every word operation
    in the trip. Validation gives each displacement
    and the allocator supplies both registers. We
    discard the permission before the counter update
    so the proof also covers trips that poll. *)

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
  Amd64EmitBranch Amd64CopyBackedge Amd64MovesSupport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition copy_nonzero := grant copy_ready (Nonzero RCX).
Definition copy_authorized n := Knowledge (words copy_start) [write_span n].
Definition copy_guard n := access_check copy_cx (patch_kind n).
Definition copy_checks n := full_rows copy_ready RCX copy_cx (patch_kind n).

Lemma authorized_after_guard n :
  weaker (grant copy_nonzero (write_span n)) (copy_authorized n) = true.
Proof.
  apply knowledge_order. split.
  - apply facts_weaken_spec. reflexivity.
  - intros c [<-|[]]. now left.
Qed.

Lemma authorized_start n : weaker (copy_authorized n) copy_start = true.
Proof. reflexivity. Qed.

Lemma copy_supported sy n i ms :
  (n <= 2147483647)%Z ->
  Forall (fits_move n) ms ->
  Forall (supported_word (copy_rc sy) (copy_authorized n)) (move_sites_at i ms).
Proof.
  apply (assigned_words _ _ HRbx HR10). repeat split. now left.
Qed.

Fixpoint copy_steps n pre ms :=
  match ms with
  | [] => []
  | m :: rest =>
    step_rows pre (copy_authorized n) HRbx (displacement m) ++
      copy_steps n (copy_authorized n) rest
  end.

Lemma explain_copies sy n i pre ms :
  explain_steps (copy_rc sy) pre (copy_authorized n) (move_sites_at i ms) =
    Some (copy_steps n pre ms).
Proof.
  revert i pre. induction ms as [|[[] z] ms IH]; intros i pre; [reflexivity| |].
  all: cbn [move_sites_at explain_steps]; rewrite IH; reflexivity.
Qed.

(** ## The checked part of a trip

    The incoming facts describe the scratch registers.
    The guard reads the header and can transfer to the
    reporter. Only a successful guard can establish
    the span that covers the following accesses. *)

Theorem guarded_copies code table pc n s d ms :
  valid (loop_module n s d ms) = Some true -> (n <= 2147483647)%Z ->
  placed code pc (copy_guard n) ->
  checked_edge weaker table copy_ready (label_pc code (copy_failure n)) = true ->
  segment copy_bounds code copy_cx table pc copy_ready
    (copy_guard n ++ flat_map copy_lines (moves s d ms))
    (copy_checks n ++ copy_steps n copy_nonzero (moves s d ms)) (Some copy_start).
Proof.
  intros Valid Size Here Failure.
  destruct (copy_bounded _ _ _ _ Valid) as [Lo Good].
  assert (Ready : supported_check n 1) by (split; [lia|now left]).
  pose proof (copy_supported copy_empty _ 1 _ Size Good) as Supported.
  destruct (guard_with_words copy_bounds code copy_cx table pc copy_ready
    RCX (Origin RDX 0) n Write 1 (copy_rc copy_empty) (TAtom "loop") (copy_authorized n)
    (move_sites_at 1 (moves s d ms)) Ready eq_refl eq_refl eq_refl eq_refl Here Failure
    (authorized_after_guard n) ltac:(discriminate) Supported) as (rows & Printed & Check).
  rewrite explain_copies in Printed. injection Printed as <-.
  rewrite emit_copies in Check. eapply segment_weaken; [exact Check|apply authorized_start].
Qed.


Definition trip_lines n ms :=
  copy_setup ++ (copy_guard n ++ flat_map copy_lines ms) ++ copy_turn.
Definition trip_rows n rows :=
  copy_setup_rows ++ (copy_checks n ++ rows) ++ copy_turn_rows.

Theorem checked_trip code table pc n s d ms :
  valid (loop_module n s d ms) = Some true -> (n <= 2147483647)%Z ->
  placed code pc (trip_lines n (moves s d ms)) ->
  checked_edge weaker table copy_ready (label_pc code (copy_failure n)) = true ->
  checked_edge weaker table copy_start (label_pc code copy_exit_target) = true ->
  checked_edge weaker table copy_start (label_pc code copy_poll_target) = true ->
  segment copy_bounds code copy_cx table pc copy_start (trip_lines n (moves s d ms))
    (trip_rows n (copy_steps n copy_nonzero (moves s d ms))) (Some copy_start).
Proof.
  intros Valid Size At Fail Exit Poll.
  unfold trip_lines in At. rewrite !placed_append in At.
  destruct At as [_ [[Guard _] _]].
  eapply segment_join; [apply begin_trip|].
  eapply segment_join; [exact (guarded_copies _ _ _ _ _ _ _ Valid Size Guard Fail)|].
  now apply turn_copy.
Qed.

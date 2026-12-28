(** The checker learns the span at the first instruction
    after the guard. Every later word can use that span.
    The facts used to address each word come from the
    producer. We prove that the ordinary checker accepts
    them for the actual allocated instructions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64AllocatedHome Amd64EmitWords Amd64EmitWordStep
  Amd64Checks Amd64Guarded Amd64EmitSpan Amd64EmitBounds.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Fixpoint explain_steps rc pre k eis :=
  match eis with
  | [] => Some []
  | ei :: rest =>
      match explain_step rc pre k ei, explain_steps rc k k rest with
      | Some rows, Some more => Some (rows ++ more)
      | _,_ => None
      end
  end.

Definition supplies_step a code cx pc pre k (eis : list einst) :=
  match eis with
  | [] => weaker pre k
  | _ :: _ => weaker (learn a code pc cx pre) k
  end = true.

Lemma segments_from_steps a code cx table pc pre k rc b eis :
  supplies_step a code cx pc pre k eis ->
  Forall (supported_word rc k) eis ->
  exists rows, explain_steps rc pre k eis = Some rows /\
    segment a code cx table pc pre (flat_map (reinst_lines rc b) eis) rows (Some k).
Proof.
  intros Grant Good. revert pc pre Grant.
  induction Good as [|ei eis Step More IH]; intros pc pre Grant.
  - exists []. split; [reflexivity|]. eapply segment_weaken; [apply segment_nil|exact Grant].
  - destruct (supported_segment a code cx table pc pre k rc b ei Grant Step)
      as (head & First & Head).
    assert (Ready : forall next, supplies_step a code cx next k k eis).
    { intro next. unfold supplies_step. destruct eis; [apply self_edge|].
      apply extends_weaker, learned_extends. }
    destruct (IH _ _ (Ready (pc + List.length (reinst_lines rc b ei))))
      as (tail & Rest & Tail).
    exists (head ++ tail). split.
    + cbn [explain_steps]. now rewrite First, Rest.
    + cbn [flat_map]. now apply segment_join with (mid := k).
Qed.

(** ## The guard and its clients

    This theorem permits any address and value homes
    that meet the word rule. The guard contributes the
    new span. Its failure branches must reach a handler
    using only facts that were known before the check. *)

Definition guard_steps a code cx table pc pre root n r al rc b k eis :=
  let kind := mkKind n (rights_write r) al in
  let guard := access_check cx kind in
  let post := grant pre (Nonzero root) in
  exists rows, explain_steps rc post k eis = Some rows /\
    segment a code cx table pc pre
      (guard ++ flat_map (reinst_lines rc b) eis)
      (full_rows pre root cx kind ++ rows) (Some k).

Theorem guard_with_words a code cx table pc pre root start n r al rc b k eis :
  supported_check n al ->
  supplied a root = true ->
  known_reg (words pre) RCX = Some (Origin root 0) ->
  known_reg (words pre) RDX = None ->
  known_reg (words pre) RAX = Some start ->
  let kind := mkKind n (rights_write r) al in
  placed code pc (access_check cx kind) ->
  checked_edge weaker table pre (label_pc code (check_fail_label cx kind)) = true ->
  let post := grant pre (Nonzero root) in
  weaker (grant post (Span root start n r al)) k = true ->
  eis <> [] ->
  Forall (supported_word rc k) eis ->
  guard_steps a code cx table pc pre root n r al rc b k eis.
Proof.
  intros Supported Supplied Lower Scratch Pointer kind Here Handler post Less Nonempty Good.
  destruct (full_segment _ _ _ table pc pre root n r al Supported Supplied Lower Scratch
    Here Handler) as [Guard Grant].
  set (next := pc + List.length (access_check cx kind)).
  assert (Ready : supplies_step a code cx next post k eis).
  { unfold supplies_step. destruct eis; [contradiction|].
    eapply weaken_again; [|exact Less].
    exact (extends_weaker _ _ (Grant start Pointer)). }
  destruct (segments_from_steps _ _ _ table _ _ _ rc b _ Ready Good)
    as (rows & Produced & Body).
  exists rows. split; [exact Produced|]. eapply segment_join; [exact Guard|exact Body].
Qed.

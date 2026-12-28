(** We run the normal return sequence of a function that
    operates on a buffer. The instructions clear the status
    word, restore the caller's frame and return. They leave
    every data byte and the list of payload accesses unchanged. *)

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
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk.
From Backend Require Import Amd64EmitWalkABI Amd64ByteFamily Amd64PatchBody
  Amd64PatchCode Amd64PatchEntry Amd64PatchPath Amd64EmitBuffer Amd64BufferCaller.
From Backend Require Import Amd64NativeHeap Amd64Access Amd64EmitSpan
  Amd64EmitPair Amd64BufferEntry.
From Backend Require Import Amd64BufferGuard Amd64EmitLinear Amd64FipStoreExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma buffer_body_at n body :
  placed (buffer_code n body) (after_guard n) (body ++ patch_exit).
Proof.
  unfold after_guard. change buffer_pc with (List.length patch_header).
  unfold buffer_code. rewrite <- length_app, app_assoc.
  rewrite (app_assoc body patch_exit). apply placed_slice.
Qed.

Lemma buffer_exit_at n body :
  placed (buffer_code n body) (after_guard n + List.length body) patch_exit.
Proof. exact (proj2 (proj1 (placed_append _ _ _ _) (buffer_body_at n body))). Qed.

Lemma clear_frame w rt h v :
  byte_frame w v ->
  exists u, audit_step rt h clear_status v = Some (Continue None,u) /\ byte_frame w u.
Proof.
  intro Frame. eexists. split; [reflexivity|exact Frame].
Qed.

Lemma pop_frame w rt h g v :
  well_placed patch_bounds_abi w -> frame_ready 72 w -> byte_frame w v ->
  exists u target t,
    audit_step rt h Leave v = Some (Continue None,u) /\
    audit_step rt g Return u = Some (Stop (Returned target),t).
Proof.
  intros Layout Ready (Map & BP).
  assert (Saved : accessible S64 (get_reg S64 RBP v) v = true).
  { rewrite BP. apply (stack_word_mapped _ _ _ _ Ready Map); lia. }
  cbn [audit_step]. rewrite Saved.
  eexists. do 2 eexists. split; [reflexivity|].
  rewrite get_set_reg_same by lia. rewrite BP.
  replace (sp w - 8 + 8) with (sp w) by lia.
  rewrite wrap_small by apply get_reg_range.
  match goal with
  | |- context [accessible _ _ ?state] =>
      rewrite (stack_word_mapped 72 w state (sp w) Ready Map ltac:(lia) ltac:(lia))
  end. reflexivity.
Qed.


Lemma buffer_runner n body w rt hs fuel why t tr :
  symbolic_labels body = [] ->
  run_at fuel rt hs (buffer_code n body) 0 5 (initial w) = Some (why,t,tr) ->
  run_loop fuel rt hs patch_entry (buffer_code n body) (initial w) = Some (why,t,tr).
Proof.
  intros Plain Run. unfold run_loop.
  now rewrite (buffer_unique _ _ Plain), (proj1 (buffer_prefix n body)).
Qed.

Theorem buffer_return n body rows w rt hs events tick v :
  let code := buffer_code n body in
  symbolic_labels body = [] ->
  abi_table patch_bounds_abi code patch_entry patch_cx (buffer_table n rows) = true ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt ->
  walk rt hs code 0 5 (initial w) events tick (after_guard n + List.length body) v ->
  byte_frame w v ->
  exists fuel target t tr,
    run_loop fuel rt hs patch_entry code (initial w) = Some (Returned target,t,tr) /\
    restored patch_bounds_abi w target t /\ get_reg S64 RAX t = 0 /\
    bytes t = bytes v /\ payload_trace code (initial w) tr = events.
Proof.
  intros code Plain Checked Layout Ready Poll Body Frame.
  set (pc := (after_guard n + List.length body)%nat).
  destruct (buffer_exit_at n body) as (Clear & Pop & Ret & _).
  destruct (clear_frame _ rt (hs tick pc) _ Frame) as (u & ClearStep & Frame').
  destruct (pop_frame _ rt (hs (S tick) (S pc)) (hs (S (S tick)) (S (S pc))) _
    Layout Ready Frame') as (r & target & t & LeaveStep & ReturnStep).
  pose proof (walk_silent rt hs code tick pc v _ clear_status u
    Clear eq_refl ClearStep eq_refl) as Start.
  pose proof (walk_silent rt hs code (S tick) (S pc) u _ Leave r
    Pop eq_refl LeaveStep eq_refl) as End.
  pose proof (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body
    (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start End)) as Path.
  rewrite app_nil_r in Path.
  destruct (walk_stop _ _ _ _ _ _ _ _ _ _ _ Return _ _ Path Ret eq_refl ReturnStep eq_refl)
    as (fuel & tr & Run & Events).
  pose proof (buffer_runner n body w rt hs _ _ _ _ Plain Run) as Loop.
  exists fuel,target,t,tr. split; [exact Loop|]. split.
  - exact (abi_run_loop _ _ _ _ _ _ _ _ _ _ (abi_table_sound _ _ _ _ _ Checked)
      Layout Poll Loop).
  - destruct (clear_status_step _ _ _ _ ClearStep) as (Bytes & _ & Status).
    destruct (epilogue_result _ _ _ _ _ _ _ LeaveStep ReturnStep) as (Data & _ & Result).
    rewrite Result, Status, Data, Bytes. auto.
Qed.

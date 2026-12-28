(** A function that operates on one buffer saves the pointer's
    lower bound in its stack frame. We execute the prologue,
    reload the bound and read the certificate at the first
    instruction of the check. The machine now holds the two
    original parts of the argument in the expected registers. *)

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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition buffer_prologue :=
  enter_frame_ops 72 ++
  [Ordinary (IStore S64 RDI (mkAddress RBP (-8)));
   Ordinary (IMov S64 (SReg RDX) R10);
   Ordinary (IStore S64 RCX (mkAddress RBP (-24)))].

Definition buffer_setup :=
  [Ordinary (IMov S64 (SReg R10) RAX);
   Ordinary (ILoad S64 (mkAddress RBP (-24)) RCX)].

Lemma buffer_prefix n body :
  let code := buffer_code n body in
  label_pc code patch_entry = Some 5%nat /\
  decoded_at code 5 buffer_prologue /\
  nth_error code 13 = Some (Label (LSym ".Lpatch.entry")) /\
  decoded_at code 14 buffer_setup.
Proof.
  intro code. split; [reflexivity|].
  split; [apply decoded_range_at; reflexivity|].
  split; [reflexivity|apply decoded_range_at; reflexivity].
Qed.

Lemma ready_frame w : frame_ready 72 w -> byte_ready w.
Proof.
  intros [Stack Thread Limit]. split; [exact Stack|exact Thread|].
  replace (sp w - 56) with (sp w - 72 + 16) by lia. exact Limit.
Qed.

Lemma buffer_prologue_runs w rt hs :
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  exists v, advances rt hs 0 5 buffer_prologue (initial w) v /\ byte_frame w v.
Proof.
  intros Layout Ready.
  destruct (enter_frame_runs _ _ rt hs 5 Layout Ready ltac:(vm_compute; congruence))
    as (v & Start & Frame).
  refine (advance_prefix _ _ _ _ _ _ _
    [Ordinary (IStore S64 RDI (mkAddress RBP (-8)));
     Ordinary (IMov S64 (SReg RDX) R10);
     Ordinary (IStore S64 RCX (mkAddress RBP (-24)))] (byte_frame w) Start _).
  eapply advance_cons; [cbn [audit_step step];
    rewrite (frame_slot_mapped _ _ (-8) Layout (ready_frame _ Ready) Frame ltac:(lia)); reflexivity|].
  eapply advance_cons; [reflexivity|].
  eapply advance_cons.
  - cbn [audit_step step].
    match goal with
    | |- context [accessible _ _ ?state] =>
        rewrite (frame_slot_mapped _ state (-24) Layout (ready_frame _ Ready) Frame ltac:(lia))
    end. reflexivity.
  - eexists. split; [reflexivity|exact Frame].
Qed.


Lemma buffer_setup_runs w v rt hs :
  well_placed patch_bounds_abi w -> frame_ready 72 w -> byte_frame w v ->
  exists t, advances rt hs 8 14 buffer_setup v t.
Proof.
  intros Layout Ready Frame.
  eexists. cbn [advances buffer_setup].
  eexists. split; [reflexivity|].
  eexists. split; [|reflexivity].
  cbn [audit_step step].
  match goal with
  | |- context [accessible _ _ ?state] =>
      rewrite (frame_slot_mapped _ state (-24) Layout (ready_frame _ Ready) Frame ltac:(lia))
  end. reflexivity.
Qed.

(** ## Recovering the argument

    The rows before the bounds check track the pointer while
    the machine spills and reloads it. The row at the check
    identifies the address, the lower bound and the copy that
    later instructions use to address the buffer. *)

Lemma buffer_row n rows :
  nth_error (buffer_table n rows) buffer_pc = Some (Some patch_ready).
Proof. reflexivity. Qed.

Theorem buffer_enter n body rows w rt hs :
  let code := buffer_code n body in
  abi_table patch_bounds_abi code patch_entry patch_cx (buffer_table n rows) = true ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt ->
  exists u, walk rt hs code 0 5 (initial w) [] 10 buffer_pc u /\
    same_payload w u /\ holds_all patch_bounds_abi w patch_ready u.
Proof.
  intros code Checked Layout Ready Poll.
  destruct (buffer_prefix n body) as (Entry & Prologue & LabelAt & Setup).
  pose proof (ArriveEntry rt hs patch_entry code (initial w) 5 Entry) as Start.
  destruct (buffer_prologue_runs w rt hs Layout Ready) as (v & Path & Frame).
  assert (Aux : Forall (fun op => auxiliary op = true) buffer_prologue).
  { repeat constructor. }
  destruct (auxiliary_walk _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll Start
    Prologue Aux Path (fun _ _ => eq_refl)) as (Front & Payload).
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Front Start) as AtLabel.
  pose proof (ArriveLabel _ _ _ _ _ _ _ _ _ AtLabel LabelAt) as AtSetup.
  destruct (buffer_setup_runs _ _ rt hs Layout Ready Frame) as (u & Load).
  assert (Silent : Forall (fun op => auxiliary op = true) buffer_setup).
  { repeat constructor. }
  destruct (auxiliary_walk _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll AtSetup
    Setup Silent Load Payload) as (End & Kept).
  exists u. split.
  - exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Front
      (WalkLabel _ _ _ _ _ _ _ _ _ _ _ LabelAt End)).
  - split; [exact Kept|].
    exact (known_at _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll
      (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ End AtSetup) (buffer_row _ _)).
Qed.

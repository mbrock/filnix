(** We connect the allocator's choice to the
    validation proof. The result accounts for
    every operand of the loop, including the
    values read on the edges into the [[phi]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive Amd64WordMoves Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive Amd64EmitRegisters Amd64TwinWeights
  Amd64CopyLoop Amd64CopyFuse Amd64CopyLive Amd64CopyPlan Amd64CopyBlocks
  Amd64CopyRegisters Amd64CopyWeights Amd64CopyIntervals Amd64CopyAllocate Amd64Overlay
  Amd64RelayFuse Amd64RelayPlan Amd64RelayReads Amd64RelayBlocks Amd64RelayWeights
  Amd64RelayRegisters Amd64RelayIntervals Amd64RelayColor.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Definition relay_choice ws := relay_homes (relay_priority_of ws).

Theorem relay_allocate ws :
  allocate_regs relay_cm None [0;1] (relay_rblocks ws) = Some (relay_choice ws).
Proof.
  unfold relay_choice. pose proof (relay_candidates ws) as Candidates.
  remember (relay_priority_of ws) as pr. cbn zeta in Candidates.
  destruct (relay_ranges_found pr ws) as (pt & y & a & Late & Word & Sum & Points).
  pose proof (relay_color pr pt y a Late Word Sum) as Color.
  pose proof (relay_live_sets pr true ws) as Live.
  pose proof (relay_alloc_valid pr ws) as Valid.
  destruct pr.
  all: eapply allocation_passes; [exact Candidates|exact Live|exact Points|exact Color|exact Valid].
Qed.

Theorem relay_accepted d side ws :
  fold_address side ws = false ->
  accepted_map (relay_program d ws) (relay_plan d side ws) relay_tm relay_cm (relay_choice ws).
Proof.
  intro Split. unfold accepted_map, function_registers. rewrite relay_no_setjmp. rewrite relay_selected, relay_args, relay_numbered by assumption.
  split; [apply relay_allocate|apply relay_alloc_valid].
Qed.

Theorem relay_allocation d side ws :
  fold_address side ws = false ->
  let f := relay_program d ws in
  let pl := relay_plan d side ws in
  exists rm, accepted_map f pl relay_tm relay_cm rm /\
    forall slots tr exit_ies values mach,
    let blocks := relay_rblocks ws in
    cfg_trace_valid blocks 0 tr exit_ies ->
    state_agrees rm slots [0;1] values mach ->
    @cfg_trace_agrees Z rm slots blocks 0 tr exit_ies values mach.
Proof.
  intro Split. exists (relay_choice ws). split; [now apply relay_accepted|].
  intros slots tr exit_ies values mach. apply relay_reads_agree.
Qed.

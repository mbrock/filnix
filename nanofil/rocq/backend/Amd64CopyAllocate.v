(** The allocation algorithm reaches the same
    assignment through two orders of candidates.
    We connect the result of that algorithm to the
    register agreement proof for a trace with any
    number of polls. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive Amd64WordMoves Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive Amd64EmitRegisters Amd64TwinWeights
  Amd64CopyLoop Amd64CopyFuse Amd64CopyLive Amd64CopyPlan Amd64CopyBlocks
  Amd64CopyRegisters Amd64CopyWeights Amd64CopyIntervals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

(** A nonempty candidate list takes the allocator
    through its liveness and coloring passes. Keeping
    the block list abstract lets the proof use each
    pass once, even for long loop bodies. *)
Lemma allocation_passes cm params blocks km i rest lin out across ranges calls polls rm :
  candidates_for cm (block_weights blocks) = (km,i :: rest) ->
  rblock_liveness (Some km) blocks = Some (lin,out,across) ->
  build_intervals_blocks (Some km) (build_rb_map blocks (ZMap.empty rblock)) lin across
    (nset_of_list (filter_keep_acc (Some km) params [])) true 0 blocks
    (ZMap.empty (list ival)) [] (ZMap.empty bool) = (ranges,calls,polls) ->
  color_candidates (i :: rest) ranges calls polls
    (collect_phi_partners blocks (ZMap.empty (list nat))) init_reg_slots (ZMap.empty hreg) = rm ->
  valid_alloc cm params blocks rm = true ->
  allocate_regs cm None params blocks = Some rm.
Proof.
  intros Candidates Live Intervals Chosen Valid.
  unfold allocate_regs. fold (block_weights blocks).
  fold (candidates_for cm (block_weights blocks)).
  now rewrite Candidates, Live, Intervals, Chosen, Valid.
Qed.

Definition copy_choice (ms : list move) :=
  copy_homes (match ms with [] => true | _ => false end).

Theorem copy_allocate s d ms :
  allocate_regs copy_cm None [0;1] (copy_rblocks (moves s d ms)) = Some (copy_choice ms).
Proof.
  destruct ms as [|a ms].
  { vm_compute. reflexivity. }
  destruct (ranges_found s d (a :: ms)) as (pt & y & _ & End & Points).
  exact (allocation_passes copy_cm [0;1] _ _ 0 [4;5;2;1] _ _ _ _ _ _ _
    (copy_candidates s d a ms) (copy_live_sets true s d (a :: ms))
    Points (copy_color pt y End) (copy_alloc_valid false s d (a :: ms))).
Qed.

Theorem copy_accepted n s d ms :
  accepted_map (copy_loop n s d ms) (copy_plan n (moves s d ms)) copy_tm copy_cm (copy_choice ms).
Proof.
  unfold accepted_map, function_registers. rewrite Amd64CopyValid.copy_no_jump. rewrite copy_selected, copy_args, copy_numbered.
  split; [apply copy_allocate|apply copy_alloc_valid].
Qed.

Theorem copy_allocation n s d ms :
  let f := copy_loop n s d ms in
  let pl := copy_plan n (moves s d ms) in
  exists rm, accepted_map f pl copy_tm copy_cm rm /\
    forall slots tr exit_ies values mach,
    let blocks := copy_rblocks (moves s d ms) in
    cfg_trace_valid blocks 0 tr exit_ies ->
    state_agrees rm slots [0;1] values mach ->
    @cfg_trace_agrees Z rm slots blocks 0 tr exit_ies values mach.
Proof.
  exists (copy_choice ms). split; [apply copy_accepted|].
  intros slots tr exit_ies values mach. apply copy_reads_agree.
Qed.

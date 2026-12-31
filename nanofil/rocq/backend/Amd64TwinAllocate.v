(** The compiler can eliminate a temporary, reuse the
    argument's register or assign two registers in either
    order. We show that the production allocator makes
    exactly the choice predicted by the uses of the
    pointers. Validation accepts every one of these
    choices. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive Amd64MovesLive Amd64MovesAllocate
  Amd64Overlay Amd64OverlayFrame Amd64OverlayBlocks Amd64OverlayLive
  Amd64PatchAllocate Amd64TwinWords Amd64TwinBlocks Amd64TwinLive Amd64TwinWeights Amd64TwinIntervals
  Amd64TwinPlan Amd64EmitRegisters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Lemma one_input_allocation cm ins km order intervals rm :
  let blocks := returning_block ins in
  let keep := Some km in
  candidates_for cm (block_weights blocks) = (km,order) ->
  order <> [] ->
  rblock_liveness keep blocks = Some (pointer_in,pointer_out,pointer_out) ->
  nset_of_list (filter_keep_acc keep [0] []) = [0] ->
  intervals_of keep blocks = (intervals,[],ZMap.empty bool) ->
  color_candidates order intervals [] (ZMap.empty bool) (ZMap.empty (list nat))
     init_reg_slots (ZMap.empty hreg) = rm ->
  valid_alloc cm [0] blocks rm = true ->
  allocate_regs cm None [0] blocks = Some rm.
Proof.
  intros blocks keep Candidates Nonempty Live Inputs Points Colors Valid.
  unfold allocate_regs. fold (block_weights blocks).
  fold (candidates_for cm (block_weights blocks)). rewrite Candidates.
  destruct order; [contradiction|].
  fold keep. rewrite Live, Inputs. fold (intervals_of keep blocks).
  rewrite Points. change (collect_phi_partners blocks (ZMap.empty (list nat)))
    with (ZMap.empty (list nat)). now rewrite Colors, Valid.
Qed.

Lemma separate_choice ws :
  allocate_regs twin_cm None [0] (separate_blocks ws) =
    Some (assigned (priority ws) (can_share ws)).
Proof.
  destruct (address_intervals (priority ws) ws) as (p & q & Free & End & Points).
  pose proof (separate_candidates ws) as Candidates.
  remember (priority ws) as first. clear Heqfirst.
  assert (Kept : Some (candidate_map first) = keep_addresses first) by now destruct first.
  eapply (one_input_allocation _ (separate_requests ws) _ _ (both_intervals (0,p) (8,q)) _ Candidates).
  - now destruct first.
  - rewrite Kept. exact (separate_liveness first ws).
  - now destruct first.
  - rewrite Kept. exact Points.
  - exact (address_color first p q _ Free).
  - exact (split_valid first ws).
Qed.


Lemma combined_choice count :
  allocate_regs twin_cm None [0] (combined_blocks count) = Some home_pointer.
Proof.
  destruct (combined_intervals count) as (seg & Points).
  exact (one_input_allocation _ (combined_requests count) _ _ _ _
    (combined_candidates count) ltac:(discriminate) (combined_liveness count)
    eq_refl Points (pointer_color seg) (combined_valid count)).
Qed.

Definition chosen side ws := twin_homes (priority ws) side ws.

Theorem twin_allocate side ws :
  allocate_regs twin_cm None [0] (twin_rblocks side ws) = Some (chosen side ws).
Proof.
  unfold chosen, twin_homes. rewrite register_problem.
  destruct (combines side ws); [apply combined_choice|apply separate_choice].
Qed.

Theorem twin_accepted x d y side ws :
  accepted_map (twin_function x d y side ws) (twin_plan x d y side ws)
    twin_tm twin_cm (chosen side ws).
Proof.
  unfold accepted_map, function_registers. rewrite twin_no_setjmp. rewrite twin_selected, twin_params, twin_numbered.
  split; [apply twin_allocate|apply twin_alloc_valid].
Qed.

(** The same four stores can require two registers or
    one. Replacing the final read of the original address
    lets the allocator overwrite the register that holds
    it. *)
Example two_registers :
  let ws := [(Base,0%Z);(Derived,1%Z)] in
  chosen (Some Upper) ws = move_homes /\
  valid_alloc twin_cm [0] (twin_rblocks (Some Upper) ws) (assigned Base true) = false.
Proof. now split. Qed.

Example one_register :
  let ws := [(Derived,0%Z);(Derived,1%Z)] in
  chosen (Some Upper) ws = assigned Derived true /\
  valid_alloc twin_cm [0] (twin_rblocks (Some Upper) ws) (assigned Derived true) = true.
Proof. now split. Qed.

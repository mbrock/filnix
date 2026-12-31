(** A zero displacement with no further store
    gives the selector one more opportunity. It
    can compute the destination as part of the
    check. The allocator then needs no separate
    register for the sum, which changes the
    frame offsets. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64WordMoves Amd64MovesValid Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive Amd64MovesAllocate Amd64EmitReuse Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64EmitListing
  Amd64CopyLoop Amd64CopyValid Amd64CopyFuse Amd64CopyLive Amd64CopyPlan
  Amd64CopyBlocks Amd64CopyRegisters Amd64CopyAllocate Amd64CopyBody Amd64CopyCode Amd64AllocatedChoice RegsProof Amd64EmitRegisters
  Amd64Overlay Amd64TwinWords Amd64Relay Amd64RelayFuse Amd64RelayPlan Amd64RelayReads
  Amd64RelayBlocks Amd64RelayWeights Amd64RelayRegisters Amd64RelayAllocate
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition relay_inline d ws := fold_address (relay_side d) ws.

Definition relay_shape d ws :=
  -2147483648 <= d <= 2147483647 /\
  (relay_inline d ws = true -> d = 0 /\ ws = []).

Lemma result_shape d ws :
  -2147483648 <= d <= 2147483647 ->
  relay_shape d (map (relay_at d) ws).
Proof.
  intro Fits. split; [exact Fits|]. unfold relay_inline, relay_side, relay_at.
  destruct (d =? 0) eqn:Zero; [|discriminate].
  apply Z.eqb_eq in Zero. intro Fold. split; [exact Zero|].
  destruct ws as [|to ws]; [reflexivity|].
  cbn [fold_address map store_count] in Fold. apply Z.eqb_eq in Fold.
  pose proof (count_stores (map (fun _ : destination => Derived) ws)). lia.
Qed.

Definition folded_blocks :=
  let ebs := relay_eblocks 0 None [] in
  eblocks_to_r_acc relay_tm (number_eblocks_labels ebs O nm_empty) 0 ebs [].


Definition folded_homes :=
  fold_left (fun rm i => zmap_add_nat i (relay_register i) rm)
    [0%nat;7%nat;2%nat;4%nat;1%nat] (ZMap.empty hreg).

Theorem folded_allocate :
  allocate_regs relay_cm None [0%nat;1%nat] folded_blocks = Some folded_homes /\
  valid_alloc relay_cm [0%nat;1%nat] folded_blocks folded_homes = true.
Proof. vm_compute. now split. Qed.

Definition relay_map d ws :=
  if relay_inline d ws then folded_homes else relay_choice ws.

Lemma all_relays_accepted d ws :
  relay_shape d ws ->
  accepted_map (relay_program d ws) (relay_plan d (relay_side d) ws)
    relay_tm relay_cm (relay_map d ws).
Proof.
  intros [_ Shape]. unfold relay_map. destruct (relay_inline d ws) eqn:Inline.
  - destruct (Shape eq_refl) as [-> ->]. unfold accepted_map, function_registers. rewrite relay_no_setjmp.
    rewrite relay_selected, relay_args. exact folded_allocate.
  - now apply relay_accepted.
Qed.

(** ## Register contexts

    The two instructions that use the pointer
    share the lower bound. We can choose one
    representative plan for each layout since
    the five candidate orders agree on the
    register names. *)

Definition relay_base :=
  entry_plan (relay_program 0 []) (relay_plan 0 None []).

Definition relay_built (inline : bool) :=
  if inline then build_rctx relay_base (rev' relay_rev) relay_cm folded_homes
  else build_rctx relay_base (rev' relay_rev) relay_cm (relay_homes NoExtra).

Definition relay_cx inline := rc_cx (relay_built inline).

Definition relay_rc sy inline :=
  let built := relay_built inline in
  mkRCtx (relay_cx inline) (rc_reg built) (rc_class built) (rc_saves built) true sy.

Lemma build_relay d ws :
  build_rctx (entry_plan (relay_program d ws) (relay_plan d (relay_side d) ws))
    (rev' relay_rev) relay_cm (relay_map d ws) = relay_built (relay_inline d ws).
Proof.
  unfold entry_plan, share_param_lowers. rewrite relay_shared.
  unfold relay_map, relay_choice. destruct (relay_inline d ws); [reflexivity|].
  destruct (relay_priority_of ws); reflexivity.
Qed.

Definition relay_bounds := CallBounds 104 [RCX].
Definition relay_interface inline := Interface relay_bounds copy_entry (relay_cx inline).


Lemma folded_assigned : Forall (block_assigned folded_homes) folded_blocks.
Proof.
  unfold folded_blocks. repeat constructor.
  all: try match goal with
    | |- forall _, all_assigned _ _ => intros [|[|p]]
  end.
  all: intros t Use; vm_compute in Use; repeat destruct Use as [<-|Use]; try contradiction; discriminate.
Qed.


(** Both register layouts now satisfy the same
    agreement theorem on the actual selected blocks. *)
Theorem relay_all_reads d ws slots tr exit_ies values mach :
  relay_shape d ws ->
  let ebs := allocated_blocks (relay_plan d (relay_side d) ws) in
  let blocks := eblocks_to_r_acc relay_tm (number_eblocks_labels ebs O nm_empty) 0 ebs [] in
  let rm := relay_map d ws in
  cfg_trace_valid blocks 0 tr exit_ies ->
  state_agrees rm slots [0%nat;1%nat] values mach ->
  @cfg_trace_agrees Z rm slots blocks 0 tr exit_ies values mach.
Proof.
  intros [_ Shape]. rewrite relay_selected. unfold relay_map.
  destruct (relay_inline d ws) eqn:Inline.
  - destruct (Shape eq_refl) as [-> ->].
    apply (cfg_register_reads_agree relay_cm [0%nat;1%nat]).
    + repeat constructor.
    + exact (proj2 folded_allocate).
    + exact folded_assigned.
  - cbn zeta. rewrite (relay_numbered _ _ _ Inline). apply relay_reads_agree.
Qed.

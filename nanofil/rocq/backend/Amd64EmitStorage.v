(** We prove that the ordinary frame builder
    succeeds after fusion when every temporary
    has a storage class and the function uses
    the shared slot allocator. Fusion keeps the
    graph that the IR [[validator]] checked, so
    the liveness solver receives a valid traversal. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi Regs RegsLiveTotal
  LivenessTotal Amd64AllocatedFrame Amd64AllocatedCoverage Amd64EmitRanges
  Amd64EmitAllocation Amd64EmitScope.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition shell_block b := mkBlock (b_label b) [] [] (b_jump b).

Lemma fusion_graph ps bs fs :
  fused_blocks ps bs = Some fs -> graph_blocks fs = map shell_block bs.
Proof.
  unfold fused_blocks. set (single := single_proofs _ _). clearbody single.
  revert fs. induction bs as [|b bs IH]; intros fs Built.
  - now injection Built as <-.
  - cbn [map all_some prepared_block b_label b_insts] in Built.
    destruct (fused_insts _ _ _ _) as [code|]; [|discriminate].
    destruct (all_some _ _) as [rest|] eqn:More; [|discriminate]. injection Built as <-.
    change (shell_block b :: graph_blocks rest = shell_block b :: map shell_block bs).
    now rewrite (IH _ eq_refl).
Qed.

Lemma shell_preserves_graph bs :
  func_cfg (map shell_block bs) = func_cfg bs.
Proof.
  destruct bs as [|b bs]; [reflexivity|].
  assert (Edges : forall xs,
    flat_map (fun a => map (fun l => (l,b_label a)) (jump_succs (b_jump a)))
      (map shell_block xs) =
    flat_map (fun a => map (fun l => (l,b_label a)) (jump_succs (b_jump a))) xs).
  { induction xs as [|a rest IH]; [reflexivity|]. cbn [map flat_map]. now rewrite IH. }
  cbn [map]. unfold func_cfg.
  cbn [map flat_map shell_block b_label b_jump].
  rewrite Edges, !map_map. reflexivity.
Qed.

Theorem validated_liveness md f fs :
  valid md = Some true -> In (IFunc f) md -> within_rounds (fn_blocks f) ->
  fused_blocks (fn_params f) (fn_blocks f) = Some fs ->
  exists lin out, temp_liveness fs = Some (lin,out).
Proof.
  intros Valid Fn Small Fused.
  destruct (validated_dominance _ _ Valid Fn) as (_ & _ & b & bs & Blocks & Dom).
  rewrite <- Blocks in Dom. unfold block_intervals in Dom.
  destruct (func_cfg (fn_blocks f)) as [g|] eqn:Graph; [|discriminate].
  pose proof (fusion_graph _ _ _ Fused) as Shape.
  apply (temp_liveness_total _ g).
  - now rewrite Shape, shell_preserves_graph.
  - apply (f_equal (@List.length block)) in Shape. unfold graph_blocks in Shape.
    rewrite !length_map in Shape. unfold within_rounds in Small |- *.
    rewrite Zlength_correct, Shape. now rewrite Zlength_correct in Small.
Qed.


(** ## Storage for the temporaries

    A range needs endpoints and a storage class.
    After the liveness pass we obtain both from
    the frame builder's list of temporaries. *)

Definition storable ps fs :=
  forall n k, In (n,k) (frame_temps ps fs) -> proof_class k = false.

Lemma slots_total ps fs lin out :
  temp_liveness fs = Some (lin,out) -> storable ps fs ->
  exists sl, temp_slots ps fs (sort temp_compare (frame_temps ps fs)) = Some sl.
Proof.
  intros Live Values.
  destruct (computed_ranges_total _ _ _ _ Live Values) as (rs & Ranges).
  unfold temp_slots. unfold computed_ranges in Ranges. rewrite Ranges. eexists. reflexivity.
Qed.

Theorem validated_frame md f fs ret :
  valid md = Some true -> In (IFunc f) md -> within_rounds (fn_blocks f) ->
  fused_blocks (fn_params f) (fn_blocks f) = Some fs ->
  setjmp_sites fs = [] -> storable (body_params f) fs ->
  exists fr, frame_of (setjmp_sites fs) (body_params f) fs ret = Some fr.
Proof.
  intros Valid Fn Small Fused Ordinary Storage.
  destruct (validated_liveness _ _ _ Valid Fn Small Fused) as (lin & out & Live).
  destruct (slots_total _ _ _ _ Live Storage) as (sl & Slots).
  rewrite Ordinary. unfold frame_of. cbn [temp_storage].
  fold (frame_temps (body_params f) fs). rewrite Slots. eexists. reflexivity.
Qed.

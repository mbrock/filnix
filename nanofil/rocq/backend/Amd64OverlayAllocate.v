(** We prove that the production allocator picks the
    register assignment we validated. The argument has
    the greater weight. The addition writes its result
    at point eight, and the next store reads the argument
    at point nine. The intervals therefore intersect at
    the write even though the result has no further use. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive Amd64MovesLive Amd64MovesAllocate
  Amd64Overlay Amd64OverlayFrame Amd64OverlayBlocks Amd64OverlayLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition over_weights count :=
  let rbs := over_rblocks count in
  compute_temp_weights rbs (build_block_weights rbs (collect_backedges rbs) (ZMap.empty Z))
    (ZMap.empty Z).

Lemma over_ranked count wm :
  ranked wm -> ranked (add_weights_rinsts (repeat use_pointer count) 1 wm).
Proof.
  revert wm. induction count as [|count IH]; intros wm Weight; [exact Weight|].
  cbn [repeat add_weights_rinsts use_pointer ri_uses ri_defs add_weights_list].
  apply IH. destruct Weight as (p & y & Order & P0 & Y). exists (p + 1),y.
  unfold add_weight, zmap_find_nat, zmap_add_nat. change (Z.of_nat O) with 0.
  rewrite ZF.add_eq_o by reflexivity. rewrite ZF.add_neq_o by discriminate.
  rewrite P0. split; [lia|now split].
Qed.

Lemma over_candidates count :
  take_candidates_acc candidate_cap
    (msort weighted_tid_cmp
      (collect_eligible_weighted (ZMap.elements over_cm) None (over_weights count) []))
    (ZMap.empty unit) [] =
      (zmap_add_nat 2 tt (zmap_add_nat 0 tt (ZMap.empty unit)),[O;2%nat]).
Proof.
  apply (ranked_candidates P (over_weights count) eq_refl).
  set (initial := add_weights_rinsts [use_pointer;derive_pointer] 1 (ZMap.empty Z)).
  change (ranked (add_weights_rinsts (repeat use_pointer count) 1 initial)).
  apply over_ranked. exists 3,1. split; [lia|now split].
Qed.

(** ## Interval overlap

    The copy proof used the same two-register problem
    with a different point of overlap. We reuse its
    argument that a later touch can only extend an
    interval, and its proof about conflicts in the
    allocator's search. *)

Local Open Scope nat_scope.

Lemma later_stores count pt lh :
  together 8 lh ->
  exists stop ends,
    scan_rinsts_points keep_moves pt (repeat use_pointer count) lh [] =
      (stop,ends,[]) /\ together 8 ends.
Proof.
  revert pt lh. induction count as [|count IH]; intros pt lh Overlap.
  - exists pt,lh. now split.
  - exact (IH (S (S (S (S pt)))) _ (extend_pointer 8 pt _ Overlap)).
Qed.

Definition over_intervals count :=
  let rbs := over_rblocks count in
  build_intervals_blocks keep_moves (build_rb_map rbs (ZMap.empty rblock))
    pointer_in pointer_out [0] true 0 rbs (ZMap.empty (list ival)) [] (ZMap.empty bool).

Lemma over_overlap count :
  exists p y, at_point 8 p /\ at_point 8 y /\
    over_intervals (S count) = (both_intervals p y,[],ZMap.empty bool).
Proof.
  unfold over_intervals. cbn [over_rblocks build_intervals_blocks rb_insts].
  cbn [repeat scan_rinsts_points use_pointer derive_pointer ri_call].
  match goal with
  | |- context[scan_rinsts_points _ ?pt _ ?lh _] =>
    assert (Overlap : together 8 lh) by
      (exists (0,9),(8,8); unfold at_point; cbn [fst snd]; repeat split; try lia; reflexivity);
    destruct (later_stores count pt lh Overlap) as (stop & ends & Scan & p & y & P0 & Y & Tree)
  end.
  rewrite Scan. destruct ends as [tree bst]. cbn [ZMap.this] in Tree. subst tree.
  exists p,y. split; [exact P0|]. split; [exact Y|]. now destruct p, y.
Qed.

Theorem over_allocate count :
  allocate_regs over_cm None [0] (over_rblocks (S count)) = Some move_homes.
Proof.
  unfold allocate_regs. fold (over_weights (S count)). rewrite over_candidates.
  fold keep_moves. rewrite over_liveness.
  change (nset_of_list (filter_keep_acc keep_moves [0] [])) with [0].
  fold (over_intervals (S count)).
  destruct (over_overlap count) as (p & y & P0 & Y & Points). rewrite Points.
  change (collect_phi_partners (over_rblocks (S count)) (ZMap.empty (list nat))) with
    (ZMap.empty (list nat)).
  rewrite (move_color 8 p y P0 Y), over_allocation_valid. reflexivity.
Qed.

Theorem over_accepted x d f fs :
  accepted_map (over_function x d (f :: fs)) (over_plan x d (f :: fs)) over_tm over_cm move_homes.
Proof.
  unfold accepted_map, function_registers. rewrite over_no_setjmp. rewrite over_selected, over_params, over_numbered.
  split; [apply over_allocate|apply over_allocation_valid].
Qed.

Example last_use_matters :
  allocate_regs over_cm None [0] (over_rblocks 0) =
    Some (zmap_add_nat 2 HR10 home_pointer).
Proof. reflexivity. Qed.

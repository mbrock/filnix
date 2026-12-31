(** The ordinary register allocator chooses R10 for the
    address of the buffer. We derive the assignment from
    the weights, live intervals and register preferences
    that the allocator actually computes. The allocation
    validator then accepts the same assignment. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Choosing a candidate

    The pointer gets a positive weight from the first
    store. Additional uses increase that weight. The
    proof temporary has no payload to put in a register. *)

Lemma uses_positive count wm z :
  0 < z -> ZMap.find 0 wm = Some z ->
  exists w, 0 < w /\
    ZMap.find 0 (add_weights_rinsts (repeat use_pointer count) 1 wm) = Some w.
Proof.
  revert wm z. induction count as [|count IH]; intros wm z Pos Weight.
  - now exists z.
  - cbn [repeat add_weights_rinsts use_pointer ri_defs ri_uses add_weights_list].
    apply (IH _ (z + 1)); [lia|].
    unfold add_weight, zmap_find_nat, zmap_add_nat. change (Z.of_nat O) with 0.
    rewrite ZF.add_eq_o by reflexivity. now rewrite Weight.
Qed.

Definition use_weights count :=
  let rbs := use_blocks count in
  compute_temp_weights rbs (build_block_weights rbs (collect_backedges rbs) (ZMap.empty Z))
    (ZMap.empty Z).

Lemma use_candidates count :
  take_candidates_acc candidate_cap
    (msort weighted_tid_cmp
      (collect_eligible_weighted (ZMap.elements patch_cm) None (use_weights (S count)) []))
    (ZMap.empty unit) [] = (zmap_add_nat 0 tt (ZMap.empty unit),[O]).
Proof.
  destruct (uses_positive count (zmap_add_nat 0 1 (ZMap.empty Z)) 1 ltac:(lia) eq_refl)
    as (w & Pos & Weight).
  change (ZMap.find 0 (use_weights (S count)) = Some w) in Weight.
  change (ZMap.elements patch_cm) with ([(0,P);(1,A)]).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite Weight, (proj2 (Z.gtb_lt w 0) Pos). reflexivity.
Qed.

(** ## The interval

    The live interval starts at entry and grows as the
    scan visits later instructions. Its upper endpoint
    does not affect the choice of register because there
    are no other candidates, calls or poll edges. *)

Definition single_interval (lh : ZMap.t (nat * nat)) :=
  exists seg, ZMap.this lh = ZMap.this (zmap_add_nat 0 seg (ZMap.empty (nat * nat))).

Lemma extend_interval pt lh :
  single_interval lh -> single_interval (touch_lo_hi pt 0 lh).
Proof.
  intros [[lo hi] Same]. unfold single_interval, touch_lo_hi.
  destruct lh as [tree bst]. cbn [ZMap.this] in Same. subst tree.
  exists (nat_min lo pt,nat_max hi pt). reflexivity.
Qed.

Lemma scanned_intervals count pt lh :
  single_interval lh ->
  exists stop ends,
    scan_rinsts_points keep_pointer pt (repeat use_pointer count) lh [] =
      (stop,ends,[]) /\ single_interval ends.
Proof.
  revert pt lh. induction count as [|count IH]; intros pt lh One.
  - exists pt,lh. now split.
  - exact (IH (S (S (S (S pt)))) _ (extend_interval pt lh One)).
Qed.

Definition use_intervals count :=
  let rbs := use_blocks count in
  build_intervals_blocks keep_pointer (build_rb_map rbs (ZMap.empty rblock))
    pointer_in pointer_out [O] true O rbs (ZMap.empty (list ival)) [] (ZMap.empty bool).

Lemma pointer_intervals count :
  exists seg,
    use_intervals count =
      (zmap_add_nat 0 [seg] (ZMap.empty (list ival)), [], ZMap.empty bool).
Proof.
  unfold use_intervals. cbn [use_blocks build_intervals_blocks rb_insts].
  match goal with
  | |- context[scan_rinsts_points _ ?pt _ ?lh _] =>
    assert (One : single_interval lh) by (exists (O,O); reflexivity);
    destruct (scanned_intervals count pt lh One) as (stop & ends & Scan & seg & Tree)
  end.
  rewrite Scan. destruct ends as [tree bst]. cbn [ZMap.this] in Tree. subst tree.
  exists seg. reflexivity.
Qed.

(** ## The production allocator

    The sole candidate gets the first available register.
    The allocator runs the validator with that register
    map before returning it to the emitter. *)

Lemma pointer_color seg :
  color_candidates [O] (zmap_add_nat 0 [seg] (ZMap.empty (list ival)))
    [] (ZMap.empty bool) (ZMap.empty (list nat)) init_reg_slots (ZMap.empty hreg) =
      home_pointer.
Proof. now destruct seg. Qed.

Theorem pointer_allocate count :
  allocate_regs patch_cm None [O] (use_blocks (S count)) = Some home_pointer.
Proof.
  unfold allocate_regs. fold (use_weights (S count)). rewrite use_candidates.
  fold keep_pointer. rewrite pointer_liveness.
  change (nset_of_list (filter_keep_acc keep_pointer [O] [])) with [O].
  fold (use_intervals (S count)).
  destruct (pointer_intervals (S count)) as (seg & Points). rewrite Points.
  change (collect_phi_partners (use_blocks (S count)) (ZMap.empty (list nat))) with
    (ZMap.empty (list nat)).
  rewrite pointer_color, pointer_valid. reflexivity.
Qed.

Theorem patch_accepted n x fs :
  accepted_map (patch_function n x fs) (patch_plan n x fs) patch_tm patch_cm home_pointer.
Proof.
  unfold accepted_map, function_registers. rewrite Amd64PatchValid.patch_no_setjmp. rewrite patch_selected, patch_params_body, patch_numbered.
  split; [apply pointer_allocate|apply pointer_valid].
Qed.

(** The argument starts with three uses. The derived
    pointer starts with a definition and a use. Each
    later store adds one to the weight of its destination.
    We show how this count determines which candidate
    gets the allocator's first choice of register.

    Instruction selection can also remove the derived
    pointer entirely. In that case the allocator sees
    only one candidate, even though the class table
    still contains two pointer entries. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse FrameSlots Abi Asm Layout Regs RegsProof
  Amd64Survives Amd64AllocatedChoice Amd64Patch Amd64PatchPlan
  Amd64PatchBlocks Amd64PatchLive Amd64MovesLive Amd64MovesAllocate
  Amd64Overlay Amd64OverlayFrame Amd64OverlayBlocks Amd64OverlayLive
  Amd64PatchAllocate Amd64TwinWords Amd64TwinBlocks Amd64TwinLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition block_weights rbs :=
  compute_temp_weights rbs (build_block_weights rbs (collect_backedges rbs) (ZMap.empty Z))
    (ZMap.empty Z).

Definition priority ws :=
  if 3 + uses_of Base ws <? 2 + uses_of Derived ws then Derived else Base.

Lemma subsequent_weights ws wm p q :
  ZMap.find 0 wm = Some p -> ZMap.find 2 wm = Some q ->
  let new := add_weights_rinsts (map use_destination ws) 1 wm in
  ZMap.find 0 new = Some (p + uses_of Base ws) /\
  ZMap.find 2 new = Some (q + uses_of Derived ws).
Proof.
  revert wm p q. induction ws as [|[[|] x] ws IH]; intros wm p q P0 Q0.
  - cbn [map uses_of add_weights_rinsts]. now rewrite !Z.add_0_r.
  - cbn [map uses_of add_weights_rinsts use_destination fst use_address pointer_id
         ri_uses ri_defs add_weights_list].
    replace (p + (uses_of Base ws + 1)) with (p + 1 + uses_of Base ws) by lia.
    apply IH; unfold add_weight, zmap_find_nat, zmap_add_nat; change (Z.of_nat O) with 0.
    + rewrite ZF.add_eq_o by reflexivity. now rewrite P0.
    + now rewrite ZF.add_neq_o by discriminate.
  - cbn [map uses_of add_weights_rinsts use_destination fst use_address pointer_id
         ri_uses ri_defs add_weights_list].
    replace (q + (uses_of Derived ws + 1)) with (q + 1 + uses_of Derived ws) by lia.
    apply IH; unfold add_weight, zmap_find_nat, zmap_add_nat; change (Z.of_nat 2) with 2.
    + now rewrite ZF.add_neq_o by discriminate.
    + rewrite ZF.add_eq_o by reflexivity. now rewrite Q0.
Qed.

Lemma separate_weights ws :
  let wm := block_weights (separate_blocks ws) in
  ZMap.find 0 wm = Some (3 + uses_of Base ws) /\
  ZMap.find 2 wm = Some (2 + uses_of Derived ws).
Proof.
  set (initial := add_weights_rinsts [use_pointer;derive_pointer;use_address Derived]
    1 (ZMap.empty Z)).
  exact (subsequent_weights ws initial 3 2 eq_refl eq_refl).
Qed.


Definition candidate_list first :=
  match first with Base => [O;2%nat] | Derived => [2%nat;O] end.

Definition candidate_map first :=
  match first with
  | Base => zmap_add_nat 2 tt (zmap_add_nat 0 tt (ZMap.empty unit))
  | Derived => zmap_add_nat 0 tt (zmap_add_nat 2 tt (ZMap.empty unit))
  end.

Definition candidates_for cm wm :=
  take_candidates_acc candidate_cap
    (msort weighted_tid_cmp (collect_eligible_weighted (ZMap.elements cm) None wm []))
    (ZMap.empty unit) [].

Lemma two_candidates wm p q :
  0 < p -> 0 < q ->
  ZMap.find 0 wm = Some p -> ZMap.find 2 wm = Some q ->
  let first := if p <? q then Derived else Base in
  candidates_for twin_cm wm = (candidate_map first,candidate_list first).
Proof.
  intros P0 Q0 P1 Q1 first. unfold candidates_for.
  change (ZMap.elements twin_cm) with ([(0,P);(1,A);(2,P);(3,A)]).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite P1, (proj2 (Z.gtb_lt p 0) P0).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite Q1, (proj2 (Z.gtb_lt q 0) Q0).
  cbn [collect_eligible_weighted eligible_class negb andb].
  unfold msort. cbn [fold_left push_run merge_runs merge merge_steps List.length Nat.add].
  unfold weighted_tid_cmp, first. cbn [fst snd].
  destruct (Z.compare_spec p q).
  - subst q. now rewrite Z.ltb_irrefl.
  - now rewrite (proj2 (Z.ltb_lt p q) ltac:(lia)).
  - now rewrite (proj2 (Z.ltb_ge p q) ltac:(lia)).
Qed.

Theorem separate_candidates ws :
  candidates_for twin_cm (block_weights (separate_blocks ws)) =
    (candidate_map (priority ws),candidate_list (priority ws)).
Proof.
  destruct (separate_weights ws) as [P0 Y].
  pose proof (uses_nonnegative Base ws). pose proof (uses_nonnegative Derived ws).
  exact (two_candidates _ (3 + uses_of Base ws) (2 + uses_of Derived ws) ltac:(lia) ltac:(lia) P0 Y).
Qed.


(** ## One candidate after fusion

    The fused instruction reads the original address.
    Counting the remaining stores can increase its
    weight, but can never introduce another candidate. *)

Lemma weight_absent count wm :
  ZMap.find 2 wm = None ->
  ZMap.find 2 (add_weights_rinsts (repeat use_pointer count) 1 wm) = None.
Proof.
  revert wm. induction count as [|count IH]; intros wm NoneHere; [exact NoneHere|].
  cbn [repeat add_weights_rinsts use_pointer ri_defs ri_uses add_weights_list].
  apply IH. unfold add_weight, zmap_add_nat. now rewrite ZF.add_neq_o by discriminate.
Qed.

Theorem combined_candidates count :
  candidates_for twin_cm (block_weights (combined_blocks count)) =
    (zmap_add_nat 0 tt (ZMap.empty unit),[O]).
Proof.
  set (initial := add_weights_rinsts [use_pointer;use_pair] 1 (ZMap.empty Z)).
  destruct (uses_positive count initial 3 ltac:(lia) eq_refl) as (p & Positive & Here).
  pose proof (weight_absent count initial eq_refl) as Absent.
  set (wm := block_weights (combined_blocks count)).
  change (ZMap.find 0 wm = Some p) in Here. change (ZMap.find 2 wm = None) in Absent.
  unfold candidates_for. change (ZMap.elements twin_cm) with ([(0,P);(1,A);(2,P);(3,A)]).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite Here, (proj2 (Z.gtb_lt p 0) Positive).
  cbn [collect_eligible_weighted eligible_class negb andb].
  now rewrite Absent.
Qed.

Example one_store_breaks_the_tie :
  let tied := [(Base,0);(Derived,1);(Derived,2)] in
  priority tied = Base /\ priority ((Derived,3) :: tied) = Derived.
Proof. now split. Qed.

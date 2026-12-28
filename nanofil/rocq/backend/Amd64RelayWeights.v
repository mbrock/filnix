(** We group loops by the order in which the
    allocator tries their temporaries. Each extra
    store raises the weight of the word and of
    one address. When the destination gets enough
    uses, both can outrank the source pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks Amd64TwinWeights Amd64CopyBlocks Amd64CopyRegisters
  Amd64CopyWeights Amd64Overlay Amd64TwinWords Amd64RelayReads Amd64RelayBlocks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition relay_rank (wm : ZMap.t Z) p y a i j :=
  ZMap.find 0 wm = Some p /\ ZMap.find 1 wm = Some 1 /\
  ZMap.find 2 wm = Some i /\ ZMap.find 4 wm = Some y /\
  ZMap.find 5 wm = Some a /\ ZMap.find 7 wm = Some j /\ ZMap.find 8 wm = None.

Lemma rank_stores ws wm p y a :
  relay_rank wm p y a 4 4 ->
  relay_rank (add_weight 7 4 (add_weights_rinsts
    (map relay_operand ws ++ [relay_decrement]) 4 wm))
    (p + 4 * store_count Base ws)
    (y + 4 * (store_count Base ws + store_count Derived ws))
    (a + 4 * store_count Derived ws) 8 12.
Proof.
  revert wm p y a. induction ws as [|[] ws IH]; intros wm p y a Ranked.
  all: cbn [map app add_weights_rinsts relay_operand relay_decrement ri_uses ri_defs
    add_weights_list store_count].
  { rewrite !Z.add_0_r.
    destruct Ranked as (P0 & Count & I & Word & D & Next & More).
    unfold relay_rank, add_weight, zmap_find_nat, zmap_add_nat.
    change (Z.of_nat 2) with 2. change (Z.of_nat 7) with 7.
    repeat first [rewrite ZF.add_eq_o by reflexivity|rewrite ZF.add_neq_o by discriminate].
    rewrite I, Next. repeat split; assumption. }
  1: replace (p + 4 * (store_count Base ws + 1)) with (p + 4 + 4 * store_count Base ws) by lia.
  1: replace (y + 4 * (store_count Base ws + 1 + store_count Derived ws)) with
      (y + 4 + 4 * (store_count Base ws + store_count Derived ws)) by lia.

  2: replace (a + 4 * (store_count Derived ws + 1)) with (a + 4 + 4 * store_count Derived ws) by lia.
  2: replace (y + 4 * (store_count Base ws + (store_count Derived ws + 1))) with
      (y + 4 + 4 * (store_count Base ws + store_count Derived ws)) by lia.
  all: apply IH.
  all: destruct Ranked as (P0 & Count & I & Word & D & Next & More).
  all: unfold relay_rank, add_weight, zmap_find_nat, zmap_add_nat;
    change (Z.of_nat 0) with 0; change (Z.of_nat 4) with 4; change (Z.of_nat 5) with 5.
  all: repeat first [rewrite ZF.add_eq_o by reflexivity|rewrite ZF.add_neq_o by discriminate].
  all: rewrite Word, ?P0, ?D; repeat split; assumption.
Qed.


Lemma relay_weights ws :
  let b := store_count Base ws in let a := store_count Derived ws in
  relay_rank (block_weights (relay_rblocks ws))
    (12+4*b) (8+4*(b+a)) (8+4*a) 8 12.
Proof.
  unfold block_weights.
  cbn [compute_temp_weights relay_rblocks rb_insts rb_jump_uses rb_phis add_weights_phis
    relay_operands add_weights_rinsts add_weights_list].
  apply rank_stores. repeat split.
Qed.

(** ## Candidate order

    A use in the loop has weight four. The sort
    breaks ties by temporary number. That leaves
    five orders for the allocator to consider. *)

Inductive relay_priority :=
| NoExtra
| BaseOnly
| OneDerived
| WordFirst
| BothFirst.

Definition rank_by_counts b a :=
  if a =? 0 then if b =? 0 then NoExtra else BaseOnly
  else if a =? 1 then OneDerived
  else if a <=? b+1 then WordFirst else BothFirst.

Definition relay_order (pr : relay_priority) : list nat :=
  match pr with
  | NoExtra => [0;7;2;4;5;1]
  | BaseOnly => [0;4;7;2;5;1]
  | OneDerived => [0;4;5;7;2;1]
  | WordFirst => [4;0;5;7;2;1]
  | BothFirst => [4;5;0;7;2;1]
  end%nat.

Definition relay_targets pr :=
  fst (take_candidates_acc candidate_cap (map (fun i => (0,i)) (relay_order pr))
    (ZMap.empty unit) []).

Lemma prefer_lower w v i j : w <= v -> (j < i)%nat ->
  weighted_tid_cmp (w,i) (v,j) = Datatypes.Gt.
Proof.
  intros H Order. destruct (Z.eq_dec w v) as [->|Ne]; [|apply lighter_tid; lia].
  unfold weighted_tid_cmp. cbn [fst snd]. rewrite Z.compare_refl.
  apply Nat.compare_gt_iff. lia.
Qed.

Lemma prefer_higher w v i j : w >= v -> (i < j)%nat ->
  weighted_tid_cmp (w,i) (v,j) = Datatypes.Lt.
Proof.
  intros H Order. destruct (Z.eq_dec w v) as [->|Ne]; [|apply heavier_tid; lia].
  unfold weighted_tid_cmp. cbn [fst snd]. rewrite Z.compare_refl.
  apply Nat.compare_lt_iff. lia.
Qed.


Lemma ranked_relay wm b a :
  0 <= b -> 0 <= a ->
  relay_rank wm (12+4*b) (8+4*(b+a)) (8+4*a) 8 12 ->
  let pr := rank_by_counts b a in
  candidates_for relay_cm wm = (relay_targets pr, relay_order pr).
Proof.
  intros PosB PosA (P0 & Count & I & Word & D & Next & More).
  unfold candidates_for.
  change (ZMap.elements relay_cm) with
    ([(0,P);(1,L);(2,L);(3,A);(4,L);(5,P);(6,A);(7,L);(8,W)]).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite P0, (proj2 (Z.gtb_lt (12+4*b) 0) ltac:(lia)).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite Count, I, Word, (proj2 (Z.gtb_lt (8+4*(b+a)) 0) ltac:(lia)), D,
    (proj2 (Z.gtb_lt (8+4*a) 0) ltac:(lia)), Next, More.
  change (msort weighted_tid_cmp _) with
    (msort weighted_tid_cmp [(12,7%nat);(8+4*a,5%nat);(8+4*(b+a),4%nat);
      (8,2%nat);(1,1%nat);(12+4*b,0%nat)]).
  unfold msort, rank_by_counts. cbn [fold_left push_run merge_runs merge merge_steps List.length Nat.add].
  destruct (a =? 0) eqn:NoDerived.
  1: apply Z.eqb_eq in NoDerived; destruct (b =? 0) eqn:Zero;
    [apply Z.eqb_eq in Zero|apply Z.eqb_neq in Zero].
  3: apply Z.eqb_neq in NoDerived; destruct (a =? 1) eqn:One;
    [apply Z.eqb_eq in One|apply Z.eqb_neq in One].
  4: destruct (a <=? b+1) eqn:Placed;
    [apply Z.leb_le in Placed|apply Z.leb_gt in Placed].
  all: repeat match goal with
  | |- context[weighted_tid_cmp (?w,?i) (?v,?j)] =>
      first [rewrite (prefer_lower w v i j ltac:(lia) ltac:(lia))
        |rewrite (prefer_higher w v i j ltac:(lia) ltac:(lia))
        |rewrite (lighter_tid w v i j ltac:(lia))
        |rewrite (heavier_tid w v i j ltac:(lia))];
      cbn [merge_steps List.length Nat.add]
  end.
  all: reflexivity.
Qed.

Definition relay_priority_of ws :=
  rank_by_counts (store_count Base ws) (store_count Derived ws).

Theorem relay_candidates ws :
  let pr := relay_priority_of ws in
  candidates_for relay_cm (block_weights (relay_rblocks ws)) =
    (relay_targets pr, relay_order pr).
Proof.
  destruct (count_stores ws) as (PosB & PosA & _).
  exact (ranked_relay _ _ _ PosB PosA (relay_weights ws)).
Qed.

Example different_orders :
  map relay_priority_of [[];[Base];[Derived];[Base;Derived;Derived];[Derived;Derived]] =
    [NoExtra;BaseOnly;OneDerived;WordFirst;BothFirst].
Proof. reflexivity. Qed.

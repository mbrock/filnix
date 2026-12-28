(** We prove the result of register selection one
    choice at a time. Knowing the proposed assignment
    lets us state the conflict tests at the next
    choice before we prove the earlier ones. This
    keeps each test small when live intervals depend
    on the length of a block. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Maps.
From Backend Require Import Regs RegsProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** This relation follows the allocator in the
    case where every candidate has a live interval
    and receives a register. It asks for the first
    free register in the actual preference order. *)
Fixpoint colors_as (home : nat -> hreg) (cands : list nat)
    (ivm : ZMap.t (list ival)) (calls : list nat) (polls : ZMap.t bool)
    (partners : ZMap.t (list nat)) (st : reg_slots_state) (rm : ZMap.t hreg) : Prop :=
  match cands with
  | [] => True
  | tid :: rest =>
    match zmap_find_nat tid ivm with
    | None | Some [] => False
    | Some ivs =>
      let crosses_poll := match zmap_find_nat tid polls with Some b => b | None => false end in
      let crosses := crosses_poll || ivals_hit_points ivs calls in
      let pregs := partner_regs_acc (nset_at tid partners) rm crosses [] in
      let base := if crosses then callee_saved_hregs else caller_saved_hregs ++ callee_saved_hregs in
      let r := home tid in
      pick_free_hreg (append_unique_hregs pregs base) ivs st = Some r /\
      colors_as home rest ivm calls polls partners
        (update_reg_ivals r (ivals_union (lookup_reg_ivals r st) ivs) st)
        (zmap_add_nat tid r rm)
    end
  end.

Theorem colors_as_result home cands ivm calls polls partners st rm :
  colors_as home cands ivm calls polls partners st rm ->
  color_candidates cands ivm calls polls partners st rm =
    fold_left (fun m i => zmap_add_nat i (home i) m) cands rm.
Proof.
  revert st rm. induction cands as [|i rest IH]; intros st rm; [reflexivity|].
  cbn [colors_as color_candidates fold_left].
  destruct (zmap_find_nat i ivm) as [[|iv ivs]|]; [contradiction| |contradiction].
  intros [Pick Later]. rewrite Pick. now apply IH.
Qed.

(** The allocator can reuse a register when one
    interval ends strictly before the next starts. *)
Lemma reuse_after lo end1 start2 hi :
  end1 < start2 -> ivals_disjoint [(start2,hi)] [(lo,end1)] = true.
Proof.
  intro Early. unfold ivals_disjoint. cbn [List.length Nat.add ivals_disjoint_fuel].
  rewrite (proj2 (nat_ltb_spec end1 start2) Early). now destruct (nat_ltb hi lo).
Qed.

Lemma reuse_before lo end1 start2 hi :
  end1 < start2 -> ivals_disjoint [(lo,end1)] [(start2,hi)] = true.
Proof.
  intro Early. unfold ivals_disjoint. cbn [List.length Nat.add ivals_disjoint_fuel].
  now rewrite (proj2 (nat_ltb_spec end1 start2) Early).
Qed.


Lemma overlap_first lo hi start stop rest :
  start <= hi -> lo <= stop ->
  ivals_disjoint [(start,stop)] ((lo,hi) :: rest) = false.
Proof.
  intros L H. unfold ivals_disjoint. cbn [List.length Nat.add ivals_disjoint_fuel].
  destruct (nat_ltb stop lo) eqn:E; [apply nat_ltb_spec in E; lia|].
  destruct (nat_ltb hi start) eqn:F; [apply nat_ltb_spec in F; lia|reflexivity].
Qed.

Lemma separate_intervals lo hi start stop :
  lo <= hi -> S hi < start ->
  ivals_union [(lo,hi)] [(start,stop)] = [(lo,hi);(start,stop)] /\
  ivals_union [(start,stop)] [(lo,hi)] = [(lo,hi);(start,stop)].
Proof.
  intros Ordered Gap.
  unfold ivals_union. cbn [ivals_union_acc ival_push_acc List.length Nat.add fst snd].
  rewrite (proj2 (nat_leb_spec lo start) ltac:(lia)).
  destruct (nat_leb start lo) eqn:E; [apply nat_leb_spec in E; lia|].
  cbn [ivals_union_acc ival_push_acc fst snd].
  destruct (nat_leb start (S hi)) eqn:F; [apply nat_leb_spec in F; lia|now split].
Qed.

(** The first two candidates in a register class
    suffice for many small loop bodies. *)
Lemma first_free ivs st order first rest :
  order = first :: rest ->
  ivals_disjoint ivs (lookup_reg_ivals first st) = true ->
  pick_free_hreg order ivs st = Some first.
Proof. intros -> Free. cbn [pick_free_hreg]. now rewrite Free. Qed.

Lemma second_free ivs st order first second rest :
  order = first :: second :: rest ->
  ivals_disjoint ivs (lookup_reg_ivals first st) = false ->
  ivals_disjoint ivs (lookup_reg_ivals second st) = true ->
  pick_free_hreg order ivs st = Some second.
Proof. intros -> Taken Free. cbn [pick_free_hreg]. now rewrite Taken, Free. Qed.

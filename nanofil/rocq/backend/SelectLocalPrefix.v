(** If a loop allocates a local twice, the second allocation can
    exhaust the space the caller reserved. We check that no jump
    returns to the first [[block]] and that the function allocates
    all its locals there before it checks any local address. The
    call family must also show that each direct call before the last
    allocation leaves room for the remaining locals. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Validate Dominance.
Import ListNotations.

Fixpoint prefix (ins : list inst) (left : nat) :=
  match left, ins with
  | O, _ => true
  | S k, LocalAlloc _ _ :: rest => prefix rest k
  | S _, Let _ _ (CheckLocal _ _ _ _ _) _ :: _ => false
  | S _, Call _ (Global _) _ :: rest => prefix rest left
  | S _, Call _ _ _ :: _ | S _, RawCall _ _ _ :: _ => false
  | S _, _ :: rest => prefix rest left
  | _, _ => false end.

Definition once f := match fn_blocks f with
  | [] => false
  | b :: _ => prefix (b_insts b) (length (local_objects f)) &&
      forallb (fun block => forallb (fun t => negb (name_eqb (edge_label t) (b_label b)))
        (jump_targets (b_jump block))) (fn_blocks f)
  end.

Definition declarations ins := flat_map (fun i => match i with
  | LocalAlloc x n => [(x,n)] | _ => [] end) ins.

Lemma enough ins left : prefix ins left = true -> (left <= length (declarations ins))%nat.
Proof.
  revert left. induction ins as [|i ins IH]; intros [|k] H; try discriminate; try lia.
  destruct i; try discriminate; try exact (IH _ H).
  - destruct o; try discriminate; exact (IH _ H).
  - destruct callee; try discriminate; exact (IH _ H).
  - simpl. now apply le_n_S,IH.
Qed.

Lemma entry_only f b bs : once f = true -> fn_blocks f = b :: bs ->
  local_objects f = declarations (b_insts b) /\
  forall block t, In block (fn_blocks f) -> In t (jump_targets (b_jump block)) -> edge_label t <> b_label b.
Proof.
  unfold once,local_objects. intros H Blocks. rewrite Blocks in *. apply andb_true_iff in H as [Start Edges].
  split.
  - pose proof (enough _ _ Start) as Bound. cbn [flat_map] in Bound |- *. fold (declarations (b_insts b)) in *.
    rewrite length_app in Bound. destruct (flat_map _ bs); [now rewrite app_nil_r|simpl in Bound; lia].
  - intros block t At Edge. apply forallb_forall with (x:=block) in Edges; [|exact At].
    apply forallb_forall with (x:=t) in Edges; [|exact Edge]. now apply negb_true_iff,name_eqb_false in Edges.
Qed.

(** At the first check of a local address the prefix must
    already have accounted for every declaration. This also holds
    for a suffix in any of the other blocks. *)
Lemma past_prefix f b before i rest : once f = true -> In b (fn_blocks f) ->
  b_insts b = before ++ i::rest ->
  (forall k, prefix (i::rest) (S k) = false) -> declarations (i::rest) = [].
Proof.
  intros Once Member Body Stop. destruct (fn_blocks f) as [|entry blocks] eqn:Blocks; [contradiction|].
  destruct (entry_only _ _ _ Once Blocks) as [Only _].
  destruct Member as [<-|Member].
  - unfold once in Once. rewrite Blocks in Once. apply andb_true_iff in Once as [Check _].
    rewrite Only,Body in Check. clear Body.
    assert (Bound : forall xs k, prefix (xs ++ i::rest) k = true -> (k <= length (declarations xs))%nat).
    { induction xs as [|a xs IH]; intros [|k] H; try lia.
      - cbn [app] in H. rewrite (Stop k) in H. discriminate.
      - destruct a; try discriminate; try exact (IH _ H).
        + destruct o; try discriminate; exact (IH _ H).
        + destruct callee; try discriminate; exact (IH _ H).
        + simpl. now apply le_n_S,IH. }
    specialize (Bound _ _ Check). unfold declarations in Bound. rewrite flat_map_app,length_app in Bound.
    apply length_zero_iff_nil. unfold declarations. lia.
  - unfold local_objects in Only. rewrite Blocks in Only. cbn [flat_map] in Only.
    assert (Empty : flat_map (fun block => declarations (b_insts block)) blocks = []).
    { apply (app_inv_head (declarations (b_insts entry))). rewrite app_nil_r. exact Only. }
    assert (NoneHere : declarations (b_insts b) = []).
    { destruct (declarations (b_insts b)) as [|p ps] eqn:E; [reflexivity|].
      assert (Found : In p (flat_map (fun block => declarations (b_insts block)) blocks))
        by (apply in_flat_map; exists b; rewrite E; now auto with datatypes).
      now rewrite Empty in Found. }
    rewrite Body in NoneHere. unfold declarations in NoneHere. rewrite flat_map_app in NoneHere. now apply app_eq_nil in NoneHere as [_ E].
Qed.

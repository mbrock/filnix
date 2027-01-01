(** The first store to a local can precede another local's declaration.
    The [[validator]] compares the index of each local check with the
    index of its own allocation. That comparison tells us which branch
    of the live frame invariant to use, even with declarations pending. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Validate Dominance.
From Backend Require Import SelectLocalPrefix.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope Z_scope.
Module P := PizlonateProof.

(** The entry block contains every declaration. In that block a pending
    declaration would give the checked name a second index, since the
    check has already found a smaller one. *)
Lemma checked_before f b before q x off n r al rest :
  valid_locals f = true -> In b (fn_blocks f) ->
  b_insts b = before ++ Let q A (CheckLocal x off n r al) [] :: rest ->
  existsb (fun p => name_eqb x (fst p)) (declarations rest) = false.
Proof.
  intros Good Member Body. rewrite P.checked_locals_form in Good.
  unfold P.locals_for,local_objects in Good.
  destruct (fn_blocks f) as [|entry blocks] eqn:Blocks; [contradiction|].
  cbn [flat_map] in Good. rewrite !andb_true_iff in Good.
  destruct Good as [[Unique _] [Count All]].
  set (ds := P.declares P.alloc (b_insts entry)) in *.
  assert (Names : map fst ds = map fst (declarations (b_insts entry))) by
    (unfold ds; rewrite P.declared_names; reflexivity).
  destruct (existsb _ _) eqn:Later; [|reflexivity].
  apply existsb_exists in Later as [[y size] [Pending Eq]]. cbn [fst] in Eq.
  apply name_eqb_true in Eq. subst y. exfalso.
  destruct Member as [<-|Member].
  - apply forallb_forall with (x:=entry) in All; [|now left].
    pose proof (proj1 (P.check_each_index (fun j i =>
      P.declared_before (name_eqb (b_label entry) (b_label entry)) ds j (P.local_target i)) _) All
      before _ rest Body) as Earlier.
    cbn [P.declared_before P.local_target] in Earlier. rewrite term_eqb_refl in Earlier.
    assert (Fresh : NoDup (map fst ds)).
    { rewrite Names. rewrite map_app in Unique. exact (@NoDup_app_remove_r _ _ _ (P.nodup_names _ Unique)). }
    apply in_flat_map in Pending as (i & I & Obj). apply in_split in I as (pre & post & ->).
    set (prior := before ++ Let q A (CheckLocal x off n r al) [] :: pre).
    assert (Hit : In (x,P.pos prior) ds).
    { unfold ds. apply P.declared_member. exists prior,i,post,size. split; [|now split].
      unfold prior. now rewrite Body,<- app_assoc. }
    rewrite (P.lookup_unique _ _ _ Fresh Hit) in Earlier. cbn [negb orb] in Earlier.
    apply Z.ltb_lt in Earlier. unfold prior,P.pos in Earlier. rewrite length_app in Earlier.
    cbn [length] in Earlier. lia.
  - set (later := flat_map (fun block => declarations (b_insts block)) blocks).
    assert (Found : In (x,size) later).
    { apply in_flat_map. exists b. split; [exact Member|]. rewrite Body. unfold declarations.
      rewrite flat_map_app. apply in_or_app. now right. }
    change (Nat.eqb (length ds) (length (declarations (b_insts entry) ++ later)) = true) in Count.
    apply Nat.eqb_eq in Count. rewrite length_app,<- (length_map fst ds),Names,length_map in Count.
    destruct later; [contradiction|cbn [length] in Count; lia].
Qed.

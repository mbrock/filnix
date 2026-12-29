(** A function can overwrite a local while a dead pointer still
    occupies a slot that the collector scans. We show that the compiler
    puts the local's data and its counted array outside the ordinary
    [[root]] slots, even when no temporary names the slot. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Fuse FrameSlots Abi Layout Regs Amd64Layout Amd64Survives
  Amd64StaticUsesLines Amd64AllocatedOffsets Amd64LocalAccessLayout Amd64LocalAccessSeparate
  Amd64Machine SelectRep SelectLocalInit SelectLocalApart.
From Backend Require RegsProof Amd64EmitPools SelectRoots.
Import ListNotations.
Local Open Scope Z_scope.

Lemma suffix sy f pl id : lower_function sy f = Some pl ->
  let p := entry_plan f pl in let fr := pl_frame p in
  (forall src, ~ In (KStackAux id,src) (fr_aliases fr)) /\
  exists pre post, fr_roots fr = pre ++ post /\ Zlength pre = SelectRoots.count p /\ ~ In (KStackAux id) pre.
Proof.
  unfold lower_function,Abi.frame_of. intro Lower.
  destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:Storage in Lower; [|discriminate].
  destruct (all_some _ _) in Lower; [|discriminate]. destruct (public_object _) in Lower; [|discriminate].
  assert (Fresh : ~ In (KStackAux id) roots /\ forall src, ~ In (KStackAux id,src) als).
  { unfold temp_storage in Storage. destruct (setjmp_sites _) in Storage.
    - destruct (temp_slots _ _ _) in Storage; [|discriminate]. injection Storage as <- <- <-. split.
      + intros H. apply in_map_iff in H as [? [Bad _]]. discriminate.
      + intros src H. apply in_flat_map in H as [[m [pool i]] [_ Pair]]. destruct pool; cbn in Pair; intuition discriminate.
    - destruct (_ || _) in Storage; [discriminate|]. injection Storage as <- <- <-. split; [|intros src []].
      intros H. apply in_flat_map in H as [[m k] [_ Pair]]. destruct k; cbn in Pair; intuition discriminate. }
  injection Lower as <-. unfold entry_plan,share_param_lowers,SelectRoots.count. destruct Fresh as [Root Alias].
  destruct (shared_flights f); cbn [pl_frame fr_roots fr_aliases pl_sites pl_nlocals]; split.
  1: exact Alias.
  2: { intros src H. unfold share_aliases in H. apply in_map_iff in H as [[key value] [Same InA]].
       destruct key; cbn [fst] in Same; try discriminate; try (injection Same as -> ->; now apply (Alias src)).
       repeat match type of Same with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  all: rewrite !app_assoc,<- app_assoc; do 2 eexists; split; [reflexivity|]; split.
  all: try solve [rewrite !Zlength_correct,!length_app,!length_map; lia].
  all: rewrite !in_app_iff; intros [[Bad|Bad]|Bad]; [now elim Root|apply in_flat_map in Bad as [[m k] [_ Pair]]; destruct k; cbn in Pair; intuition discriminate|apply in_map_iff in Bad as [? [Bad _]]; discriminate].
Qed.

Lemma root_depth base keys tab start id limit :
  ~ In (KStackAux id) (firstn (Z.to_nat (limit-start)) keys) ->
  (forall d, nm_find (key_term (KStackAux id)) tab = Some d -> d <= base-16-8*limit) ->
  forall d, nm_find (key_term (KStackAux id)) (fst (fold_left (lower_slot base) keys (tab,start))) = Some d ->
    d <= base-16-8*limit.
Proof.
  revert tab start. induction keys as [|key keys IH]; intros tab start Miss Prior; [exact Prior|].
  cbn [fold_left lower_slot]. apply IH.
  - destruct (Z_lt_ge_dec start limit).
    + replace (Z.to_nat (limit-start)) with (S (Z.to_nat (limit-(start+1)))) in Miss by lia.
      intros Bad. apply Miss. now right.
    + replace (Z.to_nat (limit-(start+1))) with O by lia. intros [].
  - intros d. rewrite nm_find_add. destruct (name_eqb _ _) eqn:E; [|apply Prior].
    apply term_eqb_eq,RegsProof.key_term_inj in E. subst key. intros Eq. injection Eq as <-.
    change (base-16-8*start <= base-16-8*limit). destruct (Z_lt_ge_dec start limit); [|lia].
    replace (Z.to_nat (limit-start)) with (S (Z.to_nat (limit-(start+1)))) in Miss by lia. elim Miss. now left.
Qed.

Theorem outside_row md f pl rc id obj root s i j :
  let sy := module_symbols md in let p := entry_plan f pl in
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> storage rc id = Some (obj,root) ->
  0 <= i < SelectRoots.count p -> 0 <= j < 8 ->
  ~ occupies s obj root (at_slot s (cx_base (rc_cx rc)-16-8*i)+j).
Proof.
  intros sy p Valid Fn Lower Ctx Store Range Byte.
  destruct (suffix _ _ _ id Lower) as (Alias & pre & post & Roots & Len & Miss).
  pose proof (Amd64EmitPools.entry_locals _ _ _ _ Valid Fn Lower) as Sized.
  unfold storage in Store. destruct (nm_find _ _) as [o|] eqn:Obj; [|discriminate].
  destruct (slot _ _) as [r|] eqn:Slot; [|discriminate]. injection Store as <- <-.
  unfold allocated_context in Ctx. destruct (number_func_blocks _ _) as [[[tm cm] names] total].
  destruct (allocate_regs _ _ _ _) as [rm|]; [|discriminate]. injection Ctx as <-.
  unfold slot in Slot. cbn [rc_cx] in Slot,Obj |- *. fold p in Slot,Obj,Sized,Alias,Roots,Len |- *.
  unfold build_rctx in Slot,Obj |- *. cbn zeta in Slot,Obj |- *.
  assert (Empty : bounded_by nm_empty 0) by (intros q d E; rewrite nm_find_empty in E; discriminate).
  match goal with |- context [fold_left plain_slot ?ks _] =>
    assert (Sizes : forall x n, In (KLocal x n) ks -> 0 <= n) by
      (intros x n H; unfold rplain_keys in H; apply filter_In in H; exact (Sized x n (proj1 H)));
    pose proof (reserve_objects ks Sizes) as Reserved;
    pose proof (plain_slots_bounded ks nm_empty nm_empty 0 Sizes ltac:(lia) eq_refl Empty) as Plain end.
  destruct (fold_left plain_slot _ _) as [[slots locals] used]. destruct Plain as [_ [_ Bound]].
  rewrite RegsProof.place_callee_saves_spec in Slot,Obj |- *. set (base := _ + sixteen + _) in *.
  cbn [rc_cx cx_base cx_slots cx_locals] in Slot,Obj |- *.
  destruct (fold_left (lower_slot _) _ _) as [tab idx] eqn:Table in Slot,Obj |- *.
  cbn [rc_cx cx_base cx_slots cx_locals] in Slot,Obj |- *.
  destruct (Amd64AllocatedOffsets.source_key _ _ _ _ Slot) as (src & [<-|Bad] & Found); [|now elim (Alias src)].
  pose proof (proj1 (Reserved id o Obj)) as Bounds. unfold local_bounds in Bounds.
  assert (Room : used <= base-16-8*SelectRoots.count p).
  { unfold base,eight,sixteen. rewrite Roots,<- Len,!Zlength_correct,length_app. lia. }
  assert (R : r <= base-16-8*SelectRoots.count p).
  { eapply (root_depth base (fr_roots (pl_frame p)) slots 0 id _).
    - rewrite Z.sub_0_r,<- Len,Zlength_correct,Nat2Z.id,Roots,firstn_app,firstn_all,Nat.sub_diag,app_nil_r. exact Miss.
    - intros d H. specialize (Bound _ _ H). lia.
    - rewrite Table. exact Found. }
  unfold occupies,at_slot. lia.
Qed.

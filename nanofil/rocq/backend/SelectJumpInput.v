(** The validator allows a branch to read the low word of a long.
    A pointer return needs its address and a root slot. We recover
    both kinds of input from the declared class and the allocation. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Abi Layout Regs Located LocatedAllocation
  Amd64StaticUsesLines Amd64Survives Amd64EmitAllocation SelectLayout
  SelectDriver SelectFamilies SelectOrigin SelectJumpRead.
From Backend Require LocatedBindings LocatedSlots LocatedCuts LocatedBranch
  Amd64WordCompiler Amd64EmitFrame Amd64AllocatedDestination.
Import ListNotations.

Definition input x k v := match k with
  | W | L => integer_source x k v
  | P => pointer_source x v
  | Single | Double => word_input x k v
  | _ => true end.

Section File.
Context (md : Syntax.module) (sy : symbols) (x : plan_item).
Let f := fn x.
Let pl := lowered x.
Let rc := context x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis L : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.

Lemma home n k : In (n,k) (temp_defs f) -> proof_class k = false ->
  In n (materialized f (allocated_blocks pl)) ->
  word_input x k (Tmp n) = true /\ (k = P -> root_slot x n = true).
Proof.
  intros Def Class Kept. pose proof (LocatedBindings.inventory_in f _ Def) as Inv.
  assert (Home : has_home (function_temps f) (materialized f (allocated_blocks pl)) n = true).
  { unfold has_home. apply andb_true_iff. split.
    - apply existsb_exists. exists n. split; [exact Kept|now apply name_eqb_true].
    - destruct (lookup _ _) as [t|] eqn:E; [|reflexivity].
      destruct (lookup_some_in _ _ _ _ E) as (a & Eq & I). apply name_eqb_true in Eq. subst a.
      rewrite (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) I Inv).
      destruct k; discriminate || reflexivity. }
  assert (Temp : has_temp x n k = true).
  { apply existsb_exists. exists (n,k). split; [exact Inv|]. cbn [fst snd].
    rewrite (proj2 (name_eqb_true _ _) eq_refl). destruct k; reflexivity. }
  pose proof (LocatedSlots.slot_context _ _ _ _ C) as Selected. split.
  - destruct (Amd64WordCompiler.chosen_registers _ _ _ _ Selected)
      as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
    pose proof (proj2 (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) n k V M L Numbers Pass Def Class)) as H.
    rewrite <- Eq in H. unfold Amd64EmitFrame.usable_home in H.
    unfold word_input,register_input,spilled. rewrite Temp. unfold placement_of.
    cbn [allocated_placement pm_home]. unfold temp_home. fold f pl rc. rewrite Home. cbn [key_pm_loc].
    destruct (nm_find _ _); [reflexivity|]. destruct H as (off & -> & _). reflexivity.
  - intro Eq. subst k. destruct (Amd64AllocatedDestination.selected_pointer_root _ _ _ _ _ _ V M L Selected Def)
      as (_ & off & Slot & _). unfold root_slot,placement_of. cbn [allocated_placement pm_lower].
    unfold lower_home. fold f pl rc. now rewrite Home,Slot.
Qed.

Lemma operand b eb j v k : In b (fn_blocks f) -> In eb (allocated_blocks pl) ->
  eb_jump eb = EJumpPlain j -> j = lower_jump (fn_ret f) (pl_return pl) (b_jump b) ->
  incl (value_temps [v]) (jump_uses (b_jump b)) -> valid_use (temp_defs f) k v = true -> input x k v = true.
Proof.
  intros B Block J Eq Use Ok. destruct v as [n|z|g]; [|destruct k; reflexivity|discriminate].
  unfold valid_use in Ok. destruct (lookup _ _) as [t|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (a & Name & Def). apply name_eqb_true in Name. subst a.
  destruct (proof_class k) eqn:Proof; [destruct k; discriminate || reflexivity|].
  assert (Class : proof_class t = false) by (destruct k,t; discriminate || reflexivity).
  assert (Read : In n (jump_uses (b_jump b))) by (apply Use; now left).
  assert (Retain : In n (pjump_uses j)) by (rewrite Eq; now apply (proj2 (LocatedBranch.lowered_jump _ _ _))).
  pose proof (materialized_read _ _ _ _ _ _ _ _ L B Read Block J Retain (LocatedBindings.inventory_in _ _ Def) Class) as Kept.
  destruct (home _ _ Def Class Kept) as [Word Root].
  destruct k,t; try discriminate; try reflexivity; cbn [input]; unfold integer_source,pointer_source;
    rewrite Word; try reflexivity.
  - apply orb_true_iff. now right.
  - now rewrite (Root eq_refl).
Qed.

Theorem origin eb j : In eb (allocated_blocks pl) -> eb_jump eb = EJumpPlain j ->
  exists src, j = lower_jump (fn_ret f) (pl_return pl) src /\
    return_protocol (fn_ret f) = Some (pl_return pl) /\ valid_jump f (temp_defs f) src = true /\
    forall v k, incl (value_temps [v]) (jump_uses src) -> valid_use (temp_defs f) k v = true -> input x k v = true.
Proof.
  intros Block J. destruct (block_source _ _ _ _ L Block) as (b & gs & B & _ & _ & _ & _ & _ & End & _).
  rewrite J in End. destruct (lowered_blocks _ _ _ L) as (payload & reads & Protocol & _).
  assert (Ret : pl_ret pl = fn_ret f).
  { pose proof L as Lower. unfold lower_function in Lower. repeat match type of Lower with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Lower as <-; reflexivity. }
  rewrite Ret in End. exists (b_jump b). split; [exact (proj1 End)|]. split; [exact Protocol|].
  split; [exact (proj2 (proj2 (LocatedBindings.block_checks _ _ _ V M B)))|].
  intros v k. exact (operand b eb j v k B Block J (proj1 End)).
Qed.
End File.

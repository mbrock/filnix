(** When a function allocates another local, the collector can still
    find the pointers in the earlier ones. The new [[aux]] array
    contributes only zeros until the first pointer store. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import SelectFootprint Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64StaticUsesLines
  Located Gimso SelectRep SelectRuntime SelectRetained SelectLocalInit SelectLocalFrame SelectLocalSpace
  SelectLocalApart SelectLocalRoots SelectLocalHomes SelectAuxLocal SelectCopy.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fresh_homes w md c f pl rc st locals cs b ins rest j m fuel s u v K ro x n base obj root :
  let next := allocated m (local_req n) base in
  get_reg S64 RBP u = stack s - 8 -> get_reg S64 RBP v = stack s - 8 ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  SelectLocalState.live w md c (at_inst f st locals cs b ins j m fuel) u ->
  local_homes w md c (at_inst f st locals cs b ins j m fuel) u K ro ->
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) -> fresh m (local_req n) base ->
  (forall i, 0 <= i < ls_padded obj -> bytes v (at_slot s (ls_aux obj)+8+i) mod 256 = 0) ->
  (forall a, ~ occupies s obj root a -> bytes v a = bytes u a) -> metadata_kept w u v ->
  local_homes w md c (at_inst f st (put x (Some (new_id m base)) locals) cs b rest j next fuel) v (Track (fun d => K d /\ d <> new_id m base) (handles K)) ro.
Proof.
  intros next Before After Plan Ctx Live Homes Test X Fresh Zero Keep Meta.
  unfold local_homes. rewrite After. cbn [at_inst lc_frame lf_fn lf_locals lc_mem]. cbn zeta.
  intros pl' rc' P C F y k d other slot' Member At Layout Y i I.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  rewrite lookup_put_name in At. destruct (name_eqb y x) eqn:E.
  - apply name_eqb_true in E. subst y. rewrite X in Y. injection Y as <- <-. injection At as <-.
    assert (k = n) by (unfold layout_ok in Test,Layout; rewrite X in Test,Layout; rewrite !andb_true_iff,!Z.eqb_eq in Test,Layout; lia).
    subst k. assert (Empty : local_cap next (new_id m base) n i = CNone).
    { unfold local_cap. destruct (8*i+8 <=? n) eqn:Fit; [|reflexivity]. apply Z.leb_le in Fit.
      cbn [next allocated new_id addr m_aux local_req req_extent].
      rewrite (proj2 (Z.leb_le base (base+8*i)) ltac:(lia)),(proj2 (Z.ltb_lt (base+8*i) (base+n)) ltac:(lia)). reflexivity. }
    assert (Word : contents s v (ls_aux obj-8-8*i) = 0).
    { apply clear_word. intros t T. replace (at_slot s (ls_aux obj-8-8*i)+t) with
        (at_slot s (ls_aux obj)+8+(8*i+t)) by (unfold at_slot; lia).
      apply Zero. pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (ls_padded obj) 8 ltac:(lia)). lia. }
    unfold contents,at_slot in Word. rewrite Empty,Word. left. left. split; [constructor|now left].
  - apply name_eqb_false in E. specialize (Homes pl rc Plan Ctx F y k d other slot' Member At Layout Y i I).
    assert (Word : contents s v (ls_aux other-8-8*i) = contents s u (ls_aux other-8-8*i)).
    { apply read_at_agree. intros t T. apply Keep. eapply apart; [exact Test|exact X|exact Member|congruence|exact Y|].
      left. change (0 <= t < 8) in T. unfold at_slot. pose proof (Z.div_mod (ls_padded other) 8 ltac:(lia)).
      pose proof (Z.mod_pos_bound (ls_padded other) 8 ltac:(lia)). lia. }
    assert (Same : local_cap next d k i = local_cap m d k i).
    { unfold local_cap. destruct (8*i+8 <=? k) eqn:Fit; [|reflexivity]. apply Z.leb_le in Fit.
      destruct (Live ltac:(change (local_objects f <> []); intro Bad; rewrite Bad in Member; contradiction)) as (_ & _ & _ & _ & _ & _ & _ & _ & All).
      destruct (All pl rc Plan Ctx y k Member) as [_ Own]. cbn [at_inst lc_frame lf_locals lc_mem] in Own.
      destruct (existsb _ _) in Own; [destruct Own as [H _]; congruence|].
      destruct Own as (d' & Eq & _ & _ & _ & Reg & Ex & _). rewrite At in Eq. injection Eq as <-.
      exact (proj2 (proj2 (old_byte _ _ _ _ _ _ Fresh Reg eq_refl eq_refl (Ex (8*i) ltac:(lia))))). }
    rewrite Before in Homes. unfold contents,at_slot in Word. rewrite Word,Same. eapply home_change; [eapply old_home; [exact (unused_id m base)|exact Homes]|reflexivity|auto|auto|auto|exact Meta].
Qed.

(** A check can renew the bounds of an earlier one
    and test the right to write again. In the relay
    loop this works exactly when both words start at
    the same address. We compute the changes that the
    renewal pass proposes and where it applies them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance Amd64RelayReuse Amd64RelayIndex.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition both_checks d ws := stage_blocks d (second_check None) ws.
Definition pair_once d := stage_once d (second_check None).

Definition candidates d :=
  [mkRenewSrc 1 (TAtom "loop") 0 (TAtom "chk0") 0 8 1 (TAtom "p") 0;
   mkRenewSrc 1 (TAtom "loop") 3 (TAtom "chk1") 0 8 1 (TAtom "a") d].

Definition source_table d uses :=
  renew_sources (stage_info d uses) (both_checks d []) relay_depths.

Lemma relay_sources d uses ws :
  renew_sources (stage_info d uses) (both_checks d ws) relay_depths = source_table d uses.
Proof.
  unfold source_table. generalize (stage_info d uses). intro info.
  assert (Tail : forall idx, block_renew_pairs info 1 (TAtom "loop") idx
      (map relay_write ws ++ copy_count) = []).
  { induction ws; [reflexivity|]. intro j. apply IHws. }
  unfold renew_sources.
  cbn [both_checks stage_blocks relay_stage relay_loop relay_trip fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "loop") relay_depths) with (Some 1).
  cbn [block_renew_pairs relay_pair relay_load app second_check].
  rewrite Tail. reflexivity.
Qed.

Lemma relay_candidates d uses :
  nm_find (root_key (operand Base)) (source_table d uses) = Some (candidates d).
Proof. destruct d; reflexivity. Qed.

Lemma first_unchanged d :
  find_renew_source RNAny (pair_once d) relay_doms nm_empty (candidates d)
    (TAtom "loop") 0 (operand Base) 0 0 8 Read 1 = None.
Proof. reflexivity. Qed.

Lemma renew_at_zero d :
  -2147483648 <= d <= 2147483647 ->
  find_renew_source RNAny (pair_once d) relay_doms nm_empty (candidates d)
    (TAtom "loop") 3 (operand Derived) d 0 8 Write 1 =
    if d =? 0 then Some (TAtom "chk0") else None.
Proof.
  intro Fits. destruct (d =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d.
    destruct (flight_distances _ _ (stage_sees 0) ltac:(lia)) as (_ & Same & _).
    change (match pointer_distance (stage_once 0 (second_check None))
              (operand Derived) (operand Base) with
      | Some z => if z =? 0 then Some (TAtom "chk0") else None
      | None => None end = Some (TAtom "chk0")).
    now rewrite Same.
  - apply Z.eqb_neq in Zero.
    assert (Miss : subsumes 0 8 Write 1 (0 + d) (8 + d) Write 1 = false).
    { destruct (subsumes _ _ _ _ _ _ _ _) eqn:E; [now apply shifted_word in E|reflexivity]. }
    cbn [find_renew_source first_some candidates rs_k rs_lo rs_hi rs_al rs_p].
    rewrite Z.sub_0_r, Miss. reflexivity.
Qed.

(** ## Applying the one possible edit

    The second check occurs at instruction three.
    A change at that site leaves all subsequent
    stores and both counter instructions alone.
    The same argument works for any suffix. *)

Definition renew_test := relay_proof 0.
Definition renew_form d := if d =? 0 then renew_test else second_check None.
Definition renewed_site := nm_add (site_key (TAtom "loop") 3) renew_test nm_empty.

Lemma past_change b old test j ins :
  old < j ->
  apply_changes_insts b (nm_add (site_key b old) test nm_empty) j ins = ins.
Proof.
  revert j. induction ins as [|i ins IH]; intros j Later; [reflexivity|].
  cbn [apply_changes_insts]. rewrite nm_find_add, nm_find_empty.
  destruct (name_eqb _ _) eqn:Same.
  - apply term_eqb_eq in Same. unfold site_key in Same. injection Same. lia.
  - now rewrite IH by lia.
Qed.

Lemma renew_here d ws :
  apply_changes_blocks renewed_site (both_checks d ws) = stage_blocks d renew_test ws.
Proof.
  unfold apply_changes_blocks, renewed_site.
  cbn [both_checks stage_blocks relay_stage relay_loop relay_trip relay_pair relay_load
       fn_blocks b_insts b_label map app apply_changes_insts].
  rewrite past_change by lia. reflexivity.
Qed.

Lemma no_edits bs : apply_changes_blocks nm_empty bs = bs.
Proof.
  unfold apply_changes_blocks.
  induction bs as [|[l phis ins j] bs IH]; [reflexivity|].
  cbn [map b_phis b_label b_insts b_jump]. now rewrite unchanged_block, IH.
Qed.

Lemma pass1_stores dist info once doms sources l j removed changes ws :
  pass1_insts dist info once doms sources l j removed changes
    (map relay_write ws ++ copy_count) = (removed,changes).
Proof.
  revert j. induction ws as [|to ws IH]; [reflexivity|]. intro j. apply IH.
Qed.

Theorem renew_first d uses ws :
  -2147483648 <= d <= 2147483647 ->
  renew_pass1 RNAny (stage_info d uses) (pair_once d) relay_depths relay_doms
    (both_checks d ws) = stage_blocks d (renew_form d) ws.
Proof.
  intro Fits.
  unfold renew_pass1. rewrite relay_sources. unfold both_checks at 1.
  rewrite stage_preorder. fold (both_checks d ws).
  cbn [fold_left both_checks stage_blocks relay_stage relay_loop relay_trip fn_blocks
       b_label b_insts pass1_insts relay_pair relay_load app second_check renewal_check].
  change (Tmp (TAtom "p")) with (operand Base).
  change (Tmp (TAtom "a")) with (operand Derived).
  change (renewable_access (Let (TAtom "y") L (RawLoad LdL 0) [Tmp (TAtom "chk0")])
    (TAtom "chk0")) with true.
  change (renewable_access (relay_write Derived) (TAtom "chk1")) with true.
  cbn beta iota zeta.
  rewrite !stage_address, relay_candidates. cbn [delta].
  rewrite first_unchanged. cbn beta iota zeta.
  change (0 + 1 + 1 + 1) with 3. rewrite renew_at_zero by exact Fits.
  unfold renew_form. destruct (d =? 0); cbn [relay_write relay_use].
  - rewrite pass1_stores. exact (renew_here d ws).
  - rewrite pass1_stores, no_edits. reflexivity.
Qed.

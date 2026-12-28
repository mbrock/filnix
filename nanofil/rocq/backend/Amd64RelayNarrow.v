(** We prove which bound remains to check when the
    first store does not start at the read address.
    A positive displacement leaves the upper bound
    to test. A negative displacement leaves the lower
    bound. The store still needs the write test in
    either case. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Checks HalfCheck Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance Amd64RelayReuse Amd64RelayIndex Amd64RelayRenew Amd64RelaySecond
  Amd64TwinNarrow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_candidate n k :=
  mkHalfSrc 1 (TAtom "loop") n (if n =? 0 then TAtom "chk0" else TAtom "chk1")
    (if n =? 0 then TAtom "p" else TAtom "a") 0 8 k.

Definition relay_half_table d := group_sources
  [(TAtom "p",relay_candidate 0 0);(TAtom "a",relay_candidate 3 0);
   (TAtom "p",relay_candidate 3 d)].

Lemma fixed_relay_sources d test ws once :
  half_sources (relay_stage d test ws) once relay_doms =
    half_sources (relay_stage d test []) once relay_doms.
Proof.
  assert (Tail : forall idx, block_source_pairs once (once_set once) 1 (TAtom "loop") idx
      (map relay_write ws ++ copy_count) = []).
  { induction ws; [reflexivity|]. intro j. apply IHws. }
  unfold half_sources, half_source_pairs.
  cbn [relay_stage relay_loop relay_trip fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "loop") relay_doms) with (Some (1,2)).
  cbn [block_source_pairs relay_pair relay_load app].
  rewrite Tail. reflexivity.
Qed.

Lemma both_sources d once :
  guard_chain once (operand Base) = [(operand Base,(0,0))] ->
  guard_chain once (operand Derived) = [(operand Derived,(0,0)); (operand Base,(d,d))] ->
  nm_mem (TAtom "chk0") (once_set once) = true ->
  nm_mem (TAtom "chk1") (once_set once) = true ->
  nm_mem (TAtom "p") (once_set once) = true ->
  nm_mem (TAtom "a") (once_set once) = true ->
  half_sources (relay_stage d (second_check None) []) once relay_doms = relay_half_table d.
Proof.
  intros P A C0 C1 HP HA.
  unfold half_sources, relay_half_table. f_equal.
  unfold half_source_pairs.
  cbn [relay_stage relay_loop relay_trip fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "loop") relay_doms) with (Some (1,2)).
  cbn [block_source_pairs relay_pair relay_load app second_check proves_range].
  unfold operand in P, A. cbn beta iota zeta in P, A.
  rewrite P, A. cbn [flat_map]. rewrite C0, C1, HP, HA, !Z.eqb_refl. reflexivity.
Qed.

Lemma relay_half_sources d ws :
  -2147483648 <= d <= 2147483647 ->
  half_sources (relay_stage d (second_check None) ws) (pair_once d) relay_doms =
    relay_half_table d.
Proof.
  intro Fits. rewrite fixed_relay_sources. apply both_sources.
  { apply flight_root with (d := d). exact (stage_sees d). }
  { apply flight_chain; [exact (stage_sees d)|lia]. }
  all: unfold pair_once, stage_once; rewrite single_definitions_fast_eq; reflexivity.
Qed.

Lemma narrow_second d :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  find_half_source (pair_once d) relay_doms (relay_half_table d) (TAtom "loop") 3
    (operand Derived) 0 8 = Some (TAtom "chk0", other_bound d).
Proof.
  intros Fits Apart.
  assert (Seen : sees_flight (pair_once d) d) by exact (stage_sees d).
  unfold find_half_source. rewrite (flight_chain _ _ Seen ltac:(lia)).
  cbn [first_some operand]. rewrite !Z.eqb_refl.
  change (nm_find (TAtom "a") (relay_half_table d)) with (Some [relay_candidate 3 0]).
  change (nm_find (TAtom "p") (relay_half_table d)) with
    (Some [relay_candidate 0 0;relay_candidate 3 d]).
  cbn [first_some relay_candidate hs_lo hs_hi hs_p hs_k].
  rewrite !Z.sub_0_r, (remaining_bound d Fits Apart).
  change (Tmp (TAtom "a")) with (operand Derived).
  change (Tmp (if 0 =? 0 then TAtom "p" else TAtom "a")) with (operand Base).
  destruct (flight_distances _ _ Seen ltac:(lia)) as (_ & Distance & _).
  rewrite Distance. now rewrite Z.sub_diag.
Qed.

(** ## Rewriting the loop

    Stores and counter operations have no check
    to narrow. We establish their common result
    once and use it for the two possible shapes
    of the second check. *)

Lemma keep_tail once doms sources l j ws :
  half_insts once doms sources l j (map relay_write ws ++ copy_count) =
    map relay_write ws ++ copy_count.
Proof.
  revert j. induction ws as [|to ws IH]; [reflexivity|].
  intro j. cbn [map half_insts relay_write relay_use app]. now rewrite IH.
Qed.

Lemma narrow_body d ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  half_insts (pair_once d) relay_doms (relay_half_table d) (TAtom "loop") 0
    (relay_pair d (second_check None) ws ++ copy_count) =
    relay_body d ws ++ copy_count.
Proof.
  intros Fits Apart. unfold relay_body, relay_proof.
  rewrite (proj2 (Z.eqb_neq d 0) Apart).
  cbn [half_insts relay_pair relay_load app second_check relay_write relay_use].
  change (0 + 1 + 1 + 1) with 3. change (Tmp (TAtom "a")) with (operand Derived).
  rewrite (narrow_second _ Fits Apart), keep_tail.
  reflexivity.
Qed.

Lemma narrow_zero ws :
  let once := stage_once 0 renew_test in
  let src := half_sources (relay_stage 0 renew_test ws) once relay_doms in
  half_insts once relay_doms src (TAtom "loop") 0
    (relay_pair 0 renew_test ws ++ copy_count) = relay_body 0 ws ++ copy_count.
Proof.
  intros once. rewrite fixed_relay_sources. intro src.
  assert (First : find_half_source once relay_doms src (TAtom "loop") 0
            (Tmp (TAtom "p")) 0 8 = None) by (vm_compute; reflexivity).
  unfold relay_body, relay_pair.
  change renew_test with (Let (TAtom "chk1") A (Renew 0 8 Write 1)
    [Tmp (TAtom "chk0");Tmp (TAtom "a")]).
  cbn [relay_load half_insts app relay_write relay_use].
  rewrite First, keep_tail. reflexivity.
Qed.

Lemma half_result d test ws once :
  setjmp_func (relay_stage d test ws) = false ->
  single_definitions_fast (relay_stage d test ws) = once ->
  half_insts once relay_doms (half_sources (relay_stage d test ws) once relay_doms)
    (TAtom "loop") 0 (relay_pair d test ws ++ copy_count) =
    relay_body d ws ++ copy_count ->
  half_checks_func (relay_stage d test ws) = relay_loop (relay_body d ws).
Proof.
  intros Jump Single Body. unfold half_checks_func. rewrite Jump.
  fold (stage_blocks d test ws). rewrite stage_dominators.
  cbn beta iota zeta. rewrite Single.
  cbn [stage_blocks relay_stage relay_loop relay_trip fn_blocks map b_insts b_label].
  rewrite Body. reflexivity.
Qed.

Theorem relay_half d ws :
  -2147483648 <= d <= 2147483647 ->
  half_checks_func (relay_stage d (renew_form d) ws) = relay_loop (relay_body d ws).
Proof.
  intro Fits. unfold renew_form. destruct (d =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d.
    exact (half_result 0 renew_test ws _ (stage_no_jump 0 renew_test ws eq_refl)
      (stage_definitions 0 renew_test ws) (narrow_zero ws)).
  - apply Z.eqb_neq in Zero.
    apply (half_result d (second_check None) ws (pair_once d)).
    + apply stage_no_jump. reflexivity.
    + apply pair_definition.
    + rewrite relay_half_sources by exact Fits. now apply narrow_body.
Qed.

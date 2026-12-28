(** Moving a word to the right preserves its lower bound.
    Moving it to the left preserves its upper bound. We
    prove which test the optimizer emits, including the
    signed interpretation of the pointer addition. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckGuard CheckHoist HalfCheck Amd64Patch Amd64Overlay
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinRenew.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma known_word d b :
  -2147483648 <= d <= 2147483647 ->
  half_known b 0 8 d 0 8 = match b with Lower => d <=? 0 | Upper => 0 <=? d end.
Proof.
  intro Fits. unfold half_known.
  rewrite Z.mod_small by lia. rewrite !Z.add_simpl_r, !Z.sub_0_r.
  assert (Near : near_offset d = true).
  { unfold near_offset. rewrite andb_true_iff, !Z.leb_le. lia. }
  rewrite Near. reflexivity.
Qed.

Lemma remaining_bound d :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  known_bound d 0 8 0 8 = Some (other_bound d).
Proof.
  intros Fits Apart. unfold known_bound, other_bound. rewrite !known_word by exact Fits.
  destruct (d <? 0) eqn:Test.
  - apply Z.ltb_lt in Test. now rewrite (proj2 (Z.leb_le d 0) ltac:(lia)).
  - apply Z.ltb_ge in Test. rewrite (proj2 (Z.leb_gt d 0) ltac:(lia)).
    now rewrite (proj2 (Z.leb_le 0 d) Test).
Qed.

Lemma word_chain d :
  -2147483648 <= d <= 2147483647 ->
  guard_chain (twin_once d) (operand Derived) =
    [(operand Derived,(0,0)); (operand Base,(d,d))].
Proof.
  intro Fits.
  change ((operand Derived,(0,0)) ::
    match offset_interval (twin_once d) (Const d) L with
    | Some (lo,hi) => [(operand Base,(lo,hi))]
    | None => []
    end = [(operand Derived,(0,0)); (operand Base,(d,d))]).
  unfold offset_interval. cbn [oi]. now rewrite literal_delta by lia.
Qed.

Lemma word_distance d :
  -2147483648 <= d <= 2147483647 ->
  pointer_distance (twin_once d) (operand Derived) (operand Base) = Some d.
Proof.
  intro Fits. unfold pointer_distance. rewrite word_chain by exact Fits.
  cbn [operand first_some exact_base]. rewrite !Z.eqb_refl.
  change (Some (d - 0) = Some d). now rewrite Z.sub_0_r.
Qed.

(** ## Finding the earlier check

    The second pointer has two names on its chain of
    definitions. Its own name cannot supply a dominating
    check. The name of the argument leads to the first
    check and its exact displacement. *)

Definition at_pointer n k :=
  mkHalfSrc 0 (TAtom "entry") n (if n =? 0 then TAtom "chk0" else TAtom "chk1")
    (if n =? 0 then TAtom "p" else TAtom "a") 0 8 k.

Definition word_sources d := group_sources
  [(TAtom "p",at_pointer 0 0);(TAtom "a",at_pointer 3 0);(TAtom "p",at_pointer 3 d)].

Lemma fixed_sources x d y ws once :
  half_sources (twin_function x d y None ws) once over_doms =
    half_sources (twin_function 0 d 0 None []) once over_doms.
Proof.
  assert (Empty : forall j,
    block_source_pairs once (once_set once) 0 (TAtom "entry") j
      (map twin_store ws) = []).
  { induction ws; [reflexivity|]. intro j. apply IHws. }
  unfold half_sources, half_source_pairs.
  cbn [twin_function fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "entry") over_doms) with (Some (0,0)).
  cbn [block_source_pairs twin_insts app flight second_check proves_range].
  rewrite Empty.
  reflexivity.
Qed.

Lemma two_sources once d :
  guard_chain once (operand Base) = [(operand Base,(0,0))] ->
  guard_chain once (operand Derived) = [(operand Derived,(0,0)); (operand Base,(d,d))] ->
  nm_mem (TAtom "chk0") (once_set once) = true ->
  nm_mem (TAtom "chk1") (once_set once) = true ->
  nm_mem (TAtom "p") (once_set once) = true ->
  nm_mem (TAtom "a") (once_set once) = true ->
  half_sources (twin_function 0 d 0 None []) once over_doms = word_sources d.
Proof.
  intros P A C0 C1 HP HA.
  unfold half_sources, word_sources. f_equal.
  unfold half_source_pairs.
  cbn [twin_function fn_blocks flat_map b_label b_insts].
  change (nm_find (TAtom "entry") over_doms) with (Some (0,0)).
  cbn [block_source_pairs twin_insts app flight second_check proves_range].
  unfold operand in P, A. cbn beta iota zeta in P, A.
  rewrite P, A. cbn [flat_map]. rewrite C0, C1, HP, HA, !Z.eqb_refl. reflexivity.
Qed.

Lemma twin_half_sources x d y ws :
  -2147483648 <= d <= 2147483647 ->
  half_sources (twin_function x d y None ws) (twin_once d) over_doms = word_sources d.
Proof.
  intro Fits.
  rewrite fixed_sources.
  apply two_sources.
  { reflexivity. }
  { now apply word_chain. }
  all: unfold twin_once; rewrite single_definitions_fast_eq; reflexivity.
Qed.

Lemma second_half_source d :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  find_half_source (twin_once d) over_doms (word_sources d) (TAtom "entry") 3
    (operand Derived) 0 8 = Some (TAtom "chk0", other_bound d).
Proof.
  intros Fits Apart.
  unfold find_half_source. rewrite word_chain by exact Fits.
  cbn [first_some operand]. rewrite !Z.eqb_refl.
  change (nm_find (TAtom "a") (word_sources d)) with (Some [at_pointer 3 0]).
  change (nm_find (TAtom "p") (word_sources d)) with (Some [at_pointer 0 0;at_pointer 3 d]).
  cbn [first_some at_pointer hs_lo hs_hi hs_p hs_k].
  rewrite !Z.sub_0_r, (remaining_bound d Fits Apart).
  change (Tmp (TAtom "a")) with (operand Derived).
  change (Tmp (TAtom "p")) with (operand Base).
  rewrite word_distance by exact Fits. now rewrite Z.sub_diag.
Qed.

(** ## Rewriting the function

    The optimizer can use the first check at the second
    store. It keeps both proof names available for the
    remaining stores in the block. *)

Lemma twin_no_jump x d y ws :
  setjmp_func (twin_function x d y None ws) = false.
Proof.
  unfold setjmp_func.
  cbn [twin_function twin_insts fn_blocks b_insts existsb orb app flight second_check].
  induction ws; [reflexivity|exact IHws].
Qed.

Theorem twin_half x d y ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  half_checks_func (twin_function x d y None ws) =
    twin_function x d y (Some (other_bound d)) ws.
Proof.
  intros Fits Apart.
  unfold half_checks_func. rewrite twin_no_jump.
  change (block_intervals (fn_blocks (twin_function x d y None ws))) with (Some over_doms).
  cbn beta iota zeta. rewrite twin_definitions, twin_half_sources by exact Fits.
  assert (Same : forall j,
    half_insts (twin_once d) over_doms (word_sources d) (TAtom "entry") j (map twin_store ws) =
      map twin_store ws).
  { induction ws; [reflexivity|].
    intro j. cbn [map half_insts twin_store]. rewrite IHws. reflexivity. }
  assert (All : half_insts (twin_once d) over_doms (word_sources d) (TAtom "entry") 0
    (twin_insts x d y None ws) = twin_insts x d y (Some (other_bound d)) ws).
  { cbn [half_insts twin_insts app flight second_check].
    change (0 + 1 + 1 + 1) with 3.
    change (Tmp (TAtom "a")) with (operand Derived).
    rewrite (second_half_source d Fits Apart), Same. reflexivity. }
  cbn [twin_function fn_blocks map b_insts b_label].
  rewrite All. reflexivity.
Qed.

Lemma twin_guard x d y side ws :
  guard_checks_func (twin_function x d y side ws) = twin_function x d y side ws.
Proof.
  unfold guard_checks_func. destruct (_ || _); reflexivity.
Qed.

Lemma twin_hoist x d y side ws :
  hoist_checks_func (twin_function x d y side ws) = twin_function x d y side ws.
Proof.
  unfold hoist_checks_func. destruct (_ || _); reflexivity.
Qed.

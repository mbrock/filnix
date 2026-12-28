(** The first word cannot cover another word displaced
    by a nonzero offset. After both checks, however,
    every further store has a matching interval. We
    prove which proof name the reuse pass selects even
    when the words overlap. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import CheckReuse Checks Amd64Patch Amd64Overlay Amd64OverlayNames
  Amd64OverlayReuse Amd64TwinWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma shifted_word d :
  subsumes 0 8 Write 1 (0 + d) (8 + d) Write 1 = true -> d = 0.
Proof.
  unfold subsumes. rewrite !andb_true_iff, !Z.leb_le. lia.
Qed.

Lemma second_not_covered mode once d i :
  d <> 0 ->
  covering mode once [(0,first_fact)] d 0 8 Write 1 i = None.
Proof.
  intro Apart. unfold covering.
  cbn [find_subsuming first_fact f_q f_lo f_hi f_r f_al].
  rewrite Z.sub_0_r.
  destruct (subsumes _ _ _ _ _ _ _ _) eqn:Direct; [now apply shifted_word in Direct|].
  destruct mode; try reflexivity.
  destruct (near_offset d); [|reflexivity].
  cbn [flat_map first_fact f_lo f_hi f_r].
  change (near_offset 0) with true. cbn beta iota zeta.
  destruct (near_offset (0 + 0 - d) && near_offset (8 + 0 - d)) eqn:Close; [|reflexivity].
  cbn [app existsb orb].
  destruct (0 + 0 - d <=? 0) eqn:Lo; [|reflexivity].
  destruct (8 <=? 8 + 0 - d) eqn:Hi; [|reflexivity].
  apply Z.leb_le in Lo. apply Z.leb_le in Hi. lia.
Qed.

Definition second_fact := mkFact (TAtom "chk1") (operand Derived) 0 8 Write 1.
Definition twin_bucket d := [(d,second_fact);(0,first_fact)].

Lemma nearest_word d to :
  d <> 0 ->
  find_subsuming (twin_bucket d) (delta d to) 0 8 Write 1 = Some (twin_name to,0).
Proof.
  intro Apart. destruct to.
  - cbn [find_subsuming twin_bucket delta second_fact first_fact f_q f_lo f_hi f_r f_al].
    destruct (subsumes _ _ _ _ _ _ _ _) eqn:Other; [|reflexivity].
    apply shifted_word in Other. lia.
  - cbn [find_subsuming twin_bucket delta second_fact f_q f_lo f_hi f_r f_al].
    now rewrite Z.sub_diag.
Qed.

Definition twin_state d :=
  mkFactsState [second_fact;first_fact] (avail_names (fs_names first_state) second_fact)
    (nm_add (root_key (operand Base)) (twin_bucket d) (fs_by_root first_state)).

Lemma second_available x d es :
  state_add (over_names x d es) second_fact first_state = twin_state d.
Proof.
  unfold state_add. change (f_p second_fact) with (operand Derived).
  rewrite store_roots. reflexivity.
Qed.

Lemma reuse_tail mode once rep x d all i ws :
  d <> 0 ->
  1 <= i -> i + Z.of_nat (List.length ws) <= 1 + Z.of_nat (List.length all) ->
  reused_insts mode once rep (over_names x d all) (twin_state d) (inserted i (map whole ws)) =
    (map twin_store ws,[second_fact;first_fact]).
Proof.
  intros Apart. revert i.
  induction ws as [|w ws IH]; intros i Start End; [reflexivity|].
  cbn [List.length] in End. rewrite Nat2Z.inj_succ in End.
  pose proof (one_reader x d all i ltac:(lia)) as Single.
  specialize (IH (i+1) ltac:(lia) ltac:(lia)).
  cbn [map inserted store_check reused_insts].
  rewrite store_matches, store_roots.
  change (nm_find (root_key (operand Base)) (fs_by_root (twin_state d)))
    with (Some (twin_bucket d)).
  change (width_bytes (field_width (size (whole w)))) with 8.
  unfold covering. rewrite (nearest_word d _ Apart), Single.
  change (after_def (over_names x d all) (store_use i (whole w)) (twin_state d))
    with (twin_state d).
  rewrite IH. reflexivity.
Qed.

(** ## What the reuse pass keeps

    The second check adds a fact to the same bucket as
    the first one. A later write names one of the two
    pointers. It reuses the fact for exactly that word. *)

Lemma reused_twins mode once rep x d y ws :
  d <> 0 ->
  let es := twin_changes y ws in
  reused_insts mode once rep (over_names x d es) state_empty (checked_stores x d es) =
    (twin_insts x d y None ws,[second_fact;first_fact]).
Proof.
  intros Apart es. rewrite reused_prefix.
  set (info := over_names x d es).
  change (inserted 1 es) with
    (store_check 1 (ChangeAt Derived LongField y) ::
     store_use 1 (ChangeAt Derived LongField y) :: inserted 2 (map whole ws)).
  cbn [store_check reused_insts].
  unfold info. rewrite store_matches, store_roots.
  change (nm_find (root_key (operand Base)) (fs_by_root first_state))
    with (Some [(0,first_fact)]).
  change (delta d (place (ChangeAt Derived LongField y))) with d.
  change (width_bytes (field_width (size (ChangeAt Derived LongField y)))) with 8.
  rewrite second_not_covered by exact Apart.
  change (state_kill (over_names x d es) (numbered 1) first_state) with first_state.
  match goal with
  | |- context[state_add _ ?fa _] => change fa with second_fact
  end.
  rewrite second_available.
  match goal with
  | |- context[reused_insts _ _ _ _ ?st _] => change st with (twin_state d)
  end.
  rewrite reuse_tail; [reflexivity|exact Apart|lia|].
  unfold es, twin_changes, changes. cbn [List.length].
  rewrite map_length, Nat2Z.inj_succ. lia.
Qed.

Lemma twin_reuse_function md mode x d y ws :
  d <> 0 ->
  reuse_checks_func md mode (inserted_function x d (twin_changes y ws)) =
    twin_function x d y None ws.
Proof.
  intro Apart. unfold reuse_checks_func.
  match goal with
  | |- context[let '(_,_) := ?t in _] => destruct t as [[m once] rep]
  end.
  fold (over_names x d (twin_changes y ws)).
  cbn [inserted_function fn_blocks reused_blocks b_insts].
  match goal with
  | |- context[reused_insts _ _ _ _ ?st _] => change st with state_empty
  end.
  rewrite (reused_twins m once rep x d y ws Apart). reflexivity.
Qed.

Theorem twin_reused mode x d y ws :
  d <> 0 ->
  reuse_checks_module mode (inserted_module x d (twin_changes y ws)) =
    twin_module x d y None ws.
Proof.
  intro Apart. unfold reuse_checks_module.
  cbn [inserted_module map reuse_checks_item].
  rewrite twin_reuse_function by exact Apart. reflexivity.
Qed.

(** A store can reuse the proof of an earlier store if it
    needs a subset of the bytes that the first store checked.
    Here the optimizer sees the original pointer and a
    [[flight]] from it. We follow the index lookup and the
    rewrite for any number of changes to a word. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import CheckReuse Checks Amd64Patch Amd64Overlay Amd64OverlayNames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition first_fact := mkFact (TAtom "chk0") (operand Base) 0 8 Write 1.

Definition first_state :=
  mkFactsState [first_fact] (avail_names nm_empty first_fact)
    (nm_add (root_key (operand Base)) [(0,first_fact)] nm_empty).

Lemma first_available x d es :
  state_add (over_names x d es) first_fact state_empty = first_state.
Proof.
  unfold state_add. change (f_p first_fact) with (operand Base).
  rewrite store_roots. reflexivity.
Qed.

Lemma store_matches mode i e :
  reuse_access mode (store_use i e) (numbered i) = true.
Proof.
  unfold reuse_access. apply orb_true_iff. left.
  destruct e as [to [] y]; apply term_eqb_refl.
Qed.

Lemma store_subsumed d e :
  contained d e ->
  find_subsuming [(0,first_fact)] (delta d (place e))
    0 (width_bytes (field_width (size e))) Write 1 =
    Some (TAtom "chk0",delta d (place e)).
Proof.
  unfold contained, inside, written_field.
  cbn [field_off field_kind]. intros [Lo Hi].
  cbn [find_subsuming first_fact f_q f_lo f_hi f_r f_al]. unfold subsumes.
  rewrite !Z.sub_0_r, !Z.add_0_l, !Z.mod_1_r.
  rewrite Z.add_comm. rewrite (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le _ _) Hi). reflexivity.
Qed.

Lemma reuse_changes mode once rep x d all i es :
  1 <= i -> i + Z.of_nat (List.length es) <= 1 + Z.of_nat (List.length all) ->
  Forall (contained d) es ->
  reused_insts mode once rep (over_names x d all) first_state (inserted i es) =
    (map over_store (map (written_field d) es),[first_fact]).
Proof.
  intros Start End Inside. revert i Start End.
  induction Inside as [|e es Good More IH]; intros i Start End; [reflexivity|].
  cbn [List.length] in End. rewrite Nat2Z.inj_succ in End.
  pose proof (one_reader x d all i ltac:(lia)) as Single.
  specialize (IH (i+1) ltac:(lia) ltac:(lia)).
  cbn [inserted store_check reused_insts].
  rewrite store_matches, store_roots.
  change (nm_find (root_key (operand Base)) (fs_by_root first_state))
    with (Some [(0,first_fact)]).
  unfold covering. rewrite (store_subsumed d e Good), Single.
  change (after_def (over_names x d all) (store_use i e) first_state) with first_state.
  rewrite IH. reflexivity.
Qed.


(** ## The surviving word check

    The first store has no predecessor that could cover
    it. The addition defines the other pointer and leaves
    the fact about the argument intact. The proof works
    for each reuse mode, even when it also looks for
    evidence from several checks. *)

Lemma no_predecessor mode once i :
  covering mode once [] 0 0 8 Write 1 i = None.
Proof. destruct mode; reflexivity. Qed.

Lemma reused_prefix mode once rep x d es :
  reused_insts mode once rep (over_names x d es) state_empty (checked_stores x d es) =
    let '(rest, facts) :=
      reused_insts mode once rep (over_names x d es) first_state (inserted 1 es)
    in (over_insts x d [] ++ rest, facts).
Proof.
  cbn [checked_stores app flight reused_insts].
  change (reuse_access mode (RawStore Wl 0 (Const x) (Tmp (TAtom "chk0")))
    (TAtom "chk0")) with true. cbn beta iota zeta.
  change (Tmp (TAtom "p")) with (operand Base).
  rewrite store_roots.
  change (delta d Base) with 0.
  cbn [fs_by_root state_empty].
  rewrite nm_find_empty, no_predecessor.
  change (state_kill (over_names x d es) (TAtom "chk0") state_empty) with state_empty.
  fold first_fact. rewrite first_available.
  match goal with
  | |- context[reused_insts _ _ _ _ ?st _] => change st with first_state
  end.
  destruct (reused_insts mode once rep (over_names x d es) first_state (inserted 1 es)).
  reflexivity.
Qed.

Theorem reused_stores mode once rep x d es :
  Forall (contained d) es ->
  reused_insts mode once rep (over_names x d es) state_empty (checked_stores x d es) =
    (over_insts x d (map (written_field d) es),[first_fact]).
Proof.
  intro Good.
  rewrite reused_prefix.
  rewrite (reuse_changes mode once rep x d es 1 es ltac:(lia) ltac:(lia) Good).
  reflexivity.
Qed.


Lemma overlay_reuse_function md mode x d es :
  Forall (contained d) es ->
  reuse_checks_func md mode (inserted_function x d es) =
    over_function x d (map (written_field d) es).
Proof.
  intro Good. unfold reuse_checks_func.
  match goal with
  | |- context[let '(_,_) := ?t in _] => destruct t as [[m once] rep]
  end.
  fold (over_names x d es).
  cbn [inserted_function fn_blocks reused_blocks b_insts].
  match goal with
  | |- context[reused_insts _ _ _ _ ?st _] => change st with state_empty
  end.
  rewrite (reused_stores m once rep x d es Good). reflexivity.
Qed.

Theorem overlay_reused mode x d es :
  Forall (contained d) es ->
  reuse_checks_module mode (inserted_module x d es) = overlay x d es.
Proof.
  intro Good. unfold reuse_checks_module.
  cbn [inserted_module map reuse_checks_item].
  rewrite overlay_reuse_function by exact Good. reflexivity.
Qed.

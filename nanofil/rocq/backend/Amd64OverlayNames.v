(** To redirect a store, the reuse pass needs to know
    that the nearby proof has no other user. The pass
    also needs a single definition for each pointer in
    the addition. We calculate both answers from its
    name index for the full input function. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import CheckReuse PizlonatePollProof Amd64Patch Amd64Overlay.
From Backend Require CheckReuseProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma numbered_equal i j :
  0 <= i -> 0 <= j -> name_eqb (numbered i) (numbered j) = (i =? j).
Proof.
  intros I J. destruct (name_eqb _ _) eqn:E.
  - apply term_eqb_eq in E. unfold numbered in E. injection E as H.
    pose proof (decimal_injective _ _ I J H) as Same. subst j. now rewrite Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. intro Same. subst.
    apply Bool.not_true_iff_false in E. apply E. apply term_eqb_refl.
Qed.

Definition over_names x d es := build_names_info (inserted_function x d es).

Lemma pointer_counts x d es to :
  count_of (ni_defs (over_names x d es))
    (match to with Base => TAtom "p" | Derived => TAtom "a" end) = 1%nat.
Proof.
  unfold over_names. rewrite CheckReuseProof.build_def_count.
  unfold temp_defs.
  cbn [inserted_function checked_stores flight fn_params fn_blocks map flat_map
       b_phis b_insts app inst_temp_defs].
  rewrite app_nil_r.
  match goal with
  | |- context[filter ?p _] =>
    assert (Empty : forall i, filter p (flat_map inst_temp_defs (inserted i es)) = [])
  end.
  { induction es as [|e es IH]; [reflexivity|].
    intro i. destruct to; apply IH. }
  cbn [filter]. rewrite Empty. destruct to; reflexivity.
Qed.


(** ## Relating names to sequence positions

    Each store contributes one definition and one use
    of the same name. Filtering by a particular name
    therefore amounts to testing whether the counter
    lies in the range of positions in the sequence. *)

Definition counter_in q i (es : list change_at) :=
  (i <=? q) && (q <? i + Z.of_nat (List.length es)).

Lemma counter_cons q i e es :
  counter_in q i (e :: es) =
    ((q =? i) || counter_in q (i+1) es).
Proof.
  unfold counter_in. cbn [List.length]. rewrite Nat2Z.inj_succ.
  apply Bool.eq_true_iff_eq.
  rewrite !andb_true_iff, orb_true_iff, andb_true_iff.
  rewrite !Z.ltb_lt, !Z.leb_le, Z.eqb_eq. lia.
Qed.

Lemma counter_pair q i es :
  0 <= q -> 0 <= i ->
  let defs := filter (fun dk => name_eqb (numbered q) (fst dk))
    (flat_map inst_temp_defs (inserted i es)) in
  let uses := filter (fun op => mem (numbered q) (inst_uses op)) (inserted i es) in
  let count := if counter_in q i es then 1%nat else 0%nat in
  List.length defs = count /\ List.length uses = count.
Proof.
  intro Q. revert i. induction es as [|e es IH]; intros i I.
  - unfold counter_in. cbn [List.length]. rewrite Z.add_0_r.
    assert (Empty : (i <=? q) && (q <? i) = false).
    { apply andb_false_iff. rewrite Z.leb_gt, Z.ltb_ge. lia. }
    rewrite Empty. split; reflexivity.
  - rewrite counter_cons. specialize (IH (i+1) ltac:(lia)).
    cbn beta zeta in *.
    assert (NoUse : mem (numbered q) (inst_uses (store_check i e)) = false).
    { destruct e as [[] w y]; reflexivity. }
    assert (OneUse : mem (numbered q) (inst_uses (store_use i e)) = (q =? i)).
    { change (name_eqb (numbered q) (numbered i) || false = (q =? i)).
      rewrite orb_false_r. now apply numbered_equal. }
    cbn [inserted flat_map inst_temp_defs store_check store_use app filter fst].
    fold (store_check i e) (store_use i e).
    rewrite NoUse, OneUse, (numbered_equal q i Q I).
    destruct (q =? i) eqn:Eq; [|exact IH].
    apply Z.eqb_eq in Eq. subst q.
    assert (Gone : counter_in i (i+1) es = false).
    { unfold counter_in. apply andb_false_iff. left. apply Z.leb_gt. lia. }
    rewrite Gone in IH. cbn [List.length orb]. lia.
Qed.


Theorem one_reader x d es q :
  1 <= q < 1 + Z.of_nat (List.length es) ->
  single_proof (over_names x d es) (numbered q) = true.
Proof.
  intro Range. unfold single_proof, over_names.
  rewrite CheckReuseProof.build_def_count, CheckReuseProof.build_use_count.
  unfold temp_defs, CheckReuseProof.readers.
  cbn [inserted_function checked_stores flight fn_params fn_blocks map flat_map
       b_phis b_insts app inst_temp_defs].
  rewrite !app_nil_r.
  assert (Different : name_eqb (numbered q) (TAtom "chk0") = false).
  { change (TAtom "chk0") with (numbered 0).
    rewrite numbered_equal by lia. apply Z.eqb_neq. lia. }
  assert (Skip : mem (numbered q)
    (inst_uses (RawStore Wl 0 (Const x) (Tmp (TAtom "chk0")))) = false).
  { change (name_eqb (numbered q) (TAtom "chk0") || false = false).
    now rewrite Different. }
  destruct (counter_pair q 1 es ltac:(lia) ltac:(lia)) as [Defs Uses].
  assert (Inside : counter_in q 1 es = true).
  { unfold counter_in. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. exact Range. }
  rewrite Inside in Defs,Uses.
  cbn [filter fst]. rewrite Skip, Different.
  change ((List.length (filter (fun dk => name_eqb (numbered q) (fst dk))
    (flat_map inst_temp_defs (inserted 1 es))) =? 1)%nat &&
    (List.length (filter (fun op => mem (numbered q) (inst_uses op))
      (inserted 1 es)) =? 1)%nat = true).
  rewrite Defs, Uses. reflexivity.
Qed.


(** ## The base of each store

    The index records one addition and no other pointer
    transformation. A lookup either starts at the argument
    or takes one step to get there. *)

Definition over_defs x d es :=
  fold_left (fun m dk => inc_count m (fst dk))
    (temp_defs (inserted_function x d es)) nm_empty.

Lemma over_defs_eq x d es :
  ni_defs (over_names x d es) = over_defs x d es.
Proof.
  unfold over_names, build_names_info.
  destruct (fold_left _ _ (_,0%nat)). reflexivity.
Qed.

Lemma store_roots x d es to :
  base_of (over_names x d es) (operand to) = (operand Base, delta d to).
Proof.
  pose proof (pointer_counts x d es Base) as BaseCount.
  pose proof (pointer_counts x d es Derived) as DerivedCount.
  rewrite over_defs_eq in BaseCount, DerivedCount.
  unfold over_names, build_names_info. fold (over_defs x d es).
  cbn [inserted_function fn_blocks b_insts checked_stores flight app
       fold_left flight_offset].
  change (name_eqb (TAtom "p") (TAtom "p")) with true.
  cbn beta iota zeta.
  cbn beta iota zeta in BaseCount, DerivedCount.
  rewrite BaseCount, DerivedCount. cbn [Nat.eqb andb].
  match goal with
  | |- context[fold_left ?scan (inserted 1 es) (?m,?c)] =>
    assert (NoMore : forall i, fold_left scan (inserted i es) (m,c) = (m,c))
  end.
  { clear BaseCount DerivedCount. generalize (over_defs x d es). intro defs.
    induction es as [|e es IH]; [reflexivity|]. intro i. apply IH. }
  rewrite NoMore. destruct to; [reflexivity|].
  change ((operand Base, d + 0) = (operand Base, d)). now rewrite Z.add_0_r.
Qed.

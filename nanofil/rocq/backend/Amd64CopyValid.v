(** A counted loop can perform any list of copies
    from one load to destinations that fit its checked span. We prove that the
    [[validator]] accepts exactly those loops. The
    number of moves affects the position of the final
    counter update but leaves every operand type intact. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Import IRNotation.
From Backend Require Import Amd64Patch Amd64WordMoves Amd64MovesValid Amd64CopyLoop
  Amd64CopyEvidence Amd64CopySites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_types ms :=
  [(TAtom "p",P);(TAtom "count",L);(TAtom "i",L);(TAtom "span",A);(TAtom "y",L)] ++
  value_types ms ++ [(TAtom "next",L);(TAtom "more",W)].

Lemma copy_defs n s d ms : temp_defs (copy_loop n s d ms) = copy_types ms.
Proof.
  unfold temp_defs, copy_types, value_types.
  cbn [copy_loop copy_trip move_insts moves fn_params fn_blocks map flat_map
       b_insts b_phis app word_move direction inst_temp_defs].
  rewrite flat_map_app, app_nil_r. reflexivity.
Qed.

Lemma copy_classes ms : temp_classes_ok (copy_types ms) = true.
Proof.
  unfold temp_classes_ok, copy_types. cbn [app fold_left]. rewrite fold_left_app.
  match goal with
  | |- context[fold_left ?g (value_types ms) ?seed] =>
    assert (Same : fold_left g (value_types ms) seed = seed)
  end.
  { induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]. }
  rewrite Same. clear Same.
  cbn [forallb]. rewrite forallb_app.
  match goal with
  | |- context[forallb ?g (value_types ms)] =>
    assert (Typed : forallb g (value_types ms) = true)
  end.
  { induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]. }
  rewrite Typed. reflexivity.
Qed.

Lemma copy_typed md n s d ms :
  8 <= n ->
  forallb (valid_block md (copy_loop n s d ms) (copy_types ms))
    (fn_blocks (copy_loop n s d ms)) = true.
Proof.
  intro Size. unfold valid_block.
  cbn [copy_loop copy_trip fn_blocks b_insts b_phis move_insts moves app map forallb].
  rewrite forallb_app. repeat rewrite andb_true_iff. repeat split; try reflexivity.
  all: try (clear Size; induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]).
  - cbn [valid_inst valid_op]. unfold check_ok.
    rewrite (proj2 (Z.ltb_lt 0 n) ltac:(lia)). reflexivity.
  - rewrite forallb_forall. intros ins H.
    apply in_map_iff in H as ([[] off] & <- & _); reflexivity.
Qed.


Lemma copy_no_jump n s d ms : setjmp_func (copy_loop n s d ms) = false.
Proof.
  unfold setjmp_func. cbn [copy_loop copy_trip move_insts moves fn_blocks b_insts app map existsb orb].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma copy_local n s d ms : valid_locals (copy_loop n s d ms) = true.
Proof.
  unfold valid_locals, local_objects.
  cbn [copy_loop copy_trip move_insts fn_blocks b_insts flat_map fold_left app].
  rewrite flat_map_app, moves_flat_nil by (intros [[] z]; reflexivity).
  cbn [forallb copy_trip move_insts b_insts fold_left app].
  rewrite fold_left_app.
  match goal with
  | |- context[fold_left ?walk (map word_move ?xs) (?init,?idx)] =>
    pose proof (moves_skip walk xs init idx (fun m j => ltac:(destruct m as [[] z]; reflexivity)))
      as All
  end.
  destruct (fold_left _ (map word_move _) _) as [ok j] eqn:Walk. cbn [fst] in All. now subst ok.
Qed.

Lemma copy_checks n s d ms :
  extended_crosses (copy_loop n s d ms) = false /\
  proof_class_defs (copy_loop n s d ms) = true /\
  limit_reads (copy_loop n s d ms) = true.
Proof.
  unfold extended_crosses, proof_class_defs, limit_reads.
  cbn [copy_loop copy_trip fn_params fn_blocks fn_ret b_phis b_insts move_insts app
       existsb forallb flat_map orb andb].
  rewrite flat_map_app, moves_flat_nil by (intros [[] z]; reflexivity).
  generalize (moves s d ms). intro xs.
  induction xs as [|[[] z] xs IH]; [repeat split|exact IH|exact IH].
Qed.


(** ## The input criterion

    The first copy forces the span to contain at least
    one full word. Every other access can start at any
    byte that leaves room for a word in that span. *)

Theorem copy_valid_iff n s d ms :
  valid (loop_module n s d ms) = Some true <->
  stores_only ms /\ Forall (fits_move n) (moves s d ms).
Proof.
  split.
  { intro Good. split; [|exact (proj2 (copy_bounded _ _ _ _ Good))].
    pose proof (valid_temp_names _ _ Good (or_introl eq_refl)) as N.
    rewrite copy_defs in N. unfold copy_types in N. rewrite !map_app in N.
    cbn [map fst app] in N. do 4 apply NoDup_cons_iff in N as [_ N].
    eapply unique_value. exact N. }
  intros [Stores Good].
  assert (Size : 8 <= n).
  { pose proof (Forall_inv Good) as First. unfold fits_move in First. lia. }
  enough (Func : valid_func (loop_module n s d ms) (copy_loop n s d ms) = true).
  { unfold valid, valid_items. cbn [loop_module existsb forallb].
    rewrite Func. reflexivity. }
  destruct (copy_checks n s d ms) as (Ext & Proofs & Limits).
  unfold valid_func. rewrite copy_defs. cbn [copy_loop fn_blocks].
  assert (Unique : fresh_temps nm_empty (map fst (copy_types ms)) = true)
    by (unfold copy_types; rewrite (stores_no_defs _ Stores); reflexivity).
  match goal with
  | |- context [Cfg.block_intervals ?bs] =>
    replace (Cfg.block_intervals bs) with
      (Cfg.block_intervals (fn_blocks (copy_loop 8 0 0 []))) by reflexivity
  end.
  destruct (Cfg.block_intervals _) as [doms|] eqn:Tree.
  2: vm_compute in Tree; discriminate.
  match goal with
  | |- context [fresh_temps ?m ?xs] =>
    replace (fresh_temps m xs) with true by (symmetry; exact Unique)
  end.
  rewrite Ext, Proofs, copy_dominance, copy_local, copy_classes.
  pose proof (copy_typed (loop_module n s d ms) n s d ms Size) as Types.
  cbn [copy_loop fn_blocks] in Types. rewrite Types.
  unfold stage_func. rewrite copy_pass, (proj2 (move_tests _ _) Good), Limits.
  reflexivity.
Qed.

(** Any list of in-bounds writes gives us a valid patch
    function. This converse lets us exhibit valid inputs of
    arbitrary length. Neither the order of the fields nor
    overlap between them restricts validation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Amd64Patch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## What the stores leave alone
    Each store reads the name of the check. It defines
    no temporary, requires no local object and introduces
    no nonlocal return. The passes that count instructions
    still advance their positions. *)

Lemma fields_flat_nil {A : Type} (g : inst -> list A) (fs : list field) :
  (forall f, g (write_field f) = []) ->
  flat_map g (map write_field fs) = [].
Proof.
  intro Empty. induction fs as [|f fs IH]; [reflexivity|].
  cbn [map flat_map]. now rewrite Empty,IH.
Qed.

Lemma fields_skip {A : Type} (g : A * Z -> inst -> A * Z) fs a j :
  (forall f k, fst (g (a,k) (write_field f)) = a) ->
  fst (fold_left g (map write_field fs) (a,j)) = a.
Proof.
  intro Keep. revert j. induction fs as [|f fs IH]; [reflexivity|].
  intro j. cbn [map fold_left].
  specialize (Keep f j). destruct (g _ _) as [b i]. cbn in Keep. now subst b.
Qed.

Lemma patch_sites n x fs :
  temp_sites (patch_function n x fs) = temp_sites (patch_function 8 0 []).
Proof.
  unfold temp_sites.
  cbn [patch_function patch_insts fn_params fn_blocks fold_left b_insts b_phis app].
  apply fields_skip. reflexivity.
Qed.

Lemma patch_defs n x fs :
  temp_defs (patch_function n x fs) = [(TAtom "p",P);(TAtom "span",A)].
Proof.
  unfold temp_defs.
  cbn [patch_function patch_insts fn_params fn_blocks map flat_map
       b_insts b_phis app inst_temp_defs].
  rewrite fields_flat_nil; reflexivity.
Qed.

Lemma patch_no_setjmp n x fs :
  setjmp_func (patch_function n x fs) = false.
Proof.
  unfold setjmp_func. cbn [patch_function patch_insts fn_blocks b_insts app existsb orb].
  induction fs; [reflexivity|exact IHfs].
Qed.

Lemma patch_locals n x fs : valid_locals (patch_function n x fs) = true.
Proof.
  unfold valid_locals, local_objects.
  cbn [patch_function patch_insts fn_blocks b_insts flat_map fold_left app].
  rewrite fields_flat_nil by reflexivity.
  cbn [forallb b_insts fold_left]. rewrite !fields_skip by reflexivity. reflexivity.
Qed.

Lemma patch_dominance n x fs doms :
  definitions_dominate (patch_function n x fs) doms = true.
Proof.
  unfold definitions_dominate. rewrite patch_sites.
  cbn [patch_function patch_insts fn_blocks b_insts b_label b_phis b_jump app forallb].
  rewrite !andb_true_r. destruct (is_reachable doms (TAtom "entry")); [|reflexivity].
  cbn [negb].
  rewrite !andb_true_iff. split; [reflexivity|]. split; [reflexivity|].
  match goal with
  | |- ?walk (map write_field fs) ?at_ = true =>
    enough (Every : forall j, 0 < j -> walk (map write_field fs) j = true)
      by (apply Every; lia)
  end.
  induction fs as [|f fs IH]; intros j Pos; [reflexivity|].
  cbn [map]. rewrite andb_true_iff. split; [|apply IH; lia].
  change (((0 <? j) || false) && true = true). rewrite andb_true_r, orb_false_r. now apply Z.ltb_lt.
Qed.

(** ## Reusing the span
    Every store asks for write permission at byte alignment.
    No store kills the fact that the first check established.
    The validator can therefore use it again at the next field. *)

Lemma fields_checked s n fs fuel :
  Forall (inside n) fs -> (List.length fs <= fuel)%nat ->
  checked_insts s fuel (map write_field fs) [authority n] = Some [authority n].
Proof.
  intro Good. revert fuel. induction Good as [|f fs [Lo Hi] Good IH]; intros fuel Enough.
  - now destruct fuel.
  - destruct fuel as [|fuel]; [inversion Enough|].
    cbn [map checked_insts]. rewrite field_rest.
    assert (Cover : covered_access (write_field f) (TAtom "span") 0 n Write 1 = true).
    { unfold covered_access. cbn [write_field raw_access]. rewrite field_size_align.
      rewrite (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le _ _) Hi), !Z.mod_1_r. reflexivity. }
    rewrite Cover. apply IH. now apply le_S_n.
Qed.

Lemma patch_evidence s n x fs :
  8 <= n -> Forall (inside n) fs ->
  evidence_pass s (patch_function n x fs) = true.
Proof.
  intros Size Good. unfold evidence_pass. cbn [patch_function fn_blocks fold_left b_insts].
  assert (Walk : checked_insts s (S (List.length (patch_insts n x fs)))
    (patch_insts n x fs) [] = Some [authority n]).
  { cbn [patch_insts app checked_insts]. rewrite patch_first, (proj2 (Z.leb_le _ _) Size).
    apply fields_checked; [assumption|]. cbn [List.length]. rewrite map_length. lia. }
  match goal with
  | |- context [checked_insts _ _ _ ?start] => change start with (@nil fact)
  end.
  rewrite Walk. reflexivity.
Qed.

Lemma patch_types md n x fs : 8 <= n ->
  forallb (valid_block md (patch_function n x fs) [(TAtom "p",P);(TAtom "span",A)])
    (fn_blocks (patch_function n x fs)) = true.
Proof.
  intro Size. unfold valid_block.
  cbn [patch_function fn_blocks b_insts b_phis patch_insts app forallb].
  repeat rewrite andb_true_iff. repeat split; try reflexivity.
  - cbn [valid_inst valid_op]. unfold check_ok.
    rewrite (proj2 (Z.ltb_lt 0 n) ltac:(lia)). reflexivity.
  - rewrite forallb_forall. intros ins H.
    apply in_map_iff in H as ([[] off v] & <- & _); reflexivity.
Qed.

Lemma patch_classes n x fs :
  extended_crosses (patch_function n x fs) = false /\
  proof_class_defs (patch_function n x fs) = true /\
  limit_reads (patch_function n x fs) = true.
Proof.
  unfold extended_crosses, proof_class_defs, limit_reads.
  cbn [patch_function fn_params fn_blocks fn_ret b_phis b_insts patch_insts app
       existsb forallb flat_map orb andb].
  rewrite fields_flat_nil by reflexivity.
  induction fs as [|f fs IH]; [repeat split|exact IH].
Qed.

Theorem patch_valid n x fs :
  8 <= n -> Forall (inside n) fs -> valid (patch_module n x fs) = Some true.
Proof.
  intros Size Good.
  enough (Func : valid_func (patch_module n x fs) (patch_function n x fs) = true).
  { unfold valid, valid_items. cbn [patch_module existsb forallb].
    rewrite Func. reflexivity. }
  destruct (patch_classes n x fs) as (Ext & Proofs & Limits).
  unfold valid_func. rewrite patch_defs.
  cbn [patch_function fn_blocks].
  match goal with
  | |- context [Cfg.block_intervals ?bs] =>
    replace (Cfg.block_intervals bs) with
      (Cfg.block_intervals (fn_blocks (patch_function 8 0 []))) by reflexivity
  end.
  destruct (Cfg.block_intervals _) as [doms|] eqn:Tree; [|discriminate].
  rewrite Ext, Proofs, patch_dominance, patch_locals.
  pose proof (patch_types (patch_module n x fs) n x fs Size) as Types.
  cbn [patch_function fn_blocks] in Types. rewrite Types.
  unfold stage_func. rewrite patch_evidence by assumption. rewrite Limits.
  reflexivity.
Qed.

Theorem patch_valid_iff n x fs :
  valid (patch_module n x fs) = Some true <->
  8 <= n /\ Forall (inside n) fs.
Proof.
  split; [apply patch_bounds|]. intros [Size Good]. now apply patch_valid.
Qed.

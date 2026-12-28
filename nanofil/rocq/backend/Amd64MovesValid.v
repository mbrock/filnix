(** The initial load defines y. Every later move must be a store
    so that y has just one definition. The [[validator]] also checks
    that every word fits in the span. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Amd64Patch Amd64WordMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition move_sites (sites : nmap (list site)) :=
  nm_find (TAtom "p") sites = Some [SParam] /\
  nm_find (TAtom "span") sites = Some [SAt (TAtom "entry") 0] /\
  exists ds, nm_find (TAtom "y") sites = Some ds /\ In (SAt (TAtom "entry") 2) ds.

Lemma move_definitions n s d ms : move_sites (temp_sites (move_function n s d ms)).
Proof.
  unfold temp_sites.
  cbn [move_function move_insts moves fn_params fn_blocks fold_left b_insts b_phis app map].
  match goal with
  | |- move_sites (fst (fold_left ?g _ ?seed)) =>
    enough (Keep : forall a j, move_sites a ->
              move_sites (fst (fold_left g (map word_move ms) (a,j))))
      by (apply Keep; repeat split; eexists; split; [reflexivity|now left])
  end.
  induction ms as [|[[] z] ms IH]; intros a j Good.
  - exact Good.
  - apply IH. destruct Good as (P0 & Span & ds & At & First).
    cbn [word_move direction fold_left inst_temp_defs fst]. unfold move_sites.
    rewrite !nm_find_add, At. split; [exact P0|]. split; [exact Span|].
    eexists. split; [reflexivity|now right].
  - now apply IH.
Qed.

Lemma has_dominator sites doms j t k ds :
  nm_find t sites = Some ds -> In (SAt (TAtom "entry") k) ds -> k < j ->
  dominated_use sites doms (TAtom "entry") j t = true.
Proof.
  intros Lookup Earlier Before. unfold dominated_use. rewrite Lookup.
  apply existsb_exists. exists (SAt (TAtom "entry") k).
  split; [assumption|]. now apply Z.ltb_lt.
Qed.

Lemma moves_dominate n s d ms doms :
  definitions_dominate (move_function n s d ms) doms = true.
Proof.
  pose proof (move_definitions n s d ms) as (P0 & Span & ds & At & First).
  unfold definitions_dominate.
  set (sites := temp_sites _).
  assert (Check : forall j, 0 < j ->
    dominated_use sites doms (TAtom "entry") j (TAtom "span") = true).
  { intros j Time. eapply has_dominator; [exact Span|now left|exact Time]. }
  assert (Value : forall j, 2 < j ->
    dominated_use sites doms (TAtom "entry") j (TAtom "y") = true).
  { intros j Time. exact (has_dominator _ _ _ _ _ _ At First Time). }
  cbn [move_function move_insts moves fn_blocks b_insts b_label b_phis b_jump app map
       forallb word_move direction inst_uses value_temps flat_map app].
  rewrite !andb_true_r. destruct (is_reachable doms (TAtom "entry")); [|reflexivity].
  cbn [negb].
  match goal with
  | |- context[?walk (map word_move ms) ?j] =>
    assert (Tail : forall i, 2 < i -> walk (map word_move ms) i = true)
  end.
  { clear At Span First P0. clearbody sites. induction ms as [|[[] z] ms IH]; intros i Later;
      [reflexivity| |].
    all: cbn [map word_move direction inst_uses value_temps flat_map app forallb];
         rewrite IH, Check by lia; try rewrite Value by lia; reflexivity. }
  rewrite Tail, !Check, Value by lia. unfold dominated_use, sites. rewrite P0. reflexivity.
Qed.

(** ## The types of the temporaries

    The function takes one pointer. The check defines
    the evidence temporary once, and each load defines
    the value temporary at the same integer type. *)

Definition value_types ms := flat_map inst_temp_defs (map word_move ms).
Definition move_types ms := [(TAtom "p",P);(TAtom "span",A);(TAtom "y",L)] ++ value_types ms.

(** A loop can execute the initial load repeatedly. Only a second
    static load would define the same name twice. *)
Definition stores_only ms := Forall (fun m => direction m = Write) ms.

Lemma stores_no_defs ms : stores_only ms -> value_types ms = [].
Proof.
  induction 1 as [|[[] z] ms E _ IH]; [reflexivity|discriminate|exact IH].
Qed.

Lemma unique_value ms tail :
  NoDup (TAtom "y" :: map fst (value_types ms) ++ tail) -> stores_only ms.
Proof.
  induction ms as [|[[] z] ms IH]; intro N; [constructor| |constructor; [reflexivity|now apply IH]].
  inversion N as [|? ? Absent _]; subst. exfalso. apply Absent. now left.
Qed.

Lemma move_classes ms : temp_classes_ok (move_types ms) = true.
Proof.
  unfold temp_classes_ok, move_types. cbn [app fold_left].
  match goal with
  | |- context[fold_left ?g _ ?seed] =>
    assert (Same : fold_left g (value_types ms) seed = seed)
  end.
  { induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]. }
  rewrite Same. clear Same. induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma move_defs n s d ms : temp_defs (move_function n s d ms) = move_types ms.
Proof.
  unfold temp_defs, move_types, value_types.
  cbn [move_function move_insts moves fn_params fn_blocks map flat_map
       b_insts b_phis app word_move direction inst_temp_defs].
  now rewrite app_nil_r.
Qed.

Lemma moves_typed md n s d ms :
  8 <= n ->
  forallb (valid_block md (move_function n s d ms) (move_types ms))
    (fn_blocks (move_function n s d ms)) = true.
Proof.
  intro Size. unfold valid_block.
  cbn [move_function fn_blocks b_insts b_phis move_insts moves app map forallb].
  repeat rewrite andb_true_iff. repeat split; try reflexivity.
  - cbn [valid_inst valid_op]. unfold check_ok.
    rewrite (proj2 (Z.ltb_lt 0 n) ltac:(lia)). reflexivity.
  - rewrite forallb_forall. intros ins H.
    apply in_map_iff in H as ([[] off] & <- & _); reflexivity.
Qed.

Lemma move_no_setjmp n s d ms :
  setjmp_func (move_function n s d ms) = false.
Proof.
  unfold setjmp_func. cbn [move_function move_insts moves fn_blocks b_insts app map existsb orb].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma moves_flat_nil {A : Type} (g : inst -> list A) (ms : list move) :
  (forall m, g (word_move m) = []) ->
  flat_map g (map word_move ms) = [].
Proof.
  intro Empty. induction ms as [|m ms IH]; [reflexivity|].
  cbn [map flat_map]. now rewrite Empty,IH.
Qed.

Lemma moves_skip {A : Type} (g : A * Z -> inst -> A * Z) ms a j :
  (forall m k, fst (g (a,k) (word_move m)) = a) ->
  fst (fold_left g (map word_move ms) (a,j)) = a.
Proof.
  intro Keep. revert j. induction ms as [|m ms IH]; [reflexivity|].
  intro j. cbn [map fold_left].
  specialize (Keep m j). destruct (g _ _) as [b i]. cbn in Keep. now subst b.
Qed.

Lemma moves_local n s d ms : valid_locals (move_function n s d ms) = true.
Proof.
  unfold valid_locals, local_objects.
  cbn [move_function move_insts fn_blocks b_insts flat_map fold_left app].
  rewrite moves_flat_nil by (intros [[] z]; reflexivity).
  cbn [forallb b_insts fold_left].
  rewrite !moves_skip by (intros [[] z] j; reflexivity). reflexivity.
Qed.

Lemma move_checks n s d ms :
  extended_crosses (move_function n s d ms) = false /\
  proof_class_defs (move_function n s d ms) = true /\
  limit_reads (move_function n s d ms) = true.
Proof.
  unfold extended_crosses, proof_class_defs, limit_reads.
  cbn [move_function fn_params fn_blocks fn_ret b_phis b_insts move_insts app
       existsb forallb flat_map orb andb].
  rewrite moves_flat_nil by (intros [[] z]; reflexivity).
  unfold moves. induction ms as [|[[] z] ms IH]; [repeat split|exact IH|exact IH].
Qed.

(** ## Exactly which functions pass

    The mandatory first copy already forces the span
    to contain a word. Once each offset fits, the proof
    above supplies the other validation checks. *)

Theorem moves_valid n s d ms :
  stores_only ms ->
  Forall (fits_move n) (moves s d ms) ->
  valid (move_module n s d ms) = Some true.
Proof.
  intros Stores Good.
  assert (Size : 8 <= n).
  { pose proof (Forall_inv Good) as First. unfold fits_move in First. lia. }
  enough (Func : valid_func (move_module n s d ms) (move_function n s d ms) = true).
  { unfold valid, valid_items. cbn [move_module existsb forallb].
    rewrite Func. reflexivity. }
  destruct (move_checks n s d ms) as (Ext & Proofs & Limits).
  unfold valid_func. rewrite move_defs.
  assert (Unique : fresh_temps nm_empty (map fst (move_types ms)) = true)
    by (unfold move_types; rewrite (stores_no_defs _ Stores); reflexivity).
  cbn [move_function fn_blocks].
  match goal with
  | |- context [Cfg.block_intervals ?bs] =>
    replace (Cfg.block_intervals bs) with
      (Cfg.block_intervals (fn_blocks (patch_function 8 0 []))) by reflexivity
  end.
  destruct (Cfg.block_intervals _) as [doms|] eqn:Tree; [|discriminate].
  match goal with
  | |- context [fresh_temps ?m ?xs] =>
    replace (fresh_temps m xs) with true by (symmetry; exact Unique)
  end.
  rewrite Ext, Proofs, moves_dominate, moves_local, move_classes.
  pose proof (moves_typed (move_module n s d ms) n s d ms Size) as Types.
  cbn [move_function fn_blocks] in Types. rewrite Types.
  unfold stage_func. rewrite move_pass, (proj2 (move_tests _ _) Good), Limits.
  reflexivity.
Qed.

Theorem moves_valid_iff n s d ms :
  valid (move_module n s d ms) = Some true <->
  stores_only ms /\ Forall (fits_move n) (moves s d ms).
Proof.
  split; [intro Good|intros [S G]; now apply moves_valid].
  split; [|exact (proj2 (moves_bounded _ _ _ _ Good))].
  pose proof (valid_temp_names _ _ Good (or_introl eq_refl)) as N.
  rewrite move_defs in N. unfold move_types in N. rewrite map_app in N.
  cbn [map fst app] in N. do 2 apply NoDup_cons_iff in N as [_ N].
  apply (unique_value ms []). now rewrite app_nil_r.
Qed.

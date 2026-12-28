(** A check in a strictly dominating block has already
    run when control arrives at a label. We identify
    those instructions and show that every incoming
    edge can supply them, including the backedge of
    a loop that calls the runtime. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Dominance Sites Walk Single.
From Backend Require Import Amd64EmitScope.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Earlier instructions

    A fact at a reachable block must hold along
    every incoming path. No reachable edge enters
    an unreachable block, so we can use all definitions
    to check its outgoing edges. *)

Definition earlier_block doms l a :=
  negb (is_reachable doms l) ||
  (negb (name_eqb (b_label a) l) && dominates doms (b_label a) l).

Definition earlier_instructions doms bs l :=
  flat_map (fun a => if earlier_block doms l a then b_insts a else []) bs.

Definition previous f l := earlier_instructions (fn_doms f) (fn_blocks f) l.

Lemma previous_spec f l i :
  In i (previous f l) <->
  exists a, In a (fn_blocks f) /\ In i (b_insts a) /\ earlier_block (fn_doms f) l a = true.
Proof.
  unfold previous, earlier_instructions. rewrite in_flat_map. split.
  - intros (a & Member & Here). destruct (earlier_block _ _ _) eqn:Test; [|contradiction].
    now exists a.
  - intros (a & Member & Here & Test). exists a. split; [exact Member|now rewrite Test].
Qed.

Theorem previous_entry md f e bs :
  valid md = Some true -> In (IFunc f) md -> fn_blocks f = e :: bs ->
  previous f (b_label e) = [].
Proof.
  intros Valid Fn First.
  destruct (validated_dominance _ _ Valid Fn) as (_ & _ & b & rest & Body & Dom).
  rewrite First in Body. injection Body as <- <-.
  destruct (previous f (b_label e)) as [|i ins] eqn:History; [reflexivity|].
  assert (In i (previous f (b_label e))) as Here by (rewrite History; now left).
  apply previous_spec in Here as (a & _ & _ & Earlier).
  unfold earlier_block in Earlier. rewrite (dom_entry _ _ _ Dom) in Earlier.
  cbn [negb orb] in Earlier. apply andb_true_iff in Earlier as [Other Above].
  rewrite (dom_entry_top _ _ _ Dom _ Above), name_eqb_refl in Other. discriminate.
Qed.

Theorem previous_edge md f b t :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In t (jump_targets (b_jump b)) ->
  incl (previous f (edge_label t)) (previous f (b_label b) ++ b_insts b).
Proof.
  intros Valid Fn Member Target i Here.
  destruct (validated_dominance _ _ Valid Fn) as (Unique & _ & e & bs & Blocks & Dom).
  apply previous_spec in Here as (a & Block & At & Earlier).
  destruct (name_eqb (b_label a) (b_label b)) eqn:Same.
  - apply name_eqb_true in Same. rewrite (unique_source_block _ _ _ Unique Block Member Same) in At.
    apply in_or_app. now right.
  - apply in_or_app. left. apply previous_spec. exists a.
    split; [exact Block|]. split; [exact At|].
    unfold earlier_block in *. rewrite Same.
    destruct (is_reachable (fn_doms f) (b_label b)) eqn:Reach; [|reflexivity].
    assert (Edge : edge (fn_blocks f) (b_label b) (edge_label t)).
    { exists b. split; [exact Member|]. split; [reflexivity|]. now apply target_succ. }
    rewrite Blocks in Edge, Unique.
    rewrite (dom_closed _ _ _ Dom _ _ Unique Reach Edge) in Earlier.
    cbn [negb orb andb] in Earlier |- *. apply andb_true_iff in Earlier as [Other Above].
    destruct (dom_edge _ _ _ Dom _ _ _ Unique Reach Edge Above) as [Eq|Prior]; [|exact Prior].
    now rewrite Eq, name_eqb_refl in Other.
Qed.


(** ## Looking up a check by name

    A [[half_check|half check]] names an earlier
    definition that supplies a bound. We use the
    validator's [[dominance]] test and the uniqueness
    of this definition to find the instruction in
    the current prefix or in an earlier block. *)

Lemma single_in_block f n i a j :
  lookup n (single_definitions f) = Some (DInst i) ->
  In a (fn_blocks f) -> declared_at a n j ->
  exists k, nth_error (b_insts a) k = Some i /\ j = Z.of_nat k.
Proof.
  intros Def Block [d Here].
  destruct (once_position _ _ _ Def) as (site & _ & Single).
  assert (At : In (n,SAt (b_label a) j,d) (def_positions f)).
  { apply in_or_app. right. apply in_flat_map. now exists a. }
  destruct (Single _ _ At) as [_ ->].
  apply in_app_or in Here as [Phi|Inst].
  - apply in_map_iff in Phi as ([x k pairs] & Eq & _). discriminate.
  - destruct (inst_positions_in _ _ _ _ _ _ Inst) as (k & item & Found & Pos & Same & _).
    injection Same as <-. injection Pos as ->. exists k. now split.
Qed.

Lemma single_parameter f n i :
  lookup n (single_definitions f) = Some (DInst i) -> ~ In n (map snd (fn_params f)).
Proof.
  intros Def Param. destruct (once_position _ _ _ Def) as (site & _ & Single).
  apply in_map_iff in Param as (pair & <- & Here).
  assert (At : In (snd pair,SParam,DParam) (def_positions f)).
  { apply in_or_app. left. apply in_map_iff. now exists pair. }
  destruct (Single _ _ At) as [_ Bad]. discriminate.
Qed.

Lemma single_body f n i :
  lookup n (single_definitions f) = Some (DInst i) ->
  exists a, In a (fn_blocks f) /\ In i (b_insts a).
Proof.
  intro Def. destruct (once_position _ _ _ Def) as (site & Here & _).
  apply in_app_or in Here as [Param|Body].
  - apply in_map_iff in Param as (pair & Bad & _). discriminate.
  - apply in_flat_map in Body as (a & Member & Place).
    destruct (local_site _ _ _ _ Place) as (j & ->).
    assert (AtSite : declared_at a n j) by now exists (DInst i).
    destruct (single_in_block _ _ _ _ _ Def Member AtSite) as (k & At & _).
    exists a. split; [exact Member|exact (nth_error_In _ _ At)].
Qed.


Theorem single_history md f b pre x rest n i :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  b_insts b = pre ++ x :: rest -> In n (inst_uses x) ->
  lookup n (single_definitions f) = Some (DInst i) ->
  In i (previous f (b_label b) ++ pre).
Proof.
  intros Valid Fn Member Body Use Single.
  apply in_or_app.
  destruct (is_reachable (fn_doms f) (b_label b)) eqn:Reach.
  - destruct (instruction_source _ _ _ _ _ _ _ Valid Fn Member Reach Body Use)
      as [[Arg|(a & j & Block & Site & Different & Above)]|(j & Site & Earlier)].
    + contradiction (single_parameter _ _ _ Single Arg).
    + left. apply previous_spec. exists a. split; [exact Block|]. split.
      * destruct (single_in_block _ _ _ _ _ Single Block Site) as (k & At & _).
        exact (nth_error_In _ _ At).
      * apply name_eqb_false in Different. unfold earlier_block. now rewrite Different, Above, orb_true_r.
    + right. destruct (single_in_block _ _ _ _ _ Single Member Site) as (k & At & ->).
      rewrite Body, nth_error_app1 in At by (rewrite Zlength_correct in Earlier; lia).
      exact (nth_error_In _ _ At).
  - left. apply previous_spec. destruct (single_body _ _ _ Single) as (a & Block & Here).
    exists a. split; [exact Block|]. split; [exact Here|]. unfold earlier_block. now rewrite Reach.
Qed.

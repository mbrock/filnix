(** A [[limit]] supplies one bound to a check in
    the IR. The AMD64 backend emits a full check and
    drops that operand. We prove that no use of the
    limit survives in any validated function, so the
    emitter always omits the limit itself. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Backend Require Import Plan Abi Amd64Lowering Amd64ProofMaps Amd64ProofPrefix
  Amd64ProofSources Amd64FullCheck Amd64EmitAllocation Amd64EmitFusion.
From Backend Require Amd64FullCheckSemantics.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.

Definition limit_names f :=
  flat_map (fun b => flat_map (fun i => match i with
    | Let n _ (Limit _) _ => [n]
    | _ => []
    end) (b_insts b)) (fn_blocks f).

Lemma limit_defined f b d k size args :
  In b (fn_blocks f) -> In (Let d k (Limit size) args) (b_insts b) ->
  In d (limit_names f).
Proof.
  intros Member Site. apply in_flat_map. exists b. split; [exact Member|].
  apply in_flat_map. eexists. split; [exact Site|now left].
Qed.

Lemma validated_limits md f n :
  valid md = Some true -> In (IFunc f) md -> In n (limit_names f) ->
  limit_reads f = true.
Proof.
  intros Valid Fn Here.
  assert (Checked : module_checked md = true).
  { apply in_flat_map in Here as (b & Member & Here).
    apply in_flat_map in Here as (i & Site & Found).
    apply existsb_exists. exists (IFunc f). split; [exact Fn|].
    apply existsb_exists. exists b. split; [exact Member|]. apply orb_true_iff. left.
    apply existsb_exists. exists i. split; [exact Site|].
    destruct i; try contradiction. destruct o; try contradiction. reflexivity. }
  pose proof (validated_function _ _ Valid Fn) as Good.
  unfold valid_func in Good. destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (block_intervals (b :: bs)); [|discriminate].
  apply andb_true_iff in Good as [_ Stage].
  rewrite Checked in Stage. cbn [negb orb] in Stage.
  unfold stage_func in Stage. apply andb_true_iff in Stage as [T _].
  now apply andb_true_iff in T as [_ T].
Qed.

(** ## Preparing the checks

    Validation forbids reading the result in a jump,
    a phi or a regular instruction. It can only occur
    as the second operand of a check that preparation
    replaces. *)

Definition no_limits limits ns :=
  negb (existsb (fun n => Validate.mem n limits) ns).

Definition restricted limits i :=
  match i with
  | Let _ _ (CheckLimit _ _ _ _) [p; u] =>
      no_limits limits (value_temps [p]) &&
      match u with Tmp n => Validate.mem n limits | _ => false end
  | _ => no_limits limits (inst_uses i)
  end.

Lemma no_read limits n ns :
  In n limits -> no_limits limits ns = true -> ~ In n ns.
Proof.
  intros Limit None Read. unfold no_limits in None. apply negb_true_iff in None.
  enough (existsb (fun x => Validate.mem x limits) ns = true) by congruence.
  apply existsb_exists. exists n. split; [exact Read|].
  apply existsb_exists. exists n. split; [exact Limit|apply name_eqb_refl].
Qed.

Lemma prepared_inputs i :
  incl (inst_uses (Fuse.prepared_check i)) (inst_uses i).
Proof.
  destruct (prepared_cases i) as [->|(q & lo & hi & r & al & args & -> & Kind)]; [apply incl_refl|].
  intros n Use. cbn [inst_uses] in Use. apply value_names in Use.
  destruct Kind; cbn [inst_uses]; apply value_names; cbn [In] in *; tauto.
Qed.

Lemma prepared_limit md types i limits n :
  valid_inst md types i = true -> In n limits -> restricted limits i = true ->
  ~ In n (inst_uses (Fuse.prepared_check i)).
Proof.
  intros Typed Here Check Use.
  assert (Other : no_limits limits (inst_uses i) = true -> False).
  { intro Absent. exact (no_read _ _ _ Here Absent (prepared_inputs _ _ Use)). }
  destruct i; try now apply Other.
  destruct o; try now apply Other.
  destruct args as [|p [|u [|v rest]]]; try now apply Other.
  cbn [restricted] in Check. apply andb_true_iff in Check as [Absent Right].
  destruct u; try discriminate Right. destruct k.
  all: try solve [cbn [valid_inst op_result_ok class_eqb] in Typed;
    repeat rewrite andb_false_r in Typed; discriminate].
  exact (no_read _ _ _ Here Absent Use).
Qed.


Lemma no_prepared_limit md f n :
  valid md = Some true -> In (IFunc f) md -> In n (limit_names f) ->
  ~ graph_reads (map Fuse.prepared_block (fn_blocks f)) n.
Proof.
  intros Valid Fn Limit (pb & Member & Read).
  apply in_map_iff in Member as (b & <- & Block).
  pose proof (validated_limits _ _ _ Valid Fn Limit) as Pass.
  unfold limit_reads in Pass. fold (limit_names f) in Pass.
  destruct (limit_names f) as [|h ns]; [contradiction|].
  set (limits := h :: ns) in *.
  apply forallb_forall with (x := b) in Pass; [|exact Block].
  apply andb_true_iff in Pass as [Pass Phis].
  apply andb_true_iff in Pass as [Inst Jump].
  destruct Read as [At|[(d & k & pairs & Site & At)|(x & Site & At)]].
  - exact (no_read _ _ _ Limit Jump At).
  - apply forallb_forall with (x := Phi d k pairs) in Phis; [|exact Site].
    exact (no_read _ _ _ Limit Phis At).
  - apply in_flat_map in Site as (i & Here & Kept).
    assert (Same : Fuse.prepared_check i = x).
    { destruct i; try contradiction; now destruct Kept as [<-|[]]. }
    subst x.
    apply forallb_forall with (x := i) in Inst; [|exact Here].
    exact (prepared_limit _ _ _ _ _ (validated_inst _ _ _ _ Valid Fn Block Here) Limit Inst At).
Qed.

(** ## Removing the limit

    The use table can contain a name only if the
    fused graph reads it. Since fusion reads only
    inputs from the prepared graph, lowering chooses
    an empty action for each limit. *)

Lemma auxiliary_input bs n :
  nm_mem n (auxiliary_reads bs) = true -> In n (flat_map Abi.fused_reads bs).
Proof.
  unfold auxiliary_reads. destruct (existsb _ _).
  2: { unfold nm_mem. rewrite nm_find_empty. discriminate. }
  enough (forall m : nmap unit, nm_mem n m = false ->
    nm_mem n (fold_left
      (fun a b => fold_left (fun u x => nm_add x tt u) (Abi.fused_reads b) a) bs m) = true ->
    In n (flat_map Abi.fused_reads bs)) as Done.
  { apply Done. unfold nm_mem. rewrite nm_find_empty. reflexivity. }
  induction bs as [|b rest IH]; intros m Empty Used; cbn [fold_left] in Used; [congruence|].
  cbn [flat_map]. apply in_or_app.
  destruct (nm_mem n (fold_left (fun u x => nm_add x tt u) (Abi.fused_reads b) m)) eqn:Here.
  - left. apply Amd64FullCheckSemantics.reads_set in Here as [Bad|Read]; [congruence|exact Read].
  - right. exact (IH _ Here Used).
Qed.

Definition limits_absent f (reads : nmap unit) :=
  forall n, In n (limit_names f) -> nm_mem n reads = false.

Theorem fused_limits md f bs :
  valid md = Some true -> In (IFunc f) md ->
  Fuse.fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  limits_absent f (auxiliary_reads bs).
Proof.
  intros Valid Fn Built n Limit. destruct (nm_mem _ _) eqn:Use; [|reflexivity].
  exfalso. apply (no_prepared_limit _ _ _ Valid Fn Limit).
  exact (fusion_reads _ _ _ Built (auxiliary_input _ _ Use)).
Qed.

Theorem omit_limit md f bs b d size p sy payload :
  valid md = Some true -> In (IFunc f) md ->
  Fuse.fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  In b (fn_blocks f) -> In (Let d L (Limit size) [p]) (b_insts b) ->
  lower_inst sy payload (auxiliary_reads bs) (FPlain (Let d L (Limit size) [p])) =
    Some (PAbi []).
Proof.
  intros Valid Fn Built Block Site. cbn [lower_inst].
  rewrite (fused_limits _ _ _ Valid Fn Built d (limit_defined _ _ _ _ _ _ Block Site)).
  reflexivity.
Qed.

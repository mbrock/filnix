(** Two live pointers can use one [[root]] when they always have
    the same [[lower]]. The register allocator can arrange this for
    a [[flight]] that takes its lower from a parameter. We show
    that neither pointer can be reassigned and that a pointer load
    keeps its own destination. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Validate.
From Backend Require Import Plan FrameSlots Fuse Abi Regs.
From Backend Require Amd64ProofSources.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Counting the definitions

    The candidates come from flights in the original function.
    The count includes parameters, [[phi]] results and every
    instruction result, including all the outputs of a call. *)

Local Definition from_flight params ins d q :=
  In q params /\ exists op args, In (Flight d op args (LowerOf (Tmp q))) ins.

Local Lemma candidate_in params ins acc d q :
  In (d,q) (flight_param_lowers_acc params ins acc) ->
  In (d,q) acc \/ from_flight params ins d q.
Proof.
  revert acc. induction ins as [|i rest IH]; intros acc Here; [now left|].
  assert (Kept : forall old, In (d,q) (flight_param_lowers_acc params rest old) ->
    In (d,q) old \/ from_flight params (i :: rest) d q).
  { intros old Entry. apply IH in Entry as [Prev|[Param [op [args Found]]]].
    - now left.
    - right. split; [exact Param|]. exists op,args. now right. }
  destruct i; try now apply Kept. destruct lower; try now apply Kept.
  destruct p; try now apply Kept. cbn [flight_param_lowers_acc] in Here.
  destruct (_ && _) eqn:Test in Here; [|now apply Kept].
  apply Kept in Here as [[Eq|Prev]|Seen]; [|now left|now right].
  injection Eq as -> ->. right. apply andb_true_iff in Test as [Param _].
  apply existsb_exists in Param as [n [At Same]]. apply term_eqb_eq in Same.
  split; [now subst n|]. eexists _,_. now left.
Qed.

Local Lemma block_candidate f d q :
  let params := map snd (fn_params f) in
  In (d,q) (fold_left (fun acc b => flight_param_lowers_acc params (b_insts b) acc)
                      (fn_blocks f) []) ->
  In (q,DParam) (all_defs f) /\
  exists op args, In (d,DInst (Flight d op args (LowerOf (Tmp q)))) (all_defs f).
Proof.
  intros params.
  assert (Scan : forall bs acc,
    In (d,q) (fold_left (fun prev b => flight_param_lowers_acc params (b_insts b) prev)
                        bs acc) ->
    In (d,q) acc \/ exists b, In b bs /\ from_flight params (b_insts b) d q).
  { induction bs as [|b bs IH]; intros acc Entry; [now left|].
    apply IH in Entry as [First|[x [At Found]]].
    - apply candidate_in in First as [Prev|Seen]; [now left|].
      right. exists b. split; [now left|exact Seen].
    - right. exists x. split; [now right|exact Found]. }
  intro Here. apply Scan in Here as [[]|[b [Block [Param [op [args At]]]]]].
  split.
  - apply in_or_app. left. apply in_map_iff in Param as [x [<- Member]].
    apply in_map_iff. exists x. auto.
  - exists op,args. apply in_or_app. right. apply in_flat_map. exists b.
    split; [exact Block|]. apply in_or_app. right. apply in_flat_map.
    eexists. split; [exact At|now left].
Qed.

Definition definitions_of f d :=
  filter (fun a => name_eqb d (fst a)) (all_defs f).

Local Lemma singleton_definition f d x :
  multiple (counted (defined_names (fn_params f) (fn_blocks f))) d = false ->
  In (d,x) (all_defs f) -> definitions_of f d = [(d,x)].
Proof.
  rewrite Amd64ProofSources.defined_names. intros Count Here.
  pose proof (Amd64ProofSources.count_small d _ nm_empty Count) as Small.
  rewrite nm_find_empty in Small. fold (definitions_of f d) in Small.
  assert (Kept : In (d,x) (definitions_of f d)).
  { apply filter_In. split; [exact Here|apply term_eqb_refl]. }
  destruct (definitions_of f d) as [|a [|b rest]]; cbn in Kept, Small;
    try lia; intuition congruence.
Qed.

(** The flight is the only definition of the destination. The
    entry parameter is the only definition of the donor. *)
Theorem shared_flight_definitions f d q :
  In (d,q) (shared_flights f) ->
  definitions_of f q = [(q,DParam)] /\
  exists op args, definitions_of f d = [(d,DInst (Flight d op args (LowerOf (Tmp q))))].
Proof.
  unfold shared_flights. destruct (setjmp_func f); [contradiction|].
  pose proof (block_candidate f d q) as Source.
  cbn zeta in Source. destruct (fold_left _ _ _) as [|fp fps]; [contradiction|].
  intro Entry. apply filter_In in Entry as [Candidate Check].
  apply negb_true_iff, orb_false_iff in Check as [D Q].
  destruct (Source Candidate) as [Param [op [args Flight]]].
  split; [apply singleton_definition; assumption|].
  exists op,args. apply singleton_definition; assumption.
Qed.

(** ## Destinations of loads

    A load defines its destination independently of any earlier
    flight. Even if the source reuses a temporary name, the plan
    keeps the original alias for that load's root. *)

Lemma let_not_shared f b d k op args q :
  In b (fn_blocks f) -> In (Let d k op args) (b_insts b) ->
  ~ In (d,q) (shared_flights f).
Proof.
  intros Block Inst Shared.
  destruct (shared_flight_definitions _ _ _ Shared) as [_ [o [xs Only]]].
  assert (In (d,DInst (Let d k op args)) (definitions_of f d)) as Here.
  { apply filter_In. split; [|apply term_eqb_refl].
    apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|].
    apply in_or_app. right. apply in_flat_map. eexists. split; [exact Inst|now left]. }
  rewrite Only in Here. destruct Here as [Eq|[]]. discriminate.
Qed.

Local Lemma unchanged_alias aliases fps d src :
  (forall q, ~ In (d,q) fps) ->
  In (KLower (KTmp d), src) (share_aliases fps aliases) <->
  In (KLower (KTmp d), src) aliases.
Proof.
  intro Absent.
  assert (No : find (fun fp => name_eqb (fst fp) d) fps = None).
  { destruct (find _ _) as [[n q]|] eqn:Found; [|reflexivity].
    apply find_some in Found as [At Same]. apply term_eqb_eq in Same.
    cbn [fst] in Same. subst n. contradiction (Absent q). }
  unfold share_aliases. rewrite in_map_iff. split.
  - intros [[x y] [Same Here]].
    destruct x; try discriminate. destruct x; try discriminate. cbn [fst] in Same.
    assert (Eq : n = d).
    { repeat match type of Same with
      | (match ?v with _ => _ end) = _ => destruct v
      end; congruence. }
    subst n. rewrite No in Same. now injection Same as ->.
  - intro Here. exists (KLower (KTmp d),src). split; [|exact Here].
    cbn [fst]. now rewrite No.
Qed.

Theorem let_root_unchanged f p b d op args src :
  In b (fn_blocks f) -> In (Let d P op args) (b_insts b) ->
  In (KLower (KTmp d),src) (fr_aliases (pl_frame (share_param_lowers f p))) <->
  In (KLower (KTmp d),src) (fr_aliases (pl_frame p)).
Proof.
  intros Block Inst.
  pose proof (let_not_shared f b d P op args) as Absent.
  unfold share_param_lowers. destruct (shared_flights f); [reflexivity|].
  apply unchanged_alias. auto.
Qed.

(** Each redirection in the plan goes to the dedicated slot of a
    parameter. The original slot has exactly one user before sharing.
    The parameter and the flight each have exactly one definition. *)
Theorem redirected_root f p d src :
  let before := fr_aliases (pl_frame p) in
  let after := fr_aliases (pl_frame (share_param_lowers f p)) in
  In (KLower (KTmp d),src) after ->
  ~ In (KLower (KTmp d),src) before ->
  exists q op args,
    alias_of before (KLower (KTmp q)) = Some src /\
    alias_users before src = 1 /\
    definitions_of f q = [(q,DParam)] /\
    definitions_of f d = [(d,DInst (Flight d op args (LowerOf (Tmp q))))].
Proof.
  unfold share_param_lowers. remember (shared_flights f) as fps eqn:Choices.
  destruct fps as [|fp fps]; [cbn; contradiction|].
  intros Here Changed. cbn [pl_frame fr_aliases] in Here.
  apply in_map_iff in Here as [[x y] [Same Prev]].
  destruct x; try discriminate. destruct x; try discriminate.
  cbn [fst] in Same.
  destruct (find _ _) as [[k q]|] eqn:Search in Same;
    [|injection Same as -> ->; contradiction].
  destruct (alias_of _ _) as [target|] eqn:Alias in Same;
    [|injection Same as -> ->; contradiction].
  destruct (Nat.eqb _ _) eqn:Users in Same;
    [|injection Same as -> ->; contradiction].
  injection Same as -> ->. apply Nat.eqb_eq in Users.
  apply find_some in Search as [At Eq]. apply term_eqb_eq in Eq.
  cbn [fst] in Eq. subst k. rewrite Choices in At.
  destruct (shared_flight_definitions _ _ _ At) as [Param [op [args Flight]]].
  exists q,op,args. auto.
Qed.

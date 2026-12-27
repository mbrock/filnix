(** Fusion looks for a proof in the current block before consulting
    the function's table of single definitions. Either lookup can
    succeed for a name that the [[validator]] no longer considers
    live. We show that when the validator accepts a reused access,
    both lookups agree with the live fact it used. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Backend Require Import Plan Amd64ProofSources Amd64ReusedEvidence.
From Backend Require Fuse.
Import ListNotations.

(** ## Removing proof names

    When a temporary changes, the compiler drops the old proof
    with that name. It also visits a reverse index to invalidate
    checks on the old pointer. This second traversal can only
    remove entries from the proof table. *)

Local Lemma remove_only {X} (step : nmap value -> X -> nmap value) m xs q p :
  (forall n x, nm_find q (step n x) = Some p -> nm_find q n = Some p) ->
  nm_find q (fold_left step xs m) = Some p -> nm_find q m = Some p.
Proof.
  intro Remove. revert m. induction xs as [|x xs IH]; intros m Found; [exact Found|].
  exact (Remove m x (IH _ Found)).
Qed.

Lemma killed_lookup d pr q p :
  nm_find q (Fuse.by_q (Fuse.proofs_kill d pr)) = Some p ->
  name_eqb q d = false /\ nm_find q (Fuse.by_q pr) = Some p.
Proof.
  unfold Fuse.proofs_kill. intro Found.
  assert (Kept : nm_find q (nm_remove d (Fuse.by_q pr)) = Some p).
  { destruct (nm_find d (Fuse.by_p pr)) as [qs|]; [|exact Found].
    cbn [Fuse.by_q] in Found.
    refine (remove_only _ _ _ _ _ _ Found).
    intros m x. destruct (nm_find x m) as [[n| |]|]; try trivial.
    destruct (name_eqb n d); [|trivial].
    rewrite nm_find_remove. destruct (name_eqb q x); congruence. }
  rewrite nm_find_remove in Kept. destruct (name_eqb q d); [discriminate|auto].
Qed.

Definition before_inst i pr :=
  match inst_def_first i with Some d => Fuse.proofs_kill d pr | None => pr end.

Definition after_inst i fi pr :=
  let before := before_inst i pr in
  let checked :=
    match i with
    | Let q A (Check _ _ _ _) [p]
    | Let q A (HalfCheck _ _ _ _ _) [Tmp _; p] => Fuse.proofs_add q p before
    | _ => before
    end in
  fold_left (fun table d => Fuse.proofs_kill (fst d) table) (finst_defs fi) checked.

Lemma before_lookup i pr q p :
  nm_find q (Fuse.by_q (before_inst i pr)) = Some p ->
  nm_find q (Fuse.by_q pr) = Some p.
Proof.
  unfold before_inst. destruct (inst_def_first i) as [d|]; [|trivial].
  exact (fun Found => proj2 (killed_lookup _ _ _ _ Found)).
Qed.

Local Lemma after_lookup i fi pr q p :
  nm_find q (Fuse.by_q (after_inst i fi pr)) = Some p ->
  nm_find q (Fuse.by_q (before_inst i pr)) = Some p \/
  exists fa, check_fact i = Some fa /\ f_q fa = q /\ f_p fa = p.
Proof.
  unfold after_inst. cbv zeta.
  generalize (finst_defs fi). intros defs.
  induction defs as [|d defs IH] using rev_ind.
  - cbn [fold_left]. destruct i as [x k o args| | | | | | | | | | ]; try now left.
    destruct k; try now left. destruct o; try now left.
    all: destruct args as [|a1 [|a2 [|a3 rest]]]; try now left.
    all: try (destruct a1; try now left).
    all: cbn [Fuse.proofs_add Fuse.by_q]; rewrite nm_find_add;
         destruct (name_eqb q x) eqn:Eq; [|now left].
    all: apply term_eqb_eq in Eq; subst x; intro H; injection H as <-; right;
         eexists; split; [reflexivity|split; reflexivity].
  - rewrite fold_left_app. cbn [fold_left]. intro Found.
    exact (IH (proj2 (killed_lookup _ _ _ _ Found))).
Qed.

(** ## Advancing the two tables

    A new check overwrites any earlier proof with its name. The
    validator removes the earlier fact before adding its new one.
    This order also covers a scheduled check that the compiler
    has already turned into a full check. *)

Definition prepare_check i :=
  match i with
  | Let q A (CheckAhead lo hi r al _) args => Let q A (Check lo hi r al) args
  | _ => i
  end.

Lemma prepare_fact i : check_fact (prepare_check i) = check_fact i.
Proof.
  destruct i as [q k o args| | | | | | | | | | ]; try reflexivity.
  destruct k; try reflexivity. destruct o; reflexivity.
Qed.

Lemma prepare_first i : inst_def_first (prepare_check i) = inst_def_first i.
Proof.
  destruct i as [q k o args| | | | | | | | | | ]; try reflexivity.
  destruct k; try reflexivity. destruct o; reflexivity.
Qed.

Lemma before_prepared i pr : before_inst (prepare_check i) pr = before_inst i pr.
Proof. unfold before_inst. now rewrite prepare_first. Qed.

Local Lemma check_defines_first i fa :
  check_fact i = Some fa -> inst_def_first i = Some (f_q fa).
Proof.
  destruct i as [q k o args| | | | | | | | | | ]; try discriminate.
  destruct k, o; try discriminate; destruct args as [|a1 [|a2 [|a3 [|a4 rest]]]];
    try discriminate; intro H; injection H as <-; reflexivity.
Qed.

Local Lemma new_fact s i rest live rest' live' fa fb :
  checked_inst_rest s i rest live = Some (rest',live') ->
  check_fact i = Some fb -> In fa live' -> f_q fb = f_q fa -> fa = fb.
Proof.
  intros Valid Check Member Eq.
  destruct (access_fact_some _ _ Check) as [fc Access].
  destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Check Access Valid)
    as [a [_ [_ Out]]].
  rewrite Out in Member. apply evidence_after_incl in Member as [<-|Old]; [reflexivity|].
  unfold evidence_after in Old.
  rewrite (check_fact_preserving _ _ Check), (check_defines_first _ _ Check), Eq in Old.
  apply filter_In in Old as [_ Fresh]. rewrite name_eqb_refl in Fresh. discriminate.
Qed.

Definition local_agrees pr live :=
  forall fa p, In fa live -> nm_find (f_q fa) (Fuse.by_q pr) = Some p -> f_p fa = p.

Lemma local_agrees_step s i rest live rest' live' pr fi :
  local_agrees pr live ->
  checked_inst_rest s i rest live = Some (rest',live') ->
  local_agrees (after_inst (prepare_check i) fi pr) live'.
Proof.
  intros Agree Valid fa p Member Found.
  destruct (after_lookup _ _ _ _ _ Found) as [Before|[fb [Check [Eq Ptr]]]].
  - rewrite before_prepared in Before.
    destruct (proj2 (pass_live_after _ _ _ _ _ _ Valid) _ Member) as [Old|New].
    + exact (Agree fa p Old (before_lookup _ _ _ _ Before)).
    + unfold before_inst in Before. rewrite (check_defines_first _ _ New) in Before.
      apply killed_lookup in Before as [Ne _]. now rewrite name_eqb_refl in Ne.
  - rewrite prepare_fact in Check.
    now rewrite (new_fact _ _ _ _ _ _ _ _ Valid Check Member Eq).
Qed.

(** A lookup consults the block table after invalidating the
    instruction's destination. If that entry is missing, fusion
    consults the table computed from the entire function. *)
Theorem operand_agrees f live pr i q p fa :
  sourced f live -> local_agrees pr live ->
  fact_of q live = Some fa ->
  proof_operand (single_table f) (before_inst i pr) q = Some p ->
  f_p fa = p.
Proof.
  intros Sources Agree Fact Found. destruct (fact_of_in _ _ _ Fact) as [Member <-].
  unfold proof_operand in Found.
  destruct (nm_find (f_q fa) (Fuse.by_q (before_inst i pr))) eqn:Local.
  - injection Found as ->. exact (Agree fa p Member (before_lookup _ _ _ _ Local)).
  - exact (single_table_agrees f fa p (Sources fa Member) Found).
Qed.

(** When validation accepts the access and fusion selects an
    operand, the proof name and the chosen operand evaluate to the
    same pointer. The evidence applies to that pointer, including
    when several earlier checks justify the requested span. *)
Theorem validated_operand ge md fr m l k i rest live rest' live' pr q p x off need :
  let f := fr_fn fr in
  checked_module md -> In (IFunc f) md ->
  is_reachable (fn_doms f) l = true ->
  scope_plain ge fr m -> point_site f (fr_at fr) = Some (l,k) ->
  facts_hold ge m (fr_env fr) live -> facts_dominate f l k live ->
  raw_access i = Some (q,x,off,need) ->
  checked_inst_rest (fn_src md f) i rest live = Some (rest',live') ->
  sourced f live -> local_agrees pr live ->
  proof_operand (single_table f) (before_inst i pr) q = Some p ->
  exists pp, lookup q (fr_env fr) = Some (WPtr pp) /\
    value_x ge (fr_env fr) P p = Some (WPtr pp) /\
    reuse_evidence m pp i q /\
    exists fa, fact_of q live = Some fa /\ f_p fa = p.
Proof.
  intros f Md Fn Reach Scope Site Live Dom Raw Valid Sources Agree Found.
  destruct (validated_reuse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Md Fn Reach Scope Site Live Dom Raw Valid)
    as [fa [pp [Fact [Q [Pointer Evidence]]]]].
  pose proof (operand_agrees _ _ _ _ _ _ _ Sources Agree Fact Found) as Chosen.
  rewrite Chosen in Pointer.
  exists pp. repeat split; try assumption. now exists fa.
Qed.

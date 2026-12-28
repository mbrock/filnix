(** We characterize the IR instructions that the
    word emitter can encode. A check fuses with a
    consumer at offset zero. A later use may have
    a displacement, and it may refer to a check
    from a different block if its proof name has
    only one definition. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds
  Amd64WordSelection Amd64EmitEdges Amd64EmitScope Amd64EmitReads Amd64EmitSupply Amd64WordReads Amd64WordNames Amd64WordLocal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition zero_consumer rest :=
  match rest with
  | [] => False
  | i :: _ =>
      match Validate.raw_access i with
      | Some (_,_,off,_) => off = 0
      | None => True
      end
  end.

Definition fits_instruction f pre i rest :=
  match Fuse.prepared_check i with
  | Let _ A (Check _ n _ al | HalfCheck _ _ n _ al) _ => supported_check n al /\ zero_consumer rest
  | _ =>
      match Validate.raw_access i with
      | Some (q,_,off,_) =>
          -2147483648 <= off <= 2147483647 /\ (tested q pre \/ defined_once f q)
      | None => True
      end
  end.

Fixpoint fits_from f pre ins : Prop :=
  match ins with
  | [] => True
  | i :: rest => fits_instruction f pre i rest /\ fits_from f (pre ++ [i]) rest
  end.

Definition fits_instructions f := Forall (fun b => fits_from f [] (b_insts b)) (fn_blocks f).

(** ## Reusing a proof name

    The IR validator already established that a
    proof exists. We only have to find out which
    table can supply it to the emitter and whether
    the displacement fits. *)

Lemma proof_exists f p s i rest live tail after q x off need :
  supported_function p f -> sourced f live ->
  checked_inst_rest s i rest live = Some (tail,after) ->
  Validate.raw_access i = Some (q,x,off,need) ->
  tail = rest /\ anywhere f q.
Proof.
  intros Sub Sources Step Raw.
  rewrite checked_inst_rest_generic in Step by exact (raw_access_not_special _ _ Raw).
  destruct (generic_rest_shape _ _ _ _ _ _ Step) as (Tail & _ & Lookup). split; [exact Tail|].
  destruct (Lookup _ _ _ _ Raw) as (fa & Found & _).
  destruct (fact_of_in _ _ _ Found) as [Here Name].
  destruct (Sources fa Here) as (b & j & Member & At & Test).
  exists b. split; [exact Member|]. exists j. split; [exact At|].
  destruct (supported_member _ _ _ _ Sub Member At) as [d n r al o args origin Input| |d k t off0 x0 Int| |d k op vs Op];
    try discriminate.
  3: now destruct Op.
  2: destruct k; discriminate.
  rewrite (test_fact _ _ _ _ _ _ _ Input) in Test.
  injection Test as <-. cbn [f_q] in Name. subst d. now exists o,args.
Qed.

Definition selects single pr i rest :=
  let prepared := Fuse.prepared_check i in
  Fuse.fused_step single (before_inst prepared pr) prepared (Fuse.prepared_insts rest).

Lemma raw_info p i q x off need :
  supported_inst p i -> Validate.raw_access i = Some (q,x,off,need) ->
  consumer i /\ Fuse.reusable i = Some (q,off) /\
  (forall f pre rest, fits_instruction f pre i rest <->
    -2147483648 <= off <= 2147483647 /\ (tested q pre \/ defined_once f q)) /\
  forall fi pr, after_inst (Fuse.prepared_check i) fi pr =
    fold_left (fun table d => Fuse.proofs_kill (fst d) table) (finst_defs fi) (before_inst i pr).
Proof.
  intros Sub Raw.
  destruct (word_raw _ _ _ Sub Raw) as
    [(d & k & t & disp & a & Int & ->)|(w & disp & val & a & Int & ->)].
  1: destruct (integer_class _ _ Int) as [->| ->].
  all: injection Raw as <- <- <- <-; split; [intros dst (op & args & Eq); discriminate|].
  all: split; [reflexivity|]; split; intros; reflexivity.
Qed.

Lemma raw_selected p single pr i rest q x off need :
  supported_inst p i -> Validate.raw_access i = Some (q,x,off,need) ->
  ((exists fi take, selects single pr i rest = Some (fi,take)) <->
    -2147483648 <= off <= 2147483647 /\
    exists v, proof_operand single (before_inst i pr) q = Some v).
Proof.
  intros Sub Raw. unfold selects. cbn zeta.
  destruct (Amd64ProofPrefix.raw_shape _ _ _ _ _ (Fuse.prepared_insts rest) Raw)
    as [_ [Same [Skip _]]]. unfold prepare_check in Same. rewrite Same. split.
  - intros (fi & take & Step).
    destruct (raw_info _ _ _ _ _ _ Sub Raw) as (_ & Found & _).
    unfold Fuse.fused_step in Step. rewrite Found, Skip in Step.
    unfold proof_operand.
    destruct (nm_find q (Fuse.by_q (before_inst i pr))) as [v|];
      [|destruct (nm_find q single) as [v|]]; try discriminate.
    all: destruct ((_ <=? off) && (off <=? _)) eqn:Bounds; [|discriminate].
    all: split; [rewrite andb_true_iff, !Z.leb_le in Bounds; exact Bounds|now exists v].
  - intros [Bounds [v Lookup]]. destruct (word_raw _ _ _ Sub Raw) as
      [(d & k & t & disp & a & Int & ->)|(w & disp & val & a & Int & ->)].
    all: injection Raw as <- <- <- <-.
    + eexists. exists false. eapply fuse_reused_load. exact (conj Lookup Bounds).
    + eexists. exists false. eapply fuse_reused_store. exact (conj Lookup Bounds).
Qed.


Definition possible f pr i rest := exists fi take, selects (single_table f) pr i rest = Some (fi,take).

Definition advances f p pr i rest pre' tail :=
  forall fi take, selects (single_table f) pr i rest = Some (fi,take) ->
    remaining take rest = tail /\ local_table p pre' (after_inst (Fuse.prepared_check i) fi pr).

Lemma plain_encoding f pre p d k o vs rest :
  plain_op p k o vs ->
  let i := Let d k o vs in
  consumer i /\ fits_instruction f pre i rest /\
  forall fi pr, after_inst (Fuse.prepared_check i) fi pr =
    fold_left (fun table d => Fuse.proofs_kill (fst d) table) (finst_defs fi) (before_inst i pr).
Proof.
  intro Op. destruct Op.
  all: split; [intros dst (op & args & Eq); discriminate|split; [exact I|reflexivity]].
Qed.

Theorem raw_step md f p b pre pr i rest q x off need :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> b_insts b = pre ++ i :: rest ->
  local_table p pre pr -> Validate.raw_access i = Some (q,x,off,need) ->
  anywhere f q ->
  (possible f pr i rest <-> fits_instruction f pre i rest) /\
  advances f p pr i rest (pre ++ [i]) rest.
Proof.
  intros Valid Fn Sub Member Body Table Raw Source.
  assert (At : In i (b_insts b)) by (rewrite Body; apply in_or_app; right; now left).
  pose proof (supported_member _ _ _ _ Sub Member At) as Inst.
  assert (Part : incl pre (b_insts b)) by (rewrite Body; apply incl_appl, incl_refl).
  destruct (raw_info _ _ _ _ _ _ Inst Raw) as (Access & Use & Fits & Update).
  pose proof (lookup_table _ _ _ _ _ _ _ Valid Fn Sub Member Part At Table Access) as Before.
  split.
  - unfold possible. rewrite (raw_selected _ _ _ _ _ _ _ _ _ Inst Raw).
    rewrite (can_reuse _ _ _ _ _ _ Valid Fn Sub Before Source).
    symmetry. apply Fits.
  - intros fi take Step.
    assert (Uses : Fuse.reusable i <> None) by congruence.
    destruct (Amd64ProofPrefix.raw_shape _ _ _ _ _ [] Raw) as [_ [Same _]].
    unfold prepare_check in Same. unfold selects in Step. rewrite Same in Step.
    destruct (reused_data _ _ _ _ _ _ _ Inst Uses Step) as [Data ->]. split; [reflexivity|].
    pose proof (finish_access _ _ _ _ _ _ _ _ Valid Fn Sub Member Part At Before Access Data) as Next.
    now rewrite Update.
Qed.


(** ## Fusing the first consumer

    The validation rule pairs a check with the
    next instruction. It can allow a displacement
    that the fused addressing mode cannot encode.
    We track this case separately from all later
    uses of the same proof name. *)

Lemma fitting_check n r al :
  Fuse.emitted_check (Check 0 n r al) = true <-> supported_check n al.
Proof.
  split; [apply supported_size|].
  cbn [Fuse.emitted_check]. rewrite !andb_true_iff, !orb_true_iff, !Z.eqb_eq, Z.ltb_lt, Z.leb_le.
  intros [[Pos Bound] Alignment]. split; [split; lia|tauto].
Qed.

Lemma paired_consumer p q n r al i rest :
  supported_inst p i -> proof_use i q 0 n r al = true ->
  consumer i /\
  (exists a, Fuse.proven_access Fuse.Heap i q (at_pointer p) = Some a /\
    (Fuse.access_offset a = 0 <-> zero_consumer (i :: rest))) /\
  forall f pre, tested q pre -> zero_consumer (i :: rest) ->
    fits_instruction f pre i rest.
Proof.
  intros Sub Use.
  destruct Sub as [d m right align o args origin Input|d|dest k t disp d Int|w disp v d Int|d k op vs Op].
  5: now destruct Op.
  { unfold proof_use, covered_access in Use.
    rewrite (test_raw _ _ _ _ _ _ _ Input) in Use. discriminate. }
  2: destruct (integer_class _ _ Int) as [->| ->].
  all: split; [intros dst (o & args & Eq); discriminate|].
  1: { cbn [proof_use] in Use. apply term_eqb_eq in Use. subst d.
    split; [|now intros]. cbn [Fuse.proven_access]. rewrite name_eqb_refl. eexists. now split. }
  all: cbn [proof_use covered_access Validate.raw_access] in Use;
    destruct (access_size_align _) as [bytes align] eqn:Size;
    repeat rewrite andb_true_iff in Use;
    destruct Use as [[[[[[Same _] _] _] _] _] _];
    apply term_eqb_eq in Same; subst d; split.
  all: try solve [cbn [Fuse.proven_access]; rewrite name_eqb_refl; eexists; now split].
  all: intros f pre Seen Zero; change (disp = 0) in Zero; subst disp;
    split; [lia|now left].
Qed.


Lemma fits_test f pre origin q p n r al i rest :
  prepares origin q p n r al i ->
  (fits_instruction f pre i rest <-> supported_check n al /\ zero_consumer rest).
Proof.
  intro Input. unfold fits_instruction. rewrite (prepared_test _ _ _ _ _ _ _ Input).
  now destruct origin as [[bd earlier]|].
Qed.

Theorem pair_step md f p b pre pr q n r al o args i rest origin :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> b_insts b = pre ++ Let q A o args :: i :: rest ->
  prepares origin q (Tmp p) n r al (Let q A o args) ->
  local_table p pre pr -> proof_use i q 0 n r al = true ->
  let lead := pre ++ [Let q A o args] in
  (possible f pr (Let q A o args) (i :: rest) <->
    fits_instruction f pre (Let q A o args) (i :: rest) /\
    fits_instruction f lead i rest) /\
  advances f p pr (Let q A o args) (i :: rest) (lead ++ [i]) rest.
Proof.
  intros Valid Fn Sub Member Body Input Table Use lead.
  assert (At : In i (b_insts b)) by (rewrite Body; apply in_or_app; right; right; now left).
  assert (Here : In (Let q A o args) (b_insts b)) by
    (rewrite Body; apply in_or_app; right; now left).
  pose proof (supported_member _ _ _ _ Sub Member At) as Inst.
  destruct (paired_consumer _ _ _ _ _ _ rest Inst Use) as
    (Access & (a & Found & Zero) & First).
  assert (Step : selects (single_table f) pr (Let q A o args) (i :: rest) =
    if Fuse.emitted_check (Check 0 n r al) && (Fuse.access_offset a =? 0)
    then Some (FFused (test_opcode (test_bound origin) n r al) a,true) else None).
  { unfold selects. cbn zeta.
    rewrite (word_cons _ _ _ Inst), (fused_test _ _ _ _ _ _ _ _ _ _ _ Input).
    unfold test_result. unfold at_pointer in Found. now rewrite Found. }
  split.
  - unfold possible. rewrite Step, (fits_test _ _ _ _ _ _ _ _ _ _ Input).
    assert (Tested : tested q lead).
    { unfold lead. apply tested_step. right. now exists o,args. }
    destruct (Fuse.emitted_check _ && _) eqn:Test.
    + rewrite andb_true_iff, fitting_check, Z.eqb_eq, Zero in Test.
      split; [intro _H; split; [exact Test|exact (First _ _ Tested (proj2 Test))]|intros _; eexists; eexists; reflexivity].
    + split; [intros (fi & take & Eq); discriminate|].
      intros [Good _]. rewrite <- Zero, <- Z.eqb_eq, <- (fitting_check n r al),
        <- andb_true_iff in Good. congruence.
  - intros fi take Selected. rewrite Step in Selected. destruct (Fuse.emitted_check _ && _);
      [|discriminate]. injection Selected as <- <-. split; [reflexivity|].
    assert (Part : incl lead (b_insts b)).
    { unfold lead. rewrite Body. apply incl_app; [apply incl_appl, incl_refl|].
      intros x [<-|[]]. apply in_or_app. right. now left. }
    rewrite (test_update _ _ _ _ _ _ _ _ _ Input).
    exact (finish_access _ _ _ _ _ _ _ (FFused (test_opcode (test_bound origin) n r al) a)
      Valid Fn Sub Member Part At
      (local_check _ _ _ _ _ _ _ _ _ Valid Fn Sub Member Here Table) Access
      (access_data _ _ _ _ _ Inst Found)).
Qed.

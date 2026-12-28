(** A word load writes a scalar. It can reuse
    neither the name of a check nor the name of
    the pointer. Thus fusion retains the local
    proofs it has collected even when the code
    overwrites scalar temporaries. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds
  Amd64WordSelection Amd64EmitEdges Amd64EmitScope Amd64EmitReads Amd64EmitSupply Amd64WordReads Amd64WordNames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma keep_check pr d q p :
  q <> d -> p <> d -> nm_find q (Fuse.by_q pr) = Some (Tmp p) ->
  nm_find q (Fuse.by_q (Fuse.proofs_kill d pr)) = Some (Tmp p).
Proof.
  intros Q P Known. unfold Fuse.proofs_kill.
  assert (Kept : nm_find q (nm_remove d (Fuse.by_q pr)) = Some (Tmp p)).
  { rewrite nm_find_remove. destruct (name_eqb q d) eqn:Same; [|exact Known].
    exfalso. now apply Q, term_eqb_eq. }
  destruct (nm_find d (Fuse.by_p pr)) as [qs|]; [|exact Kept]. cbn [Fuse.by_q].
  revert Kept. generalize (nm_remove d (Fuse.by_q pr)). clear Known.
  induction qs as [|a rest IH]; intros m Here; [exact Here|].
  cbn [fold_left]. apply IH.
  destruct (nm_find a m) as [[n| |]|] eqn:Found; try exact Here.
  destruct (name_eqb n d) eqn:Hit; [|exact Here].
  rewrite nm_find_remove. destruct (name_eqb q a) eqn:Same; [|exact Here].
  apply term_eqb_eq in Same. subst a. rewrite Here in Found.
  injection Found as <-. exfalso. now apply P, term_eqb_eq.
Qed.

Definition local_table p pre pr :=
  forall q v, nm_find q (Fuse.by_q pr) = Some v <-> tested q pre /\ v = Tmp p.

Lemma start_local p : local_table p [] Fuse.proofs_empty.
Proof.
  intros q v. cbn [Fuse.proofs_empty Fuse.by_q]. rewrite nm_find_empty.
  split; [discriminate|intros [(i & [] & _) _]].
Qed.

Lemma body_class f b i q k :
  In b (fn_blocks f) -> In i (b_insts b) -> In (q,k) (inst_temp_defs i) ->
  In (q,k) (temp_defs f).
Proof.
  intros Block Inst Def. apply in_or_app. right. apply in_flat_map. exists b.
  split; [exact Block|]. apply in_or_app. right. apply in_flat_map. now exists i.
Qed.

Lemma tested_class f q :
  anywhere f q -> In (q,A) (temp_defs f).
Proof.
  intros (b & Member & i & Here & op & vs & ->).
  exact (body_class _ _ _ _ _ Member Here (or_introl eq_refl)).
Qed.

Lemma separate_test md f d q :
  valid md = Some true -> In (IFunc f) md -> scalar f d -> anywhere f q -> q <> d.
Proof.
  intros Valid Fn Scalar Test ->.
  pose proof (Amd64AllocatedClasses.classes_ok _ _ Valid Fn) as Typed.
  destruct Scalar as [Long|Short].
  - discriminate (Amd64AllocatedClasses.unique_class _ _ _ _ Typed (tested_class _ _ Test) Long).
  - discriminate (Amd64AllocatedClasses.unique_class _ _ _ _ Typed (tested_class _ _ Test) Short).
Qed.

Lemma local_scalar md f p b pre pr d :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> incl pre (b_insts b) ->
  local_table p pre pr -> scalar f d -> local_table p pre (Fuse.proofs_kill d pr).
Proof.
  intros Valid Fn Sub Member Part Table Data q v. split.
  - intro Here. apply Table. exact (proj2 (killed_lookup _ _ _ _ Here)).
  - intros [Test ->]. apply keep_check; [| |apply Table; now split].
    + apply (separate_test _ _ _ _ Valid Fn Data). exists b. split; [exact Member|].
      destruct Test as (i & Here & Defined). exists i. split; [now apply Part|exact Defined].
    + exact (not_eq_sym (scalar_different _ _ _ _ Valid Fn Sub Data)).
Qed.


Lemma tested_step a pre i :
  tested a (pre ++ [i]) <-> tested a pre \/ tests_name a i.
Proof.
  split.
  - intros (x & Here & Def). apply in_app_or in Here as [Past|[<-|[]]];
      [left; now exists x|now right].
  - intros [(x & Here & Def)|New].
    + exists x. split; [apply in_or_app; now left|exact Def].
    + exists i. split; [apply in_or_app; right; now left|exact New].
Qed.

Lemma local_check md f p b pre pr q o args :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> In (Let q A o args) (b_insts b) ->
  local_table p pre pr ->
  local_table p (pre ++ [Let q A o args])
    (Fuse.proofs_add q (Tmp p) (Fuse.proofs_kill q pr)).
Proof.
  intros Valid Fn Sub Member Here Table.
  assert (Other : p <> q).
  { intros ->. pose proof (body_class _ _ _ _ _ Member Here (or_introl eq_refl)) as Typed.
    pose proof (typed_data _ _ _ _ Valid Fn (pointer_def _ _ Sub) eq_refl _ Typed). discriminate. }
  intros a v. cbn [Fuse.proofs_add Fuse.by_q]. rewrite nm_find_add, tested_step.
  destruct (name_eqb a q) eqn:Same.
  - apply term_eqb_eq in Same. subst a. split.
    + intro Eq. injection Eq as <-. split; [right; now exists o,args|reflexivity].
    + intros [_ ->]. reflexivity.
  - apply Dominance.name_eqb_false in Same. split.
    + intro Found. apply killed_lookup in Found as [_ Old]. apply Table in Old. tauto.
    + intros [[Known|(op & vs & Eq)] ->].
      * apply keep_check; [exact Same|exact Other|apply Table; now split].
      * injection Eq as -> _ _. contradiction.
Qed.

Lemma local_unchanged p pre pr i :
  local_table p pre pr -> (forall q, ~ tests_name q i) -> local_table p (pre ++ [i]) pr.
Proof.
  intros Table Other q v. rewrite tested_step, (Table q v). specialize (Other q). tauto.
Qed.


(** ## Accesses retain the table

    The lookup for a load takes place after any
    old mapping for the destination has been
    removed. A second removal occurs when the
    selected instruction records its result. *)

Definition consumer i := forall q, ~ tests_name q i.

Lemma lookup_table md f p b pre pr i :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> incl pre (b_insts b) -> In i (b_insts b) ->
  local_table p pre pr -> consumer i ->
  local_table p pre (before_inst i pr).
Proof.
  intros Valid Fn Sub Member Part Here Table Access.
  destruct (supported_member _ _ _ _ Sub Member Here) as [q n r al o args origin Test|q|d k t off q Int|w off v q Int|d k o vs Op].
  - exfalso. apply (Access q). now exists o,args.
  - exact Table.
  - exact (local_scalar _ _ _ _ _ _ _ Valid Fn Sub Member Part Table
      (load_scalar _ _ _ _ _ _ _ Int Member Here)).
  - exact Table.
  - exact (local_scalar _ _ _ _ _ _ _ Valid Fn Sub Member Part Table
      (defined_scalar _ _ _ _ _ _ (plain_kind _ _ _ _ Op) Member Here)).
Qed.

Lemma finish_access md f p b pre pr i fi :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> incl pre (b_insts b) -> In i (b_insts b) ->
  local_table p pre pr -> consumer i -> same_data i fi ->
  local_table p (pre ++ [i])
    (fold_left (fun table d => Fuse.proofs_kill (fst d) table) (finst_defs fi) pr).
Proof.
  intros Valid Fn Sub Member Part Here Table Access [_ Defs].
  rewrite Defs. apply local_unchanged; [|exact Access].
  destruct (supported_member _ _ _ _ Sub Member Here) as [q n r al o args origin Test|q|d k t off q Int|w off v q Int|d k o vs Op].
  - exfalso. apply (Access q). now exists o,args.
  - exact Table.
  - exact (local_scalar _ _ _ _ _ _ _ Valid Fn Sub Member Part Table
      (load_scalar _ _ _ _ _ _ _ Int Member Here)).
  - exact Table.
  - exact (local_scalar _ _ _ _ _ _ _ Valid Fn Sub Member Part Table
      (defined_scalar _ _ _ _ _ _ (plain_kind _ _ _ _ Op) Member Here)).
Qed.

Theorem can_reuse md f p q pr pre :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  local_table p pre pr -> anywhere f q ->
  ((exists v, proof_operand (single_table f) pr q = Some v) <->
    tested q pre \/ defined_once f q).
Proof.
  intros Valid Fn Sub Table Known.
  assert (Local : present q (Fuse.by_q pr) <-> tested q pre).
  { split.
    - intros [v Hit]. exact (proj1 (proj1 (Table q v) Hit)).
    - intro Here. exists (Tmp p). apply Table. now split. }
  assert (Either : (exists v, proof_operand (single_table f) pr q = Some v) <->
    present q (Fuse.by_q pr) \/ present q (single_table f)).
  { unfold proof_operand, present. destruct (nm_find q (Fuse.by_q pr)) as [v|].
    - split; [intros _; left; now exists v|intros _; now exists v].
    - split; [intro H; now right|intros [[v H]|Found]; [discriminate|exact Found]]. }
  rewrite Either, Local, (global_table _ _ _ _ Valid Fn Sub). tauto.
Qed.

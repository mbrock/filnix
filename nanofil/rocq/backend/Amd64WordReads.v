(** A check and its consumer become one selected
    access. The proof name disappears from the
    register graph. We show that the consumer
    still defines its data result and that every
    new read of a pointer has a source. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds
  Amd64WordSelection Amd64EmitEdges Amd64EmitScope Amd64EmitReads Amd64EmitSupply.
From Backend Require Import Amd64FullCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition payload_reads fi :=
  match fi with
  | FFused _ a | FReused a => access_value_uses a
  | _ => []
  end.

Lemma stored_data f v n :
  scalar_operand f v -> In n (value_temps [v]) -> scalar f n.
Proof.
  destruct v as [x|z|g]; intros Data Here; try contradiction.
  destruct Here as [<-|[]]. exact Data.
Qed.

Lemma data_reads f p addr cs a n :
  word_data f p addr cs a -> In n (access_uses a) ->
  n = p \/ (scalar f n /\ In n (access_value_uses a)).
Proof.
  intros Data Here. destruct Data as [d k t off Int Def Allow|w v off Int Val Allow].
  - destruct Here as [<-|[]]. now left.
  - apply in_app_or in Here as [Use|[<-|[]]]; [|now left].
    right. split; [exact (stored_data _ _ _ Val Use)|exact Use].
Qed.

Lemma read_origin f p root addr cs fi n :
  word_rule f p root addr cs fi -> In n (finst_uses fi) ->
  n = p \/ (scalar f n /\ In n (payload_reads fi)).
Proof.
  intros Rule Here. destruct Rule as [side k r al a Size Zero [Touch|Data] Prior|a Data Range].
  - subst a. destruct Here as [<-|[]]. now left.
  - exact (data_reads _ _ _ _ _ _ Data Here).
  - exact (data_reads _ _ _ _ _ _ Data Here).
Qed.

Definition same_data i fi :=
  incl (payload_reads fi) (inst_uses i) /\ finst_defs fi = inst_temp_defs i.

Lemma access_data p i q place a :
  supported_inst p i -> Fuse.proven_access Fuse.Heap i q place = Some a ->
  incl (access_value_uses a) (inst_uses i) /\ access_defs a = inst_temp_defs i.
Proof.
  intros Sub Access. destruct Sub as [d n r al o args origin Test| |d k t off x Int|w v0 v proof Int].
  { rewrite (test_consumer _ _ _ _ _ _ _ _ _ _ Test) in Access. discriminate. }
  2: destruct (integer_class _ _ Int) as [->| ->].
  all: cbn [Fuse.proven_access] in Access.
  all: destruct (name_eqb _ _) eqn:Same; [|discriminate]; injection Access as <-;
    split; try reflexivity.
  all: intros n Here; try contradiction.
  destruct v; try contradiction. destruct Here as [<-|[]]. now left.
Qed.

Lemma proof_only md f b q o args :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In (Let q A o args) (b_insts b) ->
  forall x, data_name f x -> ~ defined_by [Let q A o args] x.
Proof.
  intros Valid Fn Member Here x Data (i & [<-|[]] & [<-|[]]).
  assert (Typed : In (q,A) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Member|].
    apply in_or_app. right. apply in_flat_map. eexists. split; [exact Here|now left]. }
  discriminate (Data A Typed).
Qed.


Definition invisible_to_data f lead :=
  forall x, data_name f x -> ~ defined_by lead x.

Lemma scalar_data md f n :
  valid md = Some true -> In (IFunc f) md -> scalar f n -> data_name f n.
Proof.
  intros Valid Fn [Long|Short].
  - exact (typed_data _ _ _ _ Valid Fn Long eq_refl).
  - exact (typed_data _ _ _ _ Valid Fn Short eq_refl).
Qed.

Lemma group_maps md f p b pre lead i tail fi root addr cs idx :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> reachable_block f b ->
  b_insts b = pre ++ lead ++ i :: tail ->
  invisible_to_data f lead -> same_data i fi -> word_rule f p root addr cs fi ->
  maps_group f b pre (lead ++ [i]) (EPlain idx (PInst fi)).
Proof.
  intros Valid Fn Sub Member Reach Body Skip [Uses Defs] Rule. split.
  - intros n Use. destruct (read_origin _ _ _ _ _ _ _ Rule Use) as [->|[Scalar Payload]].
    + split.
      * exact (typed_data _ _ _ _ Valid Fn (pointer_def _ _ Sub) eq_refl).
      * left. left. destruct Sub as [[->|[x ->]] _]; now left.
    + pose proof (scalar_data _ _ _ Valid Fn Scalar) as Data.
      rewrite app_assoc in Body.
      apply (seen_earlier _ _ _ lead _); [|exact (Skip _ Data)].
      exact (before_instruction _ _ _ _ _ _ _ Valid Fn Member Reach Body (Uses n Payload) Data).
  - intros n Data (x & Here & Def). apply in_app_or in Here as [Early|[<-|[]]].
    + exfalso. apply (Skip n Data). now exists x.
    + cbn [einst_defs pinst_defs]. now rewrite Defs.
Qed.

(** ## Grouping at the point of selection

    We recover the group directly from a successful
    fusion step. It consists of the access alone
    or a check followed by its consumer. *)

Lemma reused_data p i single pr rest fi take :
  supported_inst p i -> Fuse.reusable i <> None ->
  Fuse.fused_step single pr i rest = Some (fi,take) -> same_data i fi /\ take = false.
Proof.
  intros Sub Reuse Step. unfold Fuse.fused_step in Step.
  destruct (Fuse.reusable i) as [[q off]|] eqn:Found; [|contradiction].
  assert (Plain : Fuse.fused_inst i rest = None).
  { destruct Sub as [d n r al o args origin Test| | |]; try discriminate Found; try reflexivity.
    - rewrite (test_reuse _ _ _ _ _ _ _ Test) in Found. discriminate.
    - now destruct k. }
  destruct (nm_find q (Fuse.by_q pr)) as [v|]; [|destruct (nm_find q single) as [v|]].
  3: rewrite Plain in Step; discriminate.
  all: destruct ((_ <=? off) && (off <=? _)); [|discriminate].
  all: destruct (Fuse.proven_access _ _ _ _) as [a|] eqn:Access; [|discriminate].
  all: injection Step as <- <-; split; [exact (access_data _ _ _ _ _ Sub Access)|reflexivity].
Qed.


Theorem selected_group md f p b x rest single pr fi take :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In x (b_insts b) -> Forall (supported_inst p) (x :: rest) ->
  Fuse.fused_step single pr (Fuse.prepared_check x) (Fuse.prepared_insts rest) = Some (fi,take) ->
  exists lead i, x :: rest = lead ++ i :: remaining take rest /\
    invisible_to_data f lead /\ same_data i fi.
Proof.
  intros Valid Fn Member Here Sub Step.
  inversion Sub as [|a tail Supported Tail]; subst a tail.
  destruct (Fuse.reusable (Fuse.prepared_check x)) eqn:Reuse.
  - destruct (prepared_cases x) as [Same|(d & a & hi & r & al & args & Eq & Kind)].
    2: rewrite Eq in Reuse; discriminate.
    rewrite Same in Step, Reuse.
    destruct (reused_data _ _ _ _ _ _ _ Supported ltac:(congruence) Step) as [Data ->].
    exists [],x. split; [reflexivity|]. split; [|exact Data]. intros n _ (i & [] & _).
  - destruct Supported as [q n r al o args origin Test|q| |]; try discriminate.
    destruct rest as [|i rest].
    { rewrite (test_without_consumer _ _ _ _ _ _ _ _ _ Test) in Step. discriminate. }
    rewrite (word_cons _ _ _ (Forall_inv Tail)), (fused_test _ _ _ _ _ _ _ _ _ _ _ Test) in Step.
    unfold test_result in Step.
    destruct (Fuse.proven_access _ _ _ _) as [a|] eqn:Access; [|discriminate].
    destruct (Fuse.emitted_check _ && _); [|discriminate]. injection Step as <- <-.
    exists [Let q A o args],i. split; [reflexivity|].
    split; [exact (proof_only _ _ _ _ _ _ Valid Fn Member Here)|].
    exact (access_data _ _ _ _ _ (Forall_inv Tail) Access).
    destruct k; discriminate Reuse.
Qed.

Lemma finished_suffix single ins pr acc code :
  Fuse.fused_insts single ins pr acc = Some code ->
  exists suffix, code = rev acc ++ suffix.
Proof.
  remember (List.length ins) as fuel. assert (Bound : (List.length ins <= fuel)%nat) by lia.
  clear Heqfuel. revert ins pr acc Bound.
  induction fuel as [|fuel IH]; intros [|x ins] pr acc Bound Run.
  all: try solve [injection Run as <-; exists []; unfold rev'; now rewrite <- rev_alt, app_nil_r].
  - cbn [List.length] in Bound. lia.
  - rewrite fused_cons in Run.
    destruct (Fuse.fused_step _ _ _ _) as [[head take]|]; [|discriminate].
    assert (Smaller : (List.length (remaining take ins) <= fuel)%nat).
    { destruct take, ins; cbn [List.length remaining tl] in *; lia. }
    destruct (IH _ _ _ Smaller Run) as (suffix & Eq).
    exists (head :: suffix). rewrite Eq. cbn [rev]. now rewrite <- app_assoc.
Qed.

Lemma fused_reads md f p b root addr out tm code pre ins single pr acc cs idx :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> reachable_block f b ->
  b_insts b = pre ++ ins -> Forall (supported_inst p) ins ->
  Fuse.fused_insts single (Fuse.prepared_insts ins) pr acc = Some (rev acc ++ code) ->
  word_rules f p root addr cs code out ->
  reads_preserved f b tm pre ins (select_words idx code).
Proof.
  intros Valid Fn Sub Member Reach. revert pre ins pr acc cs idx.
  induction code as [|fi rest IH]; intros pre [|x ins] pr acc cs idx Body All Run Rules.
  - apply no_reads.
  - rewrite (word_cons _ _ _ (Forall_inv All)), fused_cons in Run.
    destruct (Fuse.fused_step _ _ _ _) as [[head take]|]; [|discriminate].
    destruct (finished_suffix _ _ _ _ _ Run) as (suffix & Eq).
    cbn [rev] in Eq. rewrite <- app_assoc in Eq. apply app_inv_head in Eq. discriminate.
  - injection Run as Eq. unfold rev' in Eq. rewrite <- rev_alt in Eq.
    apply (f_equal (@List.length finst)) in Eq. rewrite length_app in Eq. cbn [List.length] in Eq. lia.
  - rewrite (word_cons _ _ _ (Forall_inv All)), fused_cons in Run.
    destruct (Fuse.fused_step _ _ _ _) as [[head take]|] eqn:Step; [|discriminate].

    destruct (finished_suffix _ _ _ _ _ Run) as (suffix & Eq).
    cbn [rev] in Eq. rewrite <- app_assoc in Eq. apply app_inv_head in Eq.
    injection Eq as <- <-.
    assert (Here : In x (b_insts b)) by (rewrite Body; apply in_or_app; right; now left).
    destruct (selected_group _ _ _ _ _ _ _ _ _ _ Valid Fn Member Here All Step)
      as (lead & i & Shape & Skip & Data).
    destruct Rules as [Rule Rules].
    rewrite Shape in Body.
    pose proof (group_maps _ _ _ _ _ _ _ _ _ _ _ _ idx Valid Fn Sub Member Reach
      Body Skip Data Rule) as Group.
    rewrite Shape. change (i :: remaining take ins) with ([i] ++ remaining take ins).
    rewrite app_assoc. cbn [select_words]. apply (more_reads _ _ _ _ _ _ _ _ Group).
    eapply (IH _ _ _ (fi :: acc) (after_word root addr cs fi) _); [| | |exact Rules].
    + rewrite Body. now rewrite <- !app_assoc.
    + pose proof (Forall_inv_tail All) as More. destruct take; [|exact More].
      destruct ins; [constructor|exact (Forall_inv_tail More)].
    + rewrite (word_tail _ _ _ (Forall_inv_tail All)) in Run. cbn [rev]. rewrite <- app_assoc. exact Run.
Qed.

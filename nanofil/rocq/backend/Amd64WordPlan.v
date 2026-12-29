(** We prove that every fused graph of word
    accesses has a frame and a plan. The proof
    obtains the fast and generic entries used
    here from the parameter and return types.
    It needs no assumption about frame slots or
    the result of liveness analysis. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds
  Amd64WordSelection Amd64EmitEdges Amd64EmitScope Amd64EmitReads Amd64EmitSupply
  RegsLiveTotal Amd64WordReads Amd64WordCompiler Amd64WordRecognize Amd64WordProduce
  Amd64StaticUsesLines Amd64EmitListing Amd64AuditInterface Amd64AuditSafety
  Order Fuse FrameSlots Amd64AllocatedDefs Amd64AllocatedFrame Amd64EmitRanges Amd64EmitStorage
  Amd64WordBudget Amd64WordAllocation Amd64EmitLimitUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma word_storage p f fs :
  supported_function p f -> Forall (word_frame_block f) fs -> storable (body_params f) fs.
Proof.
  intros Sub Blocks. rewrite (proj2 (proj2 (supported_convention _ _ Sub))).
  intros n k Here. rewrite <- (frame_values _ _ _ _ (proj1 Sub) Blocks) in Here.
  apply filter_In in Here as [_ Class]. now apply negb_true_iff in Class.
Qed.

Lemma lower_word_blocks sy payload reads r fs f :
  limits_absent f reads ->
  Forall (word_frame_block f) fs ->
  exists pbs, all_some (lower_block sy payload r Registers reads) fs = Some pbs.
Proof.
  intros Absent Blocks. apply collect_total. intros b Member.
  apply Forall_forall with (x := b) in Blocks; [|exact Member]. destruct Blocks as [_ Body].
  assert (Instructions : exists pis, all_some (lower_inst sy payload reads) (fb_insts b) = Some pis).
  { apply collect_total. intros i Here.
    apply Forall_forall with (x := i) in Body; [|exact Here].
    destruct Body as [(p & root & addr & cs & Rule) _].
    eexists. exact (proj1 (planned_action _ _ _ _ _ _ _ _ _ Absent Rule)). }
  destruct Instructions as [pis Built]. unfold lower_block. rewrite Built. eexists. reflexivity.
Qed.

Lemma word_signature p f :
  supported_function p f ->
  (exists sig, signature (fn_ret f) (map fst (fn_params f)) = Some sig) /\
  (exists obj, public_object f = Some obj).
Proof.
  intro Sub. pose proof (proj1 (proj2 (supported_convention _ _ Sub))) as Fixed.
  unfold public_object. rewrite Fixed. destruct (proj1 Sub) as (tail & Args & Kinds & _).
  destruct (parameter_digits _ Kinds) as (ds & Digits).
  rewrite Args. assert (Code : exists sig, signature (fn_ret f) (map fst ((P,p) :: tail)) = Some sig).
  { unfold signature, word_codes. destruct (proj1 (proj2 Sub)) as [->|[->| ->]].
    all: cbn [map fst class_digit ret_kinds all_some]; rewrite Digits; eexists; reflexivity. }
  split; [exact Code|]. destruct Code as (sig & Code). rewrite Code.
  destruct (Z.eqb sig never_signature), (proj1 (proj2 Sub)) as [->|[->| ->]]; eexists; reflexivity.
Qed.

Theorem fused_plan md f p sy fs :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  within_rounds (fn_blocks f) -> fused_blocks (fn_params f) (fn_blocks f) = Some fs ->
  exists pl, lower_function sy f = Some pl.
Proof.
  intros Valid Fn Sub Small Fused.
  pose proof (word_frame_blocks _ _ _ _ Valid Fn Sub Fused) as Blocks.
  destruct (validated_frame _ _ _ Registers Valid Fn Small Fused (no_sites _ _ Blocks)
    (word_storage _ _ _ Sub Blocks)) as (frame & Built).
  pose proof (fused_limits _ _ _ Valid Fn Fused) as Absent.
  destruct (lower_word_blocks sy (snd (fst frame)) (auxiliary_reads fs) (fn_ret f) _ _ Absent Blocks) as (pbs & Code).
  destruct (word_signature _ _ Sub) as [[sig Signature] [obj Public]].
  unfold lower_function. rewrite Fused, Signature, (word_protocol _ _ Sub), Public.
  cbn beta iota zeta. rewrite Built. cbn beta iota zeta. rewrite Code. eexists. reflexivity.
Qed.

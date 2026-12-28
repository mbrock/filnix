(** We prove that the fusion pass succeeds exactly
    when a validated word function satisfies the
    source encoding rules. We follow the validator
    one step at a time, consuming either one
    instruction or a check and its consumer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds
  Amd64WordSelection Amd64EmitEdges Amd64EmitScope Amd64EmitReads Amd64EmitSupply Amd64WordReads Amd64WordNames Amd64WordLocal Amd64WordEncoding.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition fuses f pr acc ins :=
  exists code, Fuse.fused_insts (single_table f) (Fuse.prepared_insts ins) pr acc = Some code.

Lemma fuse_group f p pr acc i rest pre' tail (ready later : Prop) :
  Forall (supported_inst p) (i :: rest) ->
  (possible f pr i rest <-> ready) ->
  advances f p pr i rest pre' tail ->
  (forall pr' acc', local_table p pre' pr' -> (fuses f pr' acc' tail <-> later)) ->
  (fuses f pr acc (i :: rest) <-> ready /\ later).
Proof.
  intros All First Next More. unfold fuses at 1. split.
  - intros (code & Built). rewrite (word_cons _ _ _ (Forall_inv All)), fused_cons in Built.
    fold (selects (single_table f) pr i rest) in Built.
    destruct (selects _ _ _ _) as [[fi take]|] eqn:Step; [|discriminate].
    destruct (Next fi take Step) as [Suffix Table].
    split; [apply First; now exists fi,take|].
    rewrite (word_tail _ _ _ (Forall_inv_tail All)), Suffix in Built. apply (proj1 (More _ (fi :: acc) Table)). now exists code.
  - intros [Good Tail]. apply First in Good as (fi & take & Step).
    destruct (Next _ _ Step) as [Suffix Table].
    destruct (proj2 (More _ (fi :: acc) Table) Tail) as (code & Done).
    exists code. rewrite (word_cons _ _ _ (Forall_inv All)), fused_cons. fold (selects (single_table f) pr i rest).
    now rewrite Step, (word_tail _ _ _ (Forall_inv_tail All)), Suffix.
Qed.

Theorem validated_suffix md f p b s out fuel pre ins live pr acc :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> b_insts b = pre ++ ins ->
  sourced f live -> local_table p pre pr ->
  checked_insts s fuel ins live = Some out ->
  (fuses f pr acc ins <-> fits_from f pre ins).
Proof.
  intros Valid Fn Sub Member. revert pre ins live pr acc.
  induction fuel as [|fuel IH]; intros pre [|i rest] live pr acc Body Sources Table Checked.
  all: try solve [discriminate Checked].
  all: try solve [split; [intros _; exact I|intros _; eexists; reflexivity]].
  cbn [checked_insts] in Checked.
  destruct (checked_inst_rest _ _ _ _) as [[tail after]|] eqn:Step; [|discriminate].
  assert (At : In i (b_insts b)) by (rewrite Body; apply in_or_app; right; now left).
  assert (All : Forall (supported_inst p) (i :: rest)).
  { rewrite Forall_forall. intros x Here. apply (supported_member _ _ _ _ Sub Member).
    rewrite Body. apply in_or_app. now right. }
  pose proof (source_step _ _ _ _ _ _ _ _ Member At Sources Step) as Fresh.
  destruct (Validate.raw_access i) as [[[[q x] off] need]|] eqn:Raw.
  - destruct (proof_exists _ _ _ _ _ _ _ _ _ _ _ _ Sub Sources Step Raw) as [-> Origin].
    destruct (raw_step _ _ _ _ _ _ _ _ _ _ _ _ Valid Fn Sub Member Body Table Raw Origin)
      as [First Next].
    apply (fuse_group _ _ _ _ _ _ _ _ _ _ All First Next).
    intros pr' acc' Updated. refine (IH _ _ _ _ _ _ Fresh Updated Checked).
    rewrite Body, <- app_assoc. reflexivity.
  - destruct (Forall_inv All) as [q n r al o args origin Test|q| | |d k o vs Op]; try discriminate.
    2: { rewrite (plain_checked _ _ _ _ _ _ _ _ Op) in Step. injection Step as <- <-.
         assert (Part : incl pre (b_insts b)) by (rewrite Body; apply incl_appl, incl_refl).
         destruct (plain_encoding f pre _ d _ _ _ rest Op) as (Access & Fits & Update).
         pose proof (lookup_table _ _ _ _ _ _ _ Valid Fn Sub Member Part At Table Access) as Before.
         cbn [fits_from]. eapply fuse_group; [exact All| | |].
         - split; [intros _; exact Fits|]. intros _. eexists. exists false. apply (plain_step _ _ _ _ _ _ _ _ Op).
         - intros fi take Selected. unfold selects in Selected.
           rewrite (plain_step _ _ _ _ _ _ _ _ Op) in Selected. injection Selected as <- <-.
           split; [reflexivity|]. rewrite Update.
           apply (finish_access _ _ _ _ _ _ _ _ Valid Fn Sub Member Part At Before Access).
           split; [intros x H; contradiction|reflexivity].
         - intros pr' acc' Updated. refine (IH _ _ _ _ _ _ Fresh Updated Checked).
           rewrite Body, <- app_assoc. reflexivity. }
    pose proof (validated_test _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (validated_inst _ _ _ _ Valid Fn Member At) Test Step) as CheckedPair.
    destruct rest as [|j rest]; [discriminate CheckedPair|].
    cbn [checked_inst_rest negb] in CheckedPair.
    destruct (proof_use _ _ _ _ _ _) eqn:Use; [|discriminate].
    injection CheckedPair as <- <-.
    destruct (pair_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Fn Sub Member Body Test Table Use)
      as [First Next].
    cbn [fits_from]. rewrite <- and_assoc.
    apply (fuse_group _ _ _ _ _ _ _ _ _ _ All First Next).
    intros pr' acc' Updated. refine (IH _ _ _ _ _ _ Fresh Updated Checked).
    rewrite Body, <- !app_assoc. reflexivity.
Qed.


Lemma validated_fusion md f p b :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) ->
  (fuses f Fuse.proofs_empty [] (b_insts b) <-> fits_from f [] (b_insts b)).
Proof.
  intros Valid Fn Sub Member.
  pose proof (proj2 (validated_entries _ _ _ Valid Fn Sub)) as Blocks.
  apply Forall_forall with (x := b) in Blocks; [|exact Member].
  destruct Blocks as (Sources & out & [fuel Pass] & _).
  exact (validated_suffix _ _ _ _ _ _ _ [] _ _ _ [] Valid Fn Sub Member eq_refl
    Sources (start_local p) Pass).
Qed.

(** ## Fusing the function

    The successful fusion of one block is independent
    of the order of the other blocks once the single
    definitions are known. The validator supplies
    the live facts at each block entry. *)

Lemma all_produced {A B} (step : A -> option B) xs :
  (exists ys, all_some step xs = Some ys) <-> forall x, In x xs -> exists y, step x = Some y.
Proof.
  induction xs as [|x xs IH].
  - split; [intros _ y []|intros _; now exists []].
  - cbn [all_some]. split.
    + intros [ys All]. destruct (step x) as [y|] eqn:Here; [|discriminate].
      destruct (all_some step xs) as [tail|]; [|discriminate].
      intros a [<-|Member]; [now exists y|]. apply IH; [now exists tail|exact Member].
    + intro All. destruct (All _ (or_introl eq_refl)) as (y & Here).
      destruct (proj2 IH (fun a H => All a (or_intror H))) as (tail & More).
      rewrite Here, More. now exists (y :: tail).
Qed.

Theorem word_fusion_iff md f p :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  ((exists fs, Fuse.fused_blocks (fn_params f) (fn_blocks f) = Some fs) <->
    fits_instructions f).
Proof.
  intros Valid Fn Sub.
  unfold Fuse.fused_blocks. fold (single_table f).
  rewrite all_produced.
  unfold fits_instructions. rewrite Forall_forall. split; intros All b Member.
  - destruct (All _ (in_map Fuse.prepared_block _ _ Member)) as (fb & Done).
    apply (validated_fusion _ _ _ _ Valid Fn Sub Member).
    cbn [Fuse.prepared_block b_insts] in Done.
    destruct (Fuse.fused_insts _ _ _ _) as [code|] eqn:Fused; [now exists code|discriminate].
  - apply in_map_iff in Member as (orig & <- & Member).
    destruct (proj2 (validated_fusion _ _ _ _ Valid Fn Sub Member) (All _ Member)) as [code Run].
    cbn [Fuse.prepared_block b_insts].
    rewrite Run. eexists. reflexivity.
Qed.

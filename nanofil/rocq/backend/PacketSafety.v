(** We check each memory access on every execution of the two files.
    Both files use the same view, so this example does not test a change
    of names on return. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketReplay PacketInputs PacketHeld PacketSurvive PacketDelivery PacketIR Amd64NativeHeap.
From Backend Require SelectRetained SelectGenericSend SelectFramed OpenIR LinkedRows.
From Backend Require Import PacketAccounts PacketPost.
From Backend Require Import PacketMode PacketReceive ImageGetter.
From Backend Require Import PacketGetter.
From Backend Require Import PacketExplain PacketTrace.
From Backend Require Import PacketProgress PacketPermission.
From Stdlib Require Import Relations.
Lemma ir_allowed d pc s rest j D c : describes d pc s rest j D c ->
  exists ir, ir_reaches E (env (pair j)) c ir /\ allowance (adapter_phase d) s c ir.
Proof.
  assert (Start : exists ir, ir_reaches E (env A) first ir /\ allowance false s first ir).
  { eexists. split; [eexists; exists (-1); split; [reflexivity|apply rt_refl]|]. repeat split; discriminate. }
  destruct d.
  - intros (_ & -> & _ & ->). exact Start.
  - intros (-> & -> & _). exact Start.
  - intros (-> & hs & m0 & f & _ & _ & -> & Empty & _). exists (snap m0). split.
    + exists fr,(-1). split; [reflexivity|now apply snapshot].
    + split; [apply sp_push|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. intro. now exists m0.
Qed.
Theorem pair_safe : safe_execution pair locate units relocate (ImageViews.constant shared) lookup src first.
Proof.
  intros log i pc s Run file. unfold file. destruct (walk _ _ _ _ Run) as (fuel & n & hs & d & Tail & Hist & J).
  cbn [cert] in Tail. split.
  - intros op suf args At. rewrite At in Tail. destruct Tail as [Test _]. unfold check in Test. destruct (file_decode _ _); [eexists; reflexivity|discriminate].
  - split.
    + intros op suf args At h. rewrite At in Tail. specialize (proj2 Tail h) as More. destruct (step _ _ _ _ _ _ _ _) as [[a v]|]; [now exists a,v|contradiction].
    + split; [exact (proj1 (proj2 J))|]. intros rest j D c Why. pose proof (proj2 (proj2 J) _ _ _ _ Why) as Shape. split.
      * intros op suf args h x v At Step. rewrite At in Tail. specialize (proj2 Tail h) as More. rewrite Step in More.
        destruct More as [-> ->]. split; [exact (proj1 Shape)|reflexivity].
      * split.
        -- intros op suf args h a t v At Step. rewrite At in Tail. specialize (proj2 Tail h) as More. rewrite Step in More.
           destruct More as (-> & Place & _). assert (Next : execute_n (S n) (h::hs) = (src,t,v)) by (cbn [execute_n tl hd]; rewrite Hist,At; cbn [hd]; now rewrite Step).
           destruct (returning n _ _ _ _ _ _ _ _ _ _ J At Step Place Next _ _ _ _ Why) as (f & -> & (Own & Pc & _) & Ok).
           exists f,[]. exact (conj eq_refl (conj (eq_sym Own) (conj (eq_sym Pc) Ok))).
        -- destruct (ir_allowed _ _ _ _ _ _ _ Shape) as (ir & Reach & Allow). exists ir. split; [exact Reach|].
           intros [x z need] (op & suf & args & effect & At & Decode & Attempt). rewrite At in Tail. destruct Tail as [Test _]. unfold check in Test. rewrite Decode in Test.
           exact (allowed _ _ _ _ _ _ _ _ Allow (audited _ _ _ _ _ _ _ Test Attempt)).
Qed.

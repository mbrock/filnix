(** Even a function that ignores its extra arguments can change memory.
    Opening a cursor copies the arguments to the heap. We follow that
    allocation through the return to the caller. *)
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
From Backend Require OpenIR LinkedRows.
From Stdlib Require Import Relations.
Definition fr : Semantics.frame.
Proof. let z := eval vm_compute in (call_frame leaf xs) in lazymatch z with Some ?x => exact x end. Defined.
Definition begin := mkConfig fr [] m (-1).
Definition after b := match Semantics.step leaf_env begin with Fresh _ k => k b | _ => begin end.
Definition proceed ir := match Semantics.step leaf_env ir with Semantics.Next d => d | _ => ir end.
Definition finish := proceed (proceed (after 16)).
Lemma grant : fresh m (heap_req 16 72) 16.
Proof. split; [vm_compute; easy|]. split; [reflexivity|]. split; [vm_compute; easy|intros b r Bad; discriminate]. Qed.
Lemma steps eff : OpenIR.open_reachable eff leaf_env begin finish.
Proof.
  eapply rt_trans with (y:=after 16).
  - apply rt_step,OpenIR.open_core. exact (step_fresh leaf_env begin (heap_req 16 72) after 16 eq_refl grant).
  - eapply rt_trans with (y:=proceed (after 16)); apply rt_step,OpenIR.open_core,step_next; reflexivity.
Qed.
Lemma stopped : final leaf_env finish RetVoid.
Proof. reflexivity. Qed.
Lemma fit : objects_fit (m_regions t).
Proof. intros b r Found. destruct (only _ _ Found) as [-> ->]. vm_compute; easy. Qed.
Lemma environments : LinkedRows.environments lookup.
Proof.
  intros ge n dst0 f. unfold lookup. destruct (name_eqb _ _); [|discriminate]. intros [= <- <-]. split; [reflexivity|].
  exact (proj2 (environment_base _ _ _ (proj2 (proj2 (proj2 (build dst)))))).
Qed.
Lemma accepted : LinkedIR.accepted E (env A) site xs m RetVoid t.
Proof.
  assert (Effect : E (env A) site xs m RetVoid t).
  { exists 1%nat. split; [reflexivity|]. split; [reflexivity|].
    exists (repeat null 4),None,fr,(-1),finish,RetVoid. split; [reflexivity|].
    split; [reflexivity|]. split; [lia|]. split; [apply steps|]. split; [reflexivity|]. split; [exact stopped|]. now split. }
  split; [exact Effect|]. intros _. eapply LinkedRows.E_link_boundary; [exact environments|exact Effect|exact (initial_bytes _ _ _ first_ready)|exact (proj2 (initial_regions _ _ _ first_ready))|exact fit|now exists []].
Qed.

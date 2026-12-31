(** The function returns no value, but it leaves a copy of the arguments
    on the heap. We check that the compiled code and the IR agree on
    the contents of that copy. *)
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
From Backend Require Import PacketResident PacketSeed.
From Stdlib Require Import Relations.
Definition snap m0 := match Semantics.step leaf_env (mkConfig fr [] m0 (-1)) with Fresh _ k => k 16 | _ => begin end.
Definition final0 m0 := proceed (proceed (snap m0)).
Definition post m0 := snapshot_values xs 16 (allocated m0 (heap_req 16 72) 16).
Lemma snapshot eff m0 : m_regions m0 = [] -> OpenIR.open_reachable eff leaf_env (mkConfig fr [] m0 (-1)) (snap m0).
Proof.
  intros Empty. apply rt_step,OpenIR.open_core.
  set (later := fun b => match Semantics.step leaf_env (mkConfig fr [] m0 (-1)) with Fresh _ k => k b | _ => begin end).
  eapply step_fresh with (q:=heap_req 16 72) (k:=later) (base:=16); [reflexivity|].
  split; [vm_compute; easy|]. split; [reflexivity|]. split; [vm_compute;easy|].
  intros b r0 Bad. change (object_region b (m_regions m0) = Some r0) in Bad. rewrite Empty in Bad; discriminate.
Qed.
Lemma ir0 eff m0 : m_regions m0 = [] -> OpenIR.open_reachable eff leaf_env (mkConfig fr [] m0 (-1)) (final0 m0) /\
  c_callers (final0 m0) = [] /\ final leaf_env (final0 m0) RetVoid /\
  invalidate_locals (fr_locals (c_frame (final0 m0))) (c_mem (final0 m0)) = Some (post m0).
Proof.
  destruct m0 as [mem rs aux atom]. cbn [m_regions]. intros ->. split; [|repeat split].
  eapply rt_trans; [apply snapshot; reflexivity|]. eapply rt_trans with (y:=proceed (snap (mkMem mem [] aux atom))); apply rt_step,OpenIR.open_core,step_next; reflexivity.
Qed.
Lemma accept site0 m0 : m_regions m0 = [] -> LocatedMemory.canonical_memory m0 -> site_name site0 = name -> site_result site0 = CVoid ->
   site_args site0 = args ->
   LinkedIR.accepted E (env A) site0 xs m0 RetVoid (post m0).
Proof.
  intros Empty Can N R Args. assert (Effect : E (env A) site0 xs m0 RetVoid (post m0)).
  { exists 1%nat. cbn [LinkedIR.E_n_roots]. unfold LinkedIR.extend_roots. rewrite N. split; [reflexivity|]. split; [reflexivity|].
    exists (repeat null 4),None,fr,(-1),(final0 m0),RetVoid. rewrite R,Args. split; [reflexivity|].
    split; [reflexivity|]. split; [lia|].
    destruct (ir0 (LinkedIR.E_n lookup 0) _ Empty) as (Path & C & Stop & Freed). repeat split; assumption. }
  split; [exact Effect|]. intros _. eapply LinkedRows.E_link_boundary; [exact environments|exact Effect|exact Can| | |rewrite R; now exists []].
  - rewrite Empty. intros b r0 Bad. discriminate.
  - destruct m0 as [mem rs aux atom]. cbn [m_regions] in Empty. subst rs. exact fit.
Qed.
Lemma post_blank m0 : m_regions m0 = [] -> blank (post m0).
Proof. intro Empty. apply blank_snap; [do 9 (constructor; [now right|]); constructor|now apply blank_alloc]. Qed.
Lemma post_heap m0 ks : m_regions m0 = [] -> heap_on K0 (post m0) ro0 arr0 (answer ks).
Proof.
  intro Empty. assert (Low : low_check (answer ks) = true) by (vm_compute; reflexivity).
  apply blank_heap; [apply PlainHandles.plain_authorized|apply post_blank; assumption|intros x X; reflexivity| | |reflexivity|reflexivity].
  - intros x X. apply low_bytes; [exact Low|lia].
  - intros x X. rewrite (low_bytes _ Low x ltac:(lia)). rewrite <- (inside input x) by lia. apply cleared; exact X.
Qed.

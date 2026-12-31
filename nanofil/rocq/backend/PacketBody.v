(** The private body starts with four named pointers and a pointer to
    the saved arguments. We check those inputs against the state that the
    emitted adapter reaches. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectFootprint Amd64Published Amd64NativeHeap SelectLocalSpace Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64StaticUsesLines
  Amd64AuditCompiler Amd64Compiled Gimso Located LocatedAllocation SelectTerms SelectRep
  SelectStack SelectHeap SelectRuntime SelectContext SelectFramedSafety SelectIndirectLink SelectImport
  SelectCall SelectDriver SelectReturn SelectAdapterFrame SelectReservation.
From Backend Require SelectPacket SelectNamedTarget SelectVariadicDepth SelectSnapshotLayout
  SelectFramed SelectInv SelectRetained SelectFileExit SelectHomes SelectInstall SelectSuspended
  SelectSnapshotLines Amd64LoopGuard LocatedTyped SelectGenericSend SelectFunctionGet
  SelectSnapshotPacket SelectVariadicStep.
Import ListNotations Semantics.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectCrossEdge PacketImage PacketFixture PacketHeap PacketStates PacketTrace PacketIR PacketFirst PacketBodyCut.
From Backend Require OpenLocated SelectMap SelectForwardWindow.
From Stdlib Require Import Relations.
From Backend Require Import PacketSeed PacketScan PacketHeld PacketSurvive PacketFrame PacketResident PacketEnter.
Local Opaque body_state.
Lemma body_enter : body_start B child W E 5 body_state.
Proof.
  eexists. exists item0. eexists. exists [],st,(-1),16,108%nat,image0.
  split; [vm_compute; reflexivity|]. split; [vm_compute; left; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  split; [lia|]. split; [reflexivity|]. split; [discriminate|]. split; [intro; split; [exact PacketIR.grant|vm_compute; easy]|].
  split; [exact at_enter|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [exact loaded0|].
  split; [do 5 (constructor; [reflexivity|]); constructor|]. split; [exact packet0|]. split; [exact PacketFrame.borrowed|].
  split; [intros i I; pose proof (indices i I); lia|]. split; [exact resident|]. split; [exact PacketFrame.linked|].
  split; [intros x X; exact (proj1 (proj2 ok_body) x)|].
  split; [exact resumes|]. vm_compute; easy.
Qed.

(** The adapter calls the private body without creating another IR frame.
    We check the saved words that let the body return through the adapter. *)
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
From Backend Require Import PacketSeed PacketScan PacketHeld PacketSurvive.
Lemma saved : private_frame start body_state (PacketRoot.drop leaf).
Proof.
  split; [vm_compute; easy|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; easy|]. do 4 (split; [vm_compute; reflexivity|]).
  split; [intros h [<-|[<-|[<-|[]]]]; vm_compute; reflexivity|vm_compute; easy].
Qed.
Lemma resumes : resume_at (SelectCrossEdge.addr B) child body_state 108.
Proof.
  split; [reflexivity|]. split; [exact saved|]. split; [vm_compute; reflexivity|]. split; [vm_compute; lia|].
  eexists. split; [vm_compute; reflexivity|]. intros j l. do 11 (destruct j; [intro H; exact H|]). destruct j; discriminate.
Qed.
Lemma indices i : In (LocStack i) (inputs body) -> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5.
Proof. intros [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]; try discriminate; injection H as <-; tauto. Qed.
Lemma borrowed : SelectStack.borrowed child inner.
Proof. right. intros i I. destruct (indices i I) as [->|[->|[->|[->|[->| ->]]]]]; vm_compute; easy. Qed.
Lemma linked : SelectInv.callers_linked W start body_state body_state.
Proof.
  assert (Top : top_link body_state body_state = 132376) by (vm_compute; reflexivity).
  assert (Sp : stack body_state = 131976) by (vm_compute; reflexivity).
  assert (Tls : tls body_state = 128) by (vm_compute; reflexivity).
  unfold SelectInv.callers_linked. cbn zeta. rewrite Top. change (132376+8) with 132384.
  destruct ok_body as (Fix & Map & Z & O & Root). rewrite O. intros a o Path.
  destruct (only_frame _ _ _ ok_body Path) as [-> ->]. rewrite Sp,Tls.
  split; [lia|]. split; [right; lia|]. split; [|split; [right|contradiction]].
  - exists (Some ("sender","c")). rewrite (proj2 (PacketRuntime.read_fixed body_state 12672 Fix ltac:(lia) ltac:(lia))). now left.
  - unfold linked_frame,saved_origin. rewrite top_start. change (frame_chain start 132376 (word_at start 132384) 132376 12672).
    rewrite (proj1 (proj2 (proj2 (proj2 frame_start)))). constructor. discriminate.
Qed.

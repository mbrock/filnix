(** The function needs to find the copy of its arguments. We check
    where the compiler put the pointer to that copy before the first
    block runs. *)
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
From Nanofil Require Import Maps Evidence Single.
From Backend Require Import PacketSeed.
Local Opaque body_state.
Lemma first_load : loaded pm (fr_env fr) st.
Proof.
  intros n k x I H. apply loaded0; [exact I|].
  change (Term.lookup n (put va_snapshot (SelectVariadicStep.hidden m xs 16) (fr_env fr)) = Some x).
  rewrite Single.lookup_put_ne; [exact H|]. intro Bad. subst n. discriminate H.
Qed.
Lemma at_enter : OpenLocated.open_reached E other leaf_env child entered.
Proof.
  exists (-1),begin,(mkLConfig (Located.placed fr st) [] m (-1)). split; [lia|].
  split; [exists fr,st; split; [reflexivity|split; [exact first_load|now split]]|].
  apply rt_step,OpenLocated.located_core.
  set (e0 := view pm st).
  set (next := fun a => mkConfig (Semantics.mkFrame leaf (put va_snapshot (SelectVariadicStep.hidden m xs a) e0) [] None
    (Enter (TAtom "entry") None)) [] (SelectVariadicStep.promoted m xs a) (-1)).
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st) (c':=next 16);
    [apply loses_same| |reflexivity|apply loses_same| |apply loses_same].
  - eapply step_fresh with (q:=heap_req 16 72) (base:=16) (k:=next); [reflexivity|exact PacketIR.grant].
  - change (writes pm [va_snapshot] e0 (put va_snapshot (SelectVariadicStep.hidden m xs 16) e0) st st).
    split; [|reflexivity]. intros n k Temp Changed.
    destruct (name_eqb n va_snapshot) eqn:Eq.
    + apply term_eqb_eq in Eq. subst n. rewrite Evidence.lookup_put_same. apply loaded0; [exact Temp|reflexivity].
    + assert (Ne : n <> va_snapshot) by (intro Bad; subst n; discriminate Eq).
      rewrite Single.lookup_put_ne in Changed by exact Ne. destruct Changed as [[Bad|[]]|Bad]; congruence.
Qed.

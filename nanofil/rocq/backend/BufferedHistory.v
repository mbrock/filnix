(** An ordinary caller and a converted caller start from different
    [[frame]]s. Both need the same live names and region bounds when
    a child returns. Each caller extends its own execution from there. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  LocatedLive LocatedNeed Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv
  SelectRetained SelectFramed SelectProjection OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult.
From Backend Require SelectRuntime SelectForwardWindow.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectImportRoots LocatedCuts LocatedCoverage LocatedSlots LocatedSharedCaps SelectLiveness.
From Backend Require RootSaved ProviderRoot PacketRoot.
From Backend Require RootRecovery.

(** A return extends the caller's execution, whether it started with
    ordinary arguments or a variadic packet. Both executions supply
    the same live names and the same facts about the region table. *)
Record history md ge l (after : lconfig -> Prop) : Prop := {
  source : exists state, invariant needed (layout_of md) md state l /\ tracked md state;
  regions : regions_ok (lc_mem l);
  extend : forall next, open_lstep LinkedIR.E_boundary ge (layout_of md) l next ->
    Identity.persists (lc_mem l) (lc_mem next) -> regions_ok (lc_mem next) -> after next
}.

Lemma ordinary md ge c l : program_ok md ge -> In (IFunc (call_function c)) md ->
  open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  history md ge l (fun next => open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next).
Proof.
  intros (V & Plain & Reads & Env) M Reach Replay.
  destruct (RootRecovery.open_reached_live _ _ _ _ _ V Plain Reads Env M Reach) as (state & Inv & Trace & _).
  constructor; [now exists state|exact (conj (proj1 Replay) (proj1 (proj2 Replay)))|].
  intros next Step Keep [Fit Empty]. split.
  - destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first.
    split; [exact Neg|]. split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]].
  - exact (open_replay_member _ _ _ _ _ _ V Plain Reads Env M Replay Step Keep Fit Empty).
Qed.

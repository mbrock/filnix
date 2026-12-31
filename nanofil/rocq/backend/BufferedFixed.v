(** A return either finishes the public call or restores a suspended
    caller. The caller’s saved destination determines how the machine
    delivers the result, even when an adapter changes its type. *)
From Backend Require BufferedEndLocals BufferedBothExit BufferedPlainExit BufferedPairExit BufferedNested BufferedResume.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectTrack SelectRouting SelectImportLane SelectHomes.
From Backend Require SelectMapLocal SelectAuxRow SelectRetained SelectRuntime SelectThunkFinish SelectNumericReturn SelectPointerLane SelectResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectFamilies SelectLiveness.
From Backend Require RootOuter RootReturn RootEndLocals RootSaved RootCarry RootScan RootResume RootNested
  RootBothExit RootPlainExit RootPairExit RootDelivery PacketRoot AdapterCases BufferEntry ProviderDelivery ImageOrigin.
From Backend Require BufferedOuter BufferedDispatch FixedActivation.
Section Dispatch.
Context {how : BufferedOrigin.binding}.
Context (E0 : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let lo := layout_of md.
Theorem handle c root x l pc u : FixedActivation.fixed_buffer c = true ->
  force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> SelectRuntime.origin_links w rt ->
  site os md x l pc -> item_start os md pc -> BufferedInvoke.indexed (how:=how) w md os a ge root E0 route c l pc u ->
  fam_return x = true -> stays_on route (emitted x) ->
  run_by route (OutsideStep:=E0) BufferEntry.owned (BufferedBase.result E0 w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E0 ge route c) c false l pc u.
Proof.
  intros Fixed Built Unique Origins Site Start Indexed Family Stay.
  destruct (lc_callers l) eqn:Parents.
  - destruct Indexed as (Now & Actual & Account).
    exact (BufferedOuter.bottom E0 w md os rt a route ge _ c root x l pc u how _ Fixed Built Site Parents Family Stay Now Actual Account).
  - assert (Test : BufferedOrigin.buffered c = true).
    { unfold FixedActivation.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [T _].
      unfold BufferedOrigin.buffered. now rewrite T,orb_true_r. }
    exact (BufferedDispatch.handle (how:=how) E0 w md os a ge route c root x l pc u ltac:(congruence) Test Built Unique Origins Site Start Indexed Family Stay).
Qed.
End Dispatch.

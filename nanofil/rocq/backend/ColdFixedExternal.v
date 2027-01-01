(** Every external item in an ordinary function body runs to the next
    cut under the image contracts. We use the checked route to choose
    the call rule, then return control to the fixed entry driver. *)
From Backend Require FixedExternal ColdCrossing JointReceipt JointPacketReceipt.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Abi Amd64AuditInterface Amd64AuditWorld SelectPacket SelectImportPacket
  ImageViews ImageRedirectCall ImageRedirectSetup ImageRoutes ImageBinding.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
From Backend Require SelectTyped SelectRuntime SelectScope SelectFileExit SelectCall SelectPollPath SelectLibrarySpan
  SelectImport SelectOutsideForm SelectStubGetter SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge
  FunctionImage ImagePolicy ImageLibraryLines ImageSelection LinkedIR SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageRedirect OpenLocated SelectTrack.
From Backend Require SelectCrossProtect LinkedRows InitialCaps Marked FileCuts.
From Backend Require Lift ReturnCut Dispatch ExitHistory PacketRoot DirectFrame DirectMachine.
From Backend Require DirectCall DirectPolicy ImageLocalBindings SelectLifetime SelectReserved.
From Backend Require DirectGetter.
From Backend Require LibraryOffer LibraryReceipt LibrarySegment LibraryTransmit SelectProjection
  LibraryBuffer LibraryPacket SelectLibrary.
From Backend Require JointInvariant JointFamilies JointPolicy NextChoice DirectManifest Joint BufferedOrigin PacketManifest.
From Backend Require BufferedEvent.
From Backend Require OutsideCases JointItems PacketChoice.
From Backend Require ColdReply ColdRows ColdRequest Frozen ImageEnvironment.
From Backend Require SendCut DirectChild PacketStep PushPlan.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable plain : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Free : JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Redirect : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks.

Let named := SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Let supply := Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first.
Definition replies := forall i D c, JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  forall x, In x (items (program (files i))) -> forall kind, (kind = Joint.thunk \/ kind = Joint.redirect) ->
  Joint.choose_route raw units V providers locate relocate library marks i x = kind ->
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary kind x.
Theorem external (Named : named) (Supply : supply) (Reply : replies) :
  ColdRows.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks start first T data hs storage frames gs Linked Services.
Proof.
  refine (FixedExternal.external_with (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks start first loader
    (ColdCrossing.actual (extra:=extra) raw locate relocate V providers) Linked Services Free (fun _ _ _ _ _ _ H => H eq_refl)
    (JointReceipt.framed_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first)
    (JointPacketReceipt.framed_with (extra:=extra) (loader:=loader) raw locate units relocate V providers library provide marks start first (proj1 Named)
      (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Named))))))))) Pop Redirect Named Supply _).
  intros i D c Entry x Member kind Kind Route _. exact (Reply i D c Entry x Member kind Kind Route).
Qed.
End Image.
End PrivateRoots.

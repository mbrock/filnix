(** Every external item in an ordinary function body runs to the next
    cut under the image contracts. We use the checked route to choose
    the call rule, then return control to the fixed entry driver. *)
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
From Backend Require OutsideCases FastRow JointItems PacketChoice.
From Backend Require FixedFree RuntimePath NamedRoutes Fixed JointFixed.
From Backend Require SendCut JointSend PortableChildren PushPlan.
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
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := LinkedIR.E_link_roots extra L.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Gates : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first.
Hypothesis Free : JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks.
Hypothesis Direct : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Packet : JointFamilies.PReturn (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Offer : JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Redirect : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks.
Let named := SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Let supply := Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.
Let getters evidence := forall i D, JointSend.getters (extra:=extra) (arms:=arms) raw units V providers locate relocate i D start first Linked Services evidence.
Let outside evidence := Fixed.external_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks start first Linked Services evidence.

(** The selected instruction determines which child can start. The
    caller's physical frame supplies the ordinary binding in both cases. *)
Lemma external_by evidence (Named : named) (Supply : supply)
    (Exit : SendCut.ordinary (extra:=extra) raw V providers evidence) (Visit : getters evidence) : outside evidence.
Proof.
  pose proof Named as (Good & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FreeOp).
  intros i D c os A md ge w Entry Ready Built a m Eq Policy x l pc u Site Cut Prefix State Out.
  pose proof (BufferedEvent.fixed _ _ _ Ready) as Plain.
  unfold BufferedOrigin.buffered in Plain. apply orb_false_iff in Plain as [_ Plain].
  destruct (PortableChildren.ordinary (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Named i D c
    ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Plain)) as [Fast Slow].
  pose proof Entry as (Called & _ & Source & Honest & _ & _ & Frame & _).
  pose proof (proj2 (proj2 (Supply i D c _ Called Frame (proj1 Source))) x (proj1 Site)) as Grant.
  apply (OutsideCases.split_route raw units V providers locate relocate library marks i os x _ Out).
  - intros Resume Route Ok. destruct (Free i D c _ x Route Grant) as [Away Links].
    exact (FixedFree.row_by (extra:=extra) files locate units relocate V L i D c (Good i) Linked Honest Ready os a m Built Eq
      (f_equal SelectRun.leaves Policy) x l pc u Ok Resume (conj Away (conj (FreeOp i) Links)) Site Cut Prefix State).
  - intros n r k d args j Resume Test Req Way Route Own Obj Edge.
    refine (NamedRoutes.row (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services Named evidence Exit Packet Offer Pop Redirect i D c (Visit i D) Slow Entry Ready os a m Built Eq Policy x l pc u Test Resume _ Site Cut Prefix State).
    exists n,(SigNever r k),d,args. split; [exact Req|]. left. split; [exact Route|now exists j].
  - intros n sig d args Resume Test Req Cases.
    assert (Full : PacketChoice.packet_request x = Some (n,SigNumber sig,d,args)).
    { rewrite PacketChoice.numeric in Req. destruct (PacketChoice.packet_request x) as [[[[name [|]] dst] ys]|]; inversion Req; reflexivity. }
    pose proof (NamedRoutes.row (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services Named evidence Exit Packet Offer Pop Redirect i D c (Visit i D) Slow Entry Ready os a m Built Eq Policy x l pc u (JointItems.extended md x (proj1 Site) Test) Resume) as Other.
    destruct Cases as [[Way [Route [j [Own _]]]]|[[Way [Route [Own Run]]]|[[Way [Route [Own Run]]]|[Way [_ Extra]]]]].
    + destruct (SelectRuntime.fast_object (ImageViews.shared_world V) n) as [pair|] eqn:Obj.
      * refine (FastRow.row (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services Named evidence Exit Direct Pop i D c Fast Entry Ready os a m Built Eq Policy x l pc u Test Resume Route _ Site Cut Prefix State).
        exists n,sig,d,args,j,pair. auto.
      * refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. left. split; [exact Route|now exists j].
    + refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. right. exists sig. split; [reflexivity|left].
      exact (RuntimePath.local_path (extra:=extra) raw locate units relocate V providers library marks i D c x n sig d args Ready Req Own Route Grant (or_introl (conj Way Run))).
    + refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. right. exists sig. split; [reflexivity|left].
      exact (RuntimePath.local_path (extra:=extra) raw locate units relocate V providers library marks i D c x n sig d args Ready Req Own Route Grant (or_intror (conj Way Run))).
    + refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. right. exists sig. split; [reflexivity|right]. auto.
Qed.
Lemma external : Fixed.External (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks start first Linked Services.
Proof.
  pose proof Gates as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Supply & _).
  exact (external_by (PushPlan.actual (extra:=extra) raw V providers)
    (SendCut.named_before raw V providers locate units relocate library provide marks start first
      (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ Gates)) Supply
    (fun _ _ _ _ _ _ proof => proof) (fun _ _ _ _ _ _ _ ask => ask)).
Qed.
Theorem driver : Rows.fixed (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services (JointFamilies.dyn arms) -> JointFixed.Driver (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services.
Proof. intro Dynamic. exact (Fixed.fixed (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services Gates Dynamic Offer external). Qed.
End Image.
End PrivateRoots.

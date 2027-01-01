(** Every external item in an ordinary function body runs to the next
    cut under the image contracts. We use the checked route to choose
    the call rule, then return control to the fixed entry driver. *)
From Backend Require FixedPolicy JointReceipt JointPacketReceipt Fixed JointFixed JointSend Rows.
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
From Backend Require FixedFree RuntimePath NamedRoutes ColdReply ColdRequest Frozen ImageEnvironment.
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
Variable loader : option ColdRequest.snapshot.
Variable evidence : @SendCut.evidence count.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Free : JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks.
Let E := FixedPolicy.effect loader extra L.
Hypothesis Exit : SendCut.ordinary_by raw V providers E evidence.
Hypothesis Direct : JointReceipt.report_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first E.
Hypothesis Packet : JointFamilies.packet_return_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first E.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Redirect : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks.

Let named := SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Let supply := Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let choose := Joint.choose_route raw units V providers locate relocate library marks.
Let mode i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
  (FixedPolicy.policy (extra:=extra) loader raw locate units relocate V providers start first i D (JointFamilies.ptr arms) evidence) Linked (Services i).
Definition replies := forall i D c, JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  forall x, In x (items (program (files i))) -> forall kind, (kind = Joint.thunk \/ kind = Joint.redirect) ->
  Joint.choose_route raw units V providers locate relocate library marks i x = kind ->
  FixedPolicy.keep loader = true -> ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary kind x.
Theorem external_with (Named : named) (Supply : supply) (Reply : replies) :
  forall i D c os, let A := files i in let md := program A in let ge := env A in
  let w := ImageViews.active_world V i D in
  entry i D c BufferedOrigin.ordinary -> SelectRuntime.ready w md c -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of m = policy_of (mode i D BufferedOrigin.ordinary) ->
    forall x l pc u, site os md x l pc -> cuts os md pc = true -> reaches m c pc u ->
    tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)) c l pc u ->
    (choose i x <> Joint.internal /\ choose i x <> Joint.reject /\ resumes os md x = []) ->
    run_by m (OutsideStep:=E) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs E) w ge) ge (layout_of md) (cuts os md)
      (rep os md (tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)))) c false l pc u.
Proof.
  pose proof Named as (Good & Place & _ & _ & Laws & _ & Check & _ & _ & _ & Runtime & FreeOp).
  intros i D c os A md ge w Entry Ready Built a m Eq Policy x l pc u Site Cut Prefix State Out.
  pose proof (BufferedEvent.fixed _ _ _ Ready) as Plain.
  unfold BufferedOrigin.buffered in Plain. apply orb_false_iff in Plain as [_ Plain].
  assert (Fixed : BufferedOrigin.fixed_buffer c = false) by (unfold BufferedOrigin.fixed_buffer; now rewrite Plain).
  pose proof (DirectChild.ordinary_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first Good Place Laws Check Runtime i D c Fixed) as Fast.
  pose proof (PacketStep.ordinary_with (extra:=extra) (loader:=loader) raw locate units relocate V providers library provide marks start first Named i D c Fixed) as Slow.
  specialize (Reply i D c Entry x (proj1 Site)).
  pose proof Entry as (Called & _ & Source & Honest & _ & _ & Frame & _).
  pose proof (proj2 (proj2 (Supply i D c _ Called Frame (proj1 Source))) x (proj1 Site)) as Grant.
  apply (OutsideCases.split_route raw units V providers locate relocate library marks i os x _ Out).
  - intros Resume Route Ok. destruct (Free i D c _ x Route Grant) as [Away Links].
    exact (FixedFree.row_effect (extra:=extra) files locate units relocate V L _ _ (FixedPolicy.bridge loader extra L) i D c (Good i) Linked Honest Ready os a m Built Eq
      (f_equal SelectRun.leaves Policy) x l pc u Ok Resume (conj Away (conj (FreeOp i) Links)) Site Cut Prefix State).
  - intros n r k d args j Resume Test Req Way Route Own Obj Edge.
    refine (NamedRoutes.row (extra:=extra) raw locate units relocate V providers library provide marks start first loader evidence Linked Services Named Exit Packet Pop Redirect i D c Slow Entry Ready os a m Built Eq Policy x l pc u Test Resume _ Site Cut Prefix State).
    exists n,(SigNever r k),d,args. split; [exact Req|]. left. split; [exact Route|now exists j].
  - intros n sig d args Resume Test Req Cases.
    assert (Full : PacketChoice.packet_request x = Some (n,SigNumber sig,d,args)).
    { rewrite PacketChoice.numeric in Req. destruct (PacketChoice.packet_request x) as [[[[name [|]] dst] ys]|]; inversion Req; reflexivity. }
    pose proof (NamedRoutes.row (extra:=extra) raw locate units relocate V providers library provide marks start first loader evidence Linked Services Named Exit Packet Pop Redirect i D c Slow Entry Ready os a m Built Eq Policy x l pc u (JointItems.extended md x (proj1 Site) Test) Resume) as Other.
    destruct Cases as [[Way [Route [j [Own _]]]]|[[Way [Route [Own Run]]]|[[Way [Route [Own Run]]]|[Way [_ Extra]]]]].
    + destruct (SelectRuntime.fast_object (ImageViews.shared_world V) n) as [pair|] eqn:Obj.
      * refine (FastRow.row_with (extra:=extra) raw locate units relocate V providers library provide marks start first loader evidence Linked Services Named Exit Direct Pop i D c Fast Entry Ready os a m Built Eq Policy x l pc u Test Resume Route _ Site Cut Prefix State).
        exists n,sig,d,args,j,pair. auto.
      * refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. left. split; [exact Route|now exists j].
    + refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. right. exists sig. split; [reflexivity|left].
      exact (RuntimePath.local_path (extra:=extra) loader raw locate units relocate V providers library marks i D c x n sig d args Ready Req Own Route Grant (or_introl (conj Way Run)) (Reply _ (or_introl eq_refl))).
    + refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. right. exists sig. split; [reflexivity|left].
      exact (RuntimePath.local_path (extra:=extra) loader raw locate units relocate V providers library marks i D c x n sig d args Ready Req Own Route Grant (or_intror (conj Way Run)) ltac:(intros; congruence)).
    + refine (Other _ Site Cut Prefix State). exists n,(SigNumber sig),d,args. split; [exact Full|]. right. exists sig. split; [reflexivity|right]. split; [exact Way|]. split; [exact Grant|]. split; [exact (Reply _ (or_intror eq_refl) Way)|exact Extra].
Qed.
End Image.
End PrivateRoots.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Ordinary.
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
Proof using Type Free Direct Packet Offer Pop Redirect.
  exact (external_with (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide provide marks start first None evidence Linked Services Free
    (SendCut.ordinary_return (extra:=extra) raw V providers evidence Exit) Direct Packet Pop Redirect Named Supply ltac:(intros; discriminate)).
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
End Ordinary.
End PrivateRoots.

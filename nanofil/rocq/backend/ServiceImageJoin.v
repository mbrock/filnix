(** The image can reach a service after other calls have returned.
    The linked prefix identifies the caller. The listing then checks
    the scalar work between the service reply and the return. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Semantics.
From Backend Require Import Asm Regs Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64Compiled Amd64AuditCompiler Located Gimso SelectTerms SelectDriver SelectRuntime
  SelectInv SelectImport SelectImportLane SelectRouting SelectCompare ImageViews ServiceRequest.
From Backend Require SelectCrossEdge SelectFamilies SelectDynamicForm SelectWindows OpaqueSite
  OpaqueService OpaqueLoader ServiceFirst ServiceBranch BufferedOrigin ServicePrefix Lift ImagePolicy
  JointFamilies JointInvariant SendCut DirectManifest NextChoice ServiceStraight ServiceLinkedGuard ServiceImageAccess.
Import ListNotations.
Local Open Scope Z_scope.

Section Caller.
Context {count : nat} {arms : JointFamilies.tests count}.
Variable raw : Fin.t count -> SelectCrossEdge.file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : Fin.t count.
Let A := files i.
Let md := SelectCrossEdge.program A.
Let ge := SelectCrossEdge.env A.

Theorem checked extra locate units relocate library provide marks root first_call evidence linked services D c initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n :
  let w := active_world V i D in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first_call ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first_call i D c BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route) c l pc u ->
  ServicePrefix.prefix extra L md ge c l ->
  policy_of route = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms)
    locate units relocate root first_call evidence linked services i D BufferedOrigin.ordinary) ->
  ImagePolicy.prefix files locate relocate i c pc u ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place (layout_of md) f) st) = Some (WPtr (OpaqueService.pointer addr)) ->
  In addr (ge_opaque ge) -> read_at S64 (bytes initial) (addr + 16) <> sig ->
  (forall y, In y (items md) -> SelectFamilies.fam_return y = true -> stays_on route (emitted y)) ->
  ServiceStraight.check os md n x = true ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    forall svc b, symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    ServiceImageAccess.safe raw locate relocate V providers i extra svc os a ge c
      (ServiceFirst.grant extra svc L w md os a ge route c q b x eb idx p l pc) pc u.
Proof.
  intros w f pc l Named Entry File Check Runtime Record Path Policy Prefix Built Site Head Act Dec Family Value Member Miss Stay Test.
  destruct (ServiceLinkedGuard.joint (arms:=arms) raw V providers i extra locate units relocate root first_call
    evidence linked services D c pc u os a route Policy Prefix) as [Reach Transfer].
  destruct (ServiceLinkedGuard.first (arms:=arms) raw V providers i extra locate units relocate library provide marks
    root first_call D c initial expected os a route st locals lab body jump m fuel u x ord eb off op idx dst p sig argv
    size cells need results addr Named Entry File Check Runtime Record Path Reach Transfer Built Site Head Act Dec Family
    Value Member Miss) as (tmp & tail & xs & key & Key & Body & Guard).
  exists tmp,tail,xs,key. split; [exact Key|]. split; [exact Body|]. intros svc b Name Supply.
  destruct Record as [_ [Ready _ _ _ _ _ _ _ Program _ _]].
  destruct (Guard svc b n Name Supply (ServiceStraight.continues extra svc L w md os a ge route c Program Built Stay
    n st locals lab body jump m fuel x ord eb off op idx dst p sig argv size cells need results addr tmp tail xs
    Site Body Act Dec Family Test)) as [Reached Segment].
  exact (ServiceImageAccess.combined raw locate units relocate V providers i extra svc D
    (JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first_call evidence i D)
    linked md os a ge route c File Policy Program (proj1 (proj1 (ready_at _ _ _ Ready)))
    n _ b x eb idx p l pc u Reached Prefix Segment).
Qed.
End Caller.

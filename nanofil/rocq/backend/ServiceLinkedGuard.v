(** A previous call may have run in another file. We keep the image's
    execution prefix and its runtime contracts when the caller checks
    an unnamed pointer. Only the selected generic call must stay local. *)
From Stdlib Require Import List ZArith Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines Amd64ProcedureLoop Located LocatedAllocation
  SelectLayout Gimso SelectTerms SelectRep SelectCall SelectDriver SelectRuntime SelectInv SelectLiveness
  SelectImport SelectImportLane SelectRouting SelectCompare ImageViews ServiceRequest.
From Backend Require SelectCrossEdge SelectFamilies SelectDynamicForm SelectWindows OpaqueSite
  OpaqueService OpaqueLoader ServiceFirst ServiceCallerCuts ServiceGuard ServiceBranch ServiceBack
  ServiceFirstSite ServiceFirstLocals ServiceScalar BufferedOrigin BufferedEvent
  ServicePrefix ServiceReach ServiceBoundary ServiceTyped ServiceDispatch SharedExit
  SelectRun SelectTrack Lift ImagePolicy
  JointFamilies JointInvariant SendCut DirectManifest NextChoice.
Import ListNotations.
Local Open Scope Z_scope.

(** The ordinary driver already records the allocation trace. To use
    that trace at a service, the linked returns must also carry their
    boundary checks along a single IR path. *)
Lemma tracked extra L w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) c l pc u :
  SelectTrack.tracking (LinkedIR.E_link_roots extra L) md ge (fun _ => True)
    (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) c l pc u ->
  (ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u <-> ServicePrefix.prefix extra L md ge c l).
Proof. intros [[Trace Inv] _]. split; [intros [[_ Path] _]; exact Path|intro Path; exact (conj (conj Trace Path) Inv)]. Qed.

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

(** The linked driver already uses the image's prefix and dispatch
    table. Changing the type of the listing does not change either. *)
Lemma joint extra locate units relocate root first_call evidence linked services D c pc u
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a) :
  policy_of route = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms)
    locate units relocate root first_call evidence linked services i D BufferedOrigin.ordinary) ->
  ImagePolicy.prefix files locate relocate i c pc u ->
  reaches route c pc u /\ forall key, ServiceDispatch.routed a (ImagePolicy.leaves files locate relocate i) key ->
    ServiceDispatch.routed a (SelectRun.leaves (policy_of route)) key.
Proof. intros Policy Prefix. unfold reaches. rewrite Policy. split; [exact Prefix|intros key Routed; exact Routed]. Qed.

(** The image prefix can include completed calls to other files.
    The caller continues under the same policy after the reply. *)
Theorem first extra locate units relocate library provide marks root first_call D c initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) (route : routing a)
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr :
  let w := active_world V i D in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first_call ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first_call i D c BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route) c l pc u ->
  ServicePrefix.prefix extra L md ge c l ->
  reaches route c pc u ->
  (forall key, ServiceDispatch.routed a (ImagePolicy.leaves files locate relocate i) key ->
    ServiceDispatch.routed a (SelectRun.leaves (policy_of route)) key) ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place (layout_of md) f) st) = Some (WPtr (OpaqueService.pointer addr)) ->
  In addr (ge_opaque ge) -> read_at S64 (bytes initial) (addr + 16) <> sig ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    let lower := cursor f (ServiceGuard.checked_store st q) locals [] lab (code q :: tail) jump m fuel in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    forall svc b n, symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    ServiceBack.continues extra svc L w md os a ge route c lower (continuation lower q) (call_machine c)
      (SelectWindows.finish os x) (fun z j _ => ServiceScalar.path extra svc L w md os a ge route c n
        (fun next k => exists y, SelectFamilies.fam_return y = true /\ SelectDriver.site os md y next k /\
          stays_on route (emitted y)) z j) ->
    ServiceReach.reached extra svc L md ge c l /\
    ServiceFirst.segment extra svc L w md os a ge route c q b x eb idx p
      (ServiceScalar.segments extra svc L w md os a ge route c n
        (run_by route (OutsideStep:=ServiceBoundary.effect extra svc L) FileCall.owned
          (SharedExit.at_label_by (ServiceBoundary.runs extra svc L) (ServiceBoundary.effect extra svc L) w ge c)
          ge (layout_of md) (cuts os md) (fun _ _ _ _ => False) c false)) l pc u.
Proof.
  intros w f pc l Named Entry File Check Runtime Record Path Reach Policy Built Site Head Act Dec Family Value Member Miss.
  assert (Cut : ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u)
    by exact (conj (conj (proj1 Record) Path) (proj2 Record)).
  destruct Named as (Images & _ & _ & Targets & Views & _ & _ & _ & _ & _ & _ & Free).
  destruct Entry as (_ & Account & _ & Honest & _ & _ & _ & _ & _ & _ & Roots).
  destruct (ServiceFirstSite.enabled files locate relocate i initial expected (SelectCrossEdge.table A)
    extra L w md os a ge route c st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells
    need results addr File Policy Check Runtime Cut Built Site Head Act Dec Family
    Value Member Miss) as (tmp & tail & xs & key & Key & Body & Steps & Lower & Args & Enabled).
  exists tmp,tail,xs,key. split; [exact Key|]. split; [exact Body|]. intros svc b n Name Supply Continue.
  pose proof (ServiceFirstLocals.laws raw V providers i extra first_call D c os a route l pc u _ _
    Targets (Free i) (Views i) Account Roots Cut Steps Lower Args) as Laws.
  destruct Cut as [[Trace [Prior Replay]] Inv].
  destruct (ServiceCallerCuts.outer_frame w md os a ge route c l x u lab body jump Built (proj1 Site)
    Inv eq_refl eq_refl) as [Control State].
  pose proof Inv as [Ready _ _ _ _ _ _ _ _ _ _].
  pose proof (BufferedEvent.fixed _ _ _ Ready) as No. unfold BufferedOrigin.buffered in No.
  apply orb_false_iff in No as [Adapter Buffer].
  destruct (Images i) as (_ & _ & (_ & _ & _ & Unique) & _).
  change (Amd64Labels.unique_labels (SelectCrossEdge.code A) = true) in Unique. rewrite File in Unique.
  split; [exact (ServiceTyped.linked_reach extra svc L md ge c l (ServiceFirst.prefix extra svc L md ge c l Prior))|].
  refine (ServiceFirst.first extra svc L w md os a ge route c _ b x eb idx p _ l pc u Inv Trace Prior Replay
    Honest Control State Reach Built Unique (Enabled svc b _ Name Laws Supply _)).
  refine (ServiceScalar.then_return extra svc L w md os a ge route c n _ _ _ (linked_origins _ _ Honest)
    Built Unique _ _ Adapter Continue); [reflexivity|].
  unfold BufferedOrigin.fixed_buffer. now rewrite Buffer.
Qed.
End Caller.

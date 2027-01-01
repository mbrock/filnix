(** The first unnamed call starts at a signature check. We recover the
    request from the caller's instructions and use its entry record to
    account for local objects. The loader identifies the generic helper
    when the signature does not match. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines Amd64ProcedureLoop Located LocatedAllocation
  SelectLayout Gimso SelectTerms SelectRep SelectCall SelectDriver SelectRuntime SelectInv SelectLiveness
  SelectImport SelectImportLane SelectRouting SelectCompare ImageViews ServiceRequest.
From Backend Require SelectCrossEdge SelectFamilies SelectDynamicForm SelectWindows OpaqueSite
  OpaqueService OpaqueLoader ServiceFirst ServiceCallerCuts ServiceGuard ServiceBranch ServiceBack
  ServiceFirstSite ServiceFirstLocals ServiceAccess ServiceScalar ServiceStraight BufferedOrigin BufferedEvent
  JointFamilies JointInvariant SendCut DirectManifest NextChoice.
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

(** The file run keeps the generic call local. We need no agreement
    with the image about where any other call goes. The return proof
    can inspect the actual request and the rest of the block. *)
Theorem first extra locate units relocate library provide marks root first_call D c initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) hs
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr :
  let w := active_world V i D in let route := FileRun a hs in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first_call ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first_call i D c BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u -> reaches route c pc u ->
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
    ServiceAccess.safe extra svc L os a ge hs c
      (ServiceFirst.grant extra svc L w md os a ge route c q b x eb idx p l pc) pc u.
Proof.
  intros w route f pc l Named Entry File Check Runtime Cut Reach Built Site Head Act Dec Family Value Member Miss.
  destruct Named as (Images & _ & _ & Targets & Views & _ & _ & _ & _ & _ & _ & Free).
  destruct Entry as (_ & Account & _ & Honest & _ & _ & _ & _ & _ & _ & Roots).
  destruct (ServiceFirstSite.enabled files locate relocate i initial expected (SelectCrossEdge.table A)
    extra L w md os a ge route c st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells
    need results addr File ltac:(intros key _ v _; reflexivity) Check Runtime Cut Built Site Head Act Dec Family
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
  refine (ServiceAccess.first extra svc L w md os a ge hs c n _ b x eb idx p l pc u Inv Trace Prior Replay
    Honest Control State Reach Built Unique _ Adapter (Enabled svc b _ Name Laws Supply Continue)).
  unfold BufferedOrigin.fixed_buffer. now rewrite Buffer.
Qed.

(** The caller checks the rest of the block before the service runs.
    The same listing accounts for every possible reply, including a
    reply that the caller returns without further computation. *)
Corollary checked extra locate units relocate library provide marks root first_call D c initial expected
    os (a : addresses (SelectCrossEdge.rt A) (output_lines os)) hs
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr n :
  let w := active_world V i D in let route := FileRun a hs in
  let f := fn x in let pc := start os x in let l := cursor f st locals [] lab body jump m fuel in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first_call ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first_call i D c BufferedOrigin.ordinary ->
  A = SelectCrossEdge.File md (output_lines os) (SelectCrossEdge.rt A) a ge (SelectCrossEdge.table A) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u -> reaches route c pc u ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place (layout_of md) f) st) = Some (WPtr (OpaqueService.pointer addr)) ->
  In addr (ge_opaque ge) -> read_at S64 (bytes initial) (addr + 16) <> sig ->
  ServiceStraight.check os md n x = true ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    forall svc b, symbol_name b = key -> ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    ServiceAccess.safe extra svc L os a ge hs c
      (ServiceFirst.grant extra svc L w md os a ge route c q b x eb idx p l pc) pc u.
Proof.
  intros w route f pc l Named Entry File Check Runtime Cut Reach Built Site Head Act Dec Family Value Member Miss Test.
  destruct (first extra locate units relocate library provide marks root first_call D c initial expected os a hs
    st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr
    Named Entry File Check Runtime Cut Reach Built Site Head Act Dec Family Value Member Miss)
    as (tmp & tail & xs & key & Key & Body & Safe).
  exists tmp,tail,xs,key. split; [exact Key|]. split; [exact Body|]. intros svc b Name Supply.
  destruct Cut as [_ [_ _ _ _ _ _ _ _ Program _ _]].
  exact (Safe svc b n Name Supply (ServiceStraight.continues extra svc L w md os a ge route c Program Built
    (fun y _ _ => file_stays a hs _) n st locals lab body jump m fuel x ord eb off op idx dst p sig argv
    size cells need results addr tmp tail xs Site Body Act Dec Family Test)).
Qed.
End Caller.

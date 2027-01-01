(** The generic branch prepares the packet before it calls the helper.
    The caller lends one entry word only to a machine that has reached
    this call with its packet. The copy and the next cut use ordinary
    ownership again. *)
From Stdlib Require Import String List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine ExternalMachine.
From Backend Require Import Asm Text Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64Labels Amd64StaticUsesLines Amd64ProcedureLoop Amd64LoopGuard
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectCall SelectDriver SelectRuntime
  SelectInv SelectRetained SelectProjection SelectFramedSafety SelectImport SelectImportLane SelectRouting
  EmitInst SelectReturn SelectImportResult ServiceRequest.
From Backend Require ServiceReply ServiceDispatch ServiceBoundary ServiceReach SelectFamilies SelectWindows
  SelectDynamicForm SelectGenericSetup SelectGenericSend SelectAdapterCall OpaqueSite OpaqueService
  PrivateHeap ExitHistory SharedExit BufferedOrigin PacketRoot SelectFootprint.
From Backend Require ServiceCaller ServiceSetup SelectRun SelectDirect.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A signature alone cannot identify the result. A singleton tuple
    and a scalar can have the same signature. We ask the supplier only
    about the source suffix and destination of a decoded call, with
    the packet evaluated in the state that reached its generic branch. *)
Definition eligible extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a)
    lower b c l q pc u :=
  let ir := config_of (layout_of md) l in
  base q = lower /\ at_lower ge ir q /\ evaluated ge ir q /\ reaches route c pc u /\
  exists x ord eb off op idx dst p sig size cells need results first tag parent before oldpc,
    let rc := context x in
    let R := fun lw cap => forall K ro, active_demands w md c l before K ro -> home_lower w K (lc_mem l) ro before lw cap in
    ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c l oldpc before /\
    active_frame w md os a c parent l before /\ lc_callers l = [] /\ reaches route c first before /\
    force_pieces (module_code_allocated md) = Some os /\ unique_labels (output_lines os) = true /\
    In x (items md) /\ lf_fn (lc_frame l) = fn x /\ SelectDriver.action x = Instruction ord eb off op /\
    SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) /\
    SelectFamilies.fam_dynamic_for true md x = true /\ dest q = binding_of rc dst /\
    placed_at (output_lines os) (start os x) (emitted x) /\
    (forall block, nth_error (fn_blocks (fn x)) ord = Some block ->
      SelectDirect.call_suffix block eb off = Let (operand q) F CheckFunction [Tmp p] :: code q :: rest q) /\
    label_pc (output_lines os) (local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic") = Some first /\
    pc = (first + length (SelectGenericSetup.setup rc (args q)))%nat /\
    SelectGenericSetup.prepared parent before u (base q) (args q) /\
    SelectGenericSend.packet_at c R u 0 (buffer_args (args q)) (actual q) /\
    ServiceReply.selected a q b u tag sig /\ sig <> Abi.never_signature.

Definition supplies extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) lower b :=
  forall c l q pc u, eligible extra svc L w md os a ge route lower b c l q pc u ->
    let inner := invoke b (actual q) (lc_mem l) u (address_of a (S pc)) in
    forall F thread D, offered_indirect w md a c (ServiceRequest.continuation l q) inner pc F false ->
      registered_generic w thread inner F D -> ServiceDispatch.contract extra svc w md a ge c l q b pc u.

Theorem generic extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c l q b parent before oldpc x ord eb off op idx dst p sig size cells need results first tag y leaf :
  let s := ServiceRequest.continuation l q in let rc := context x in let lf := lc_frame l in
  let pc := (first + length (SelectGenericSetup.setup rc (args q)))%nat in
  let lo := layout_of md in let ir := config_of lo l in let E := ServiceBoundary.effect extra svc L in
  let result := SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c in
  let R := fun lw cap => forall K ro, active_demands w md c l before K ro -> home_lower w K (lc_mem l) ro before lw cap in
  let prepared := fun u => SelectGenericSetup.prepared parent before u (base q) (args q) /\
    SelectGenericSend.packet_at c R u 0 (buffer_args (args q)) (actual q) /\ reaches route c pc u /\
    ServiceReply.selected a q b u tag sig in
  let owned := fun f m u addr n r => FileCall.owned f m u addr n r \/
    (f = c /\ m = lc_mem l /\ prepared u /\ OpaqueSite.request_read ge lo l ir q u addr n r) in
  ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c l oldpc before ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) -> honest w rt -> frame_ready l ->
  active_frame w md os a c parent l before -> lc_callers l = [] -> reaches route c first before ->
  (local_objects (lf_fn lf) <> [] -> 2^47 <= fst (local_space w) /\ stable w /\
    PrivateHeap.registered extra (lc_mem l) /\ InitialCaps.sources_ok ge (actual q) (lc_mem l)) ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> lf_fn lf = fn x -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) (start os x) (emitted x) ->
  (forall block, nth_error (fn_blocks (fn x)) ord = Some block ->
    SelectDirect.call_suffix block eb off = Let (operand q) F CheckFunction [Tmp p] :: code q :: rest q) ->
  label_pc (output_lines os) (local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic") = Some first ->
  at_lower ge ir q -> evaluated ge ir q ->
  (forall aux, slot (rc_cx rc) KAux = Some aux -> contents parent before aux = base q) ->
  SelectFootprint.function_header before (base q) -> tag <> sig ->
  (Abi.call_signature (dest q) (args q) = Some sig -> ServiceSetup.selected a w q sig tag (symbol_name b)) ->
  ServiceDispatch.routed a (SelectRun.leaves (policy_of route)) (symbol_name b) ->
  supplies extra svc L w md os a ge route (base q) b ->
  SelectFamilies.fam_return y = true ->
  SelectDriver.site os md y (resume_at l s (lc_mem l) (lf_store lf)) (SelectWindows.finish os x) ->
  stays_on route (emitted y) -> BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  run_by route (OutsideStep:=E) owned result ge lo (cuts os md)
    (fun _ z j t => exists o m e, OpaqueService.returns extra svc ge ir (reply q o m) e /\
      exists next, OpaqueService.lstep_with extra E svc ge lo (Some (reply q o m)) z next /\
        run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) leaf c false next j t)
    c false l first before.
Proof.
  intros s rc lf pc lo ir E result R prepared owned Cut Trace Honest Control State Empty Reach Laws Built Unique Item
    Fn Act Dec Ok Res Placed Suffix Label Lower Args Word Header Miss Link Route Rule Ret Site On Fixed Adapter.
  pose proof Cut as [Ready _ _ _ _ Back _ Roots Program _ _].
  pose proof (ServiceReach.typed_cut extra svc L md ge w os a true (services route w md) [] c l oldpc before Cut) as Typed.
  refine (ServiceSetup.send (result:=result) (OutsideStep:=E) owned (fun _ _ _ _ _ _ H => or_introl H)
    w md os a ge route c l q parent before x ord eb off op idx dst p sig size cells need results first tag (symbol_name b) _
    Program Ready Typed State Empty Back Roots Reach Built Unique Item Fn Act Dec Ok Res Placed Label Lower Args Word Header Miss Link _).
  intros u Early Prep Packet At Line Range Tag Different Slot Sig Fast High Low.
  assert (Chosen : ServiceReply.selected a q b u tag sig).
  { exact (conj Range (conj (proj1 (proj2 (proj2 Prep))) (conj Sig (conj Tag (conj Different Slot))))). }
  assert (Here : prepared u) by (exact (conj Prep (conj Packet (conj At Chosen)))).
  pose proof (ServiceDispatch.stays_selected a route q b u tag sig Route Chosen) as Stay.
  assert (Request : eligible extra svc L w md os a ge route (base q) b c l q pc u).
  { split; [reflexivity|]. split; [exact Lower|]. split; [exact Args|]. split; [exact At|].
    exists x,ord,eb,off,op,idx,dst,p,sig,size,cells,need,results,first,tag,parent,before,oldpc.
    repeat first [assumption | reflexivity | split]. }
  pose proof (Rule c l q pc u Request) as Contract.
  refine (ServiceDispatch.dispatch extra svc w md a ge c l q b pc u route E result lo (cuts os md) ir tag sig prepared
    (fun event _ z j t => exists next, OpaqueService.lstep_with extra E svc ge lo (Some event) z next /\
      run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) leaf c false next j t)
    Early Lower Args Chosen Fast High Low Here Stay Contract _).
  exact (ServiceCaller.selected extra svc L w md os a ge route c l ir q b parent before oldpc u x ord eb off op idx dst p sig
    size cells need results first tag y leaf Cut Trace Honest Control State Empty Laws Built Unique Item Fn Act Dec Ok Res
    Placed Label Early Lower Args Prep Packet At Stay Range Tag Different Slot Ret Site On Fixed Adapter).
Qed.

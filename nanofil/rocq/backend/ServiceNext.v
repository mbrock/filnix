(** A caller can check another function pointer after copying a service
    reply. The allocator follows the service execution to recover the
    live names. The check binds the pointer without changing IR memory,
    so the generic sender inherits the same allocation history. *)
From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Text Plan Layout EmitInst Regs Amd64Word Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64StaticUsesLines Amd64AuditCompiler Amd64LoopGuard Amd64File Amd64Labels
  Amd64Compiled Located LocatedAllocation Gimso SelectRep SelectFile SelectFootprint SelectFastSetup SelectDriver
  SelectInv SelectLiveness SelectCall SelectRouting SelectTerms SelectImportLane SelectCompare ServiceRequest.
From Backend Require SelectRuntime SelectFamilies SelectDynamicForm SelectDirect OpaqueService OpaqueMachine
  OpaqueRoute ServiceGuard ServiceReach ServiceReplay ServiceLink ServiceBoundary ServiceCut ServiceConsumer ExitHistory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma history extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge sites skip c l pc u :
  ServiceReach.cut extra svc L md ge w os a true sites skip c l pc u -> body_history md l.
Proof.
  intro Cut. destruct (ServiceReach.at_cut extra svc L md ge w os a true sites skip c l pc u Cut)
    as [(fuel & init & first & _ & Start & Run) _].
  destruct Cut as [Ready _ _ _ _ _ _ _ (V & Plain & Reads & Env) _ _].
  destruct (ServiceReplay.allocated extra svc (ServiceLink.linked extra svc L) md V Plain Reads
    _ _ _ _ _ _ _ (proj1 Env) (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start l Run)
    as (state & log & _ & Track & Inv & _).
  now exists state.
Qed.

(** The caller grants the signature read at the comparison. On a
    mismatch the machine reaches the generic label, while the IR stays
    at the call in the same emitted item. *)
Theorem generic extra svc L {result : FileCall.exit_contract}
    (own : ServiceSetup.permission)
    (More : forall j f m v p n r, FileCall.owned f m v p n r -> own j f m v p n r)
    w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c st locals m fuel q u
    x ord eb off op idx dst p sig size cells need results tag leaf :
  let f := fn x in let rc := context x in let s := call_machine c in let lo := layout_of md in
  let check := Let (operand q) F CheckFunction [Tmp p] in let raw := code q :: rest q in
  let l := cursor f st locals [] (label q) (check :: raw) (branch q) m fuel in
  let next := cursor f (ServiceGuard.checked_store st q) locals [] (label q) raw (branch q) m fuel in
  let pc := start os x in let lab := local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic" in
  let E := ServiceBoundary.effect extra svc L in
  let run := ServiceSetup.dispatch route E own result ge lo (cuts os md) leaf c false in
  let cut := ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c in
  cut l pc u -> ExitHistory.trace w E (call_memory c) m ->
  SelectRuntime.honest w rt -> frame_ready l -> active_frame w md os a c s l u -> reaches route c pc u ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) pc (emitted x) ->
  (forall block, nth_error (fn_blocks f) ord = Some block -> SelectDirect.call_suffix block eb off = check :: raw) ->
  lookup p (view (lo_place lo f) st) = Some (WPtr (OpaqueService.pointer (base q))) -> In (base q) (ge_opaque ge) ->
  tag <> sig ->
  (Abi.call_signature (dest q) (args q) = Some sig -> sig <> Abi.never_signature ->
    forall v addr n r, reaches route c (S (pc + List.length (guard_lines rc p))) v ->
      OpaqueMachine.tag_access (base q) addr n r -> own (S (pc + List.length (guard_lines rc p))) c m v addr n r) ->
  (SelectRuntime.outside_function w (base q) -> Abi.call_signature (dest q) (args q) = Some sig ->
    forall v, SelectRuntime.represents_memory w v m -> OpaqueRoute.tagged v (base q) tag) ->
  (forall first z, local_path ge lo [] l next -> at_lower ge (config_of lo next) q ->
    label_pc (output_lines os) lab = Some first -> reaches route c first z ->
    cut next pc z -> ExitHistory.trace w E (call_memory c) (lc_mem next) ->
    frame_ready next -> active_frame w md os a c s next z ->
    (forall d, slot (rc_cx rc) KAux = Some d -> contents s z d = base q) ->
    SelectRuntime.outside_function w (base q) -> function_header z (base q) -> OpaqueRoute.tagged z (base q) tag ->
    run next first z) -> run l pc u.
Proof.
  intros f rc s lo check raw l next pc lab E run cut Cut Trace Honest Control State Reach Built Unique
    Item Act Dec Ok Res Placed Suffix Input Registered Miss Grant Tags Exit.
  pose proof (ServiceReach.typed_cut extra svc L md ge w os a true _ [] c l pc u Cut) as Typed.
  pose proof (history extra svc L w md os a ge _ [] c l pc u Cut) as Past.
  destruct Cut as [Ready Outside Origin Path Replay Back _ Roots Program Live Bank].
  refine (ServiceGuard.generic_body (result:=result) (OutsideStep:=E) own More w md os a ge route c st locals m fuel q u
    x ord eb off op idx dst p sig size cells need results tag leaf Program Honest Ready Typed Past State Back Roots
    Live Reach Built Unique Item Act Dec Ok Res Placed Suffix Input Registered Miss Grant Tags _).
  intros first z lower Steps Lower Label Arrive Active Mapped Resident Alive Word Out Header Tag.
  assert (Frame : frame_ready next).
  { destruct Control as (_ & Locals & Neg & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Neg|intros; discriminate]. }
  refine (Exit first z Steps Lower Label Arrive _ Trace Frame Active Word Out Header Tag).
  constructor; [exact Ready|exact Outside|exact Origin| | |exact Mapped| |exact Resident|exact Program|exact Alive|exact Bank].
  - exact (ServiceConsumer.local extra svc L md ge c l next Path (local_run _ _ _ _ _ Steps)).
  - exact (ServiceCut.replay_local extra svc L md ge c l next [] Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Replay Steps).
  - apply running; [exact Frame|now exists s|now exists x].
Qed.

(** The adapter saves registers and calls the private body. The body
    must return to the adapter before the sender can resume. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectFootprint Amd64Published Amd64NativeHeap SelectLocalSpace Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64StaticUsesLines
  Amd64AuditCompiler Amd64Compiled Gimso Located LocatedAllocation SelectTerms SelectRep
  SelectStack SelectHeap SelectRuntime SelectContext SelectFramedSafety SelectIndirectLink SelectImport
  SelectCall SelectDriver SelectReturn SelectAdapterFrame SelectReservation.
From Backend Require SelectPacket SelectNamedTarget SelectVariadicDepth SelectSnapshotLayout
  SelectFramed SelectInv SelectRetained SelectFileExit SelectHomes SelectInstall SelectSuspended
  SelectSnapshotLines Amd64LoopGuard LocatedTyped SelectGenericSend SelectFunctionGet
  SelectSnapshotPacket SelectVariadicStep SelectLocalStart SelectInvoke SelectLocalInit.
Import ListNotations Semantics.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectCrossEdge FunctionImage PacketRoot.
From Backend Require OpenLocated SelectMap SelectForwardWindow.
Definition saves s v := let sp := stack s in
  word_at v (sp-24) = get_reg S64 R13 s /\ word_at v (sp-16) = get_reg S64 R12 s /\
  word_at v (sp-8) = get_reg S64 RBX s /\ word_at v sp = caller_pc s.
Definition private_frame s u pop :=
  0 <= pop <= 496 /\ pop mod 16 = 0 /\ stack u + 32 + pop = stack s /\
  limit s - stack_slack + 8 <= stack u /\ tls u = tls s /\ limit u = limit s /\
  top_link s u = top_link s s /\ get_reg S64 RBX u = tls s /\
  (forall r, In r [RBP;R14;R15] -> get_reg S64 r u = get_reg S64 r s) /\ saves s u.

Definition resume_at {rt code} (a : addresses rt code) c u pc :=
  let f := call_function c in let s := call_machine c in
  adapter c = true /\ private_frame s u (drop f) /\ caller_pc u = address_of a pc /\
  (pc < List.length code)%nat /\ exists res, Abi.adapter_return (fn_ret f) = Some res /\
    Amd64LoopGuard.placed_at code pc (SelectSnapshotLines.finish (call_label c) res (drop f)).
Definition body_resident W md origin l v := exists K ro arrays,
  SelectRetained.retained_on W md origin l v K ro arrays /\ SelectRetained.excludes_locals (lc_frame l) K /\
  SelectRetained.incoming_roots W md K (lc_mem l) ro v (lc_frame l) /\
  SelectForwardWindow.forward_roots md K ro l v /\ SelectForwardWindow.forward_homes md l /\
  SelectRetained.caller_demands W md origin l v K ro /\ SelectMap.mapped_slots W (call_machine origin) K (lc_mem l) v /\
  lock_state W (bytes v) (tls (call_machine origin)) = released.
(** The processor makes one more call than the IR does. It calls
    the function body after copying the arguments. We check that
    the extra pointer the body receives points to that copy and
    that the body will return to the code that saved the registers. *)
Definition body_start A c w E pc v := let md := program A in let g := call_function c in
  let s := call_machine c in let xs := call_arguments c in let m := call_memory c in
  exists os x first bs st fuel b resume im,
    let after := SelectVariadicStep.promoted m xs b in let ys := firstn (List.length (fn_params g)) xs ++ [SelectVariadicStep.hidden m xs b] in
    let next := mkLConfig (mkLFrame g st (SelectLocalStart.pending g) None (Enter (b_label first) None)) [] after fuel in
    let body := SelectHomes.private_body g in let pl := SelectDriver.lowered x in
    let inner := mkFunctionCall (impl_symbol (pl_sig pl) (name_text (fn_name g))) body ys after v in
    let src := SelectRetained.body_sources g in let place := lo_place (SelectDriver.layout_of md) g in
    Amd64Compiled.force_pieces (Regs.module_code_allocated md) = Some os /\
    In x (SelectDriver.items md) /\ SelectDriver.fn x = g /\ SelectDriver.action x = SelectDriver.Entry /\
    pc = SelectDriver.start os x /\ fn_blocks g = first::bs /\ fuel < 0 /\
    (SelectInvoke.no_local_objects g || SelectLocalInit.locals_ok g pl (SelectDriver.context x)) = true /\
    (xs = [] -> b = 0) /\ (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b /\
      b + req_extent (SelectVariadicStep.packet_request xs) <= 2^48) /\
    OpenLocated.open_reached E md (env A) c next /\
    SelectHomes.body_image g pl (SelectDriver.context x) = Some im /\
    st = SelectHomes.seed (rt A) inner im place src (bindings body ys) /\
    loaded place (bindings body ys) st /\
    Forall2 (fun p z => word_at_class (fst p) z = Some z) (Abi.body_params g) ys /\
    SelectCall.packet_at body ys src v /\ SelectStack.borrowed c inner /\
    (forall i, In (LocStack i) (inputs body) -> 0 <= i) /\
    body_resident w md c next v /\ SelectInv.callers_linked w s v v /\
    backed c v /\ resume_at (addr A) c v resume /\ stack v mod 16 = 8 /\
    SelectRep.depth (SelectDriver.context x) + 8 <= stack v /\
    limit s - stack_slack + 8 + Z.max 0 (SelectRep.depth (SelectDriver.context x)) <= stack v.

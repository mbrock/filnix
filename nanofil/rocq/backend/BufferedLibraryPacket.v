(** The [[thunk]] copies arguments before it reads the generic entry
    from the function object. The public adapter owns both the thread
    buffer and the return slot below the private frame. *)
From Backend Require BufferedBase BufferedScan BufferedSegment FixedSender SelectThunkPacket
  ImageLibraryLines BufferedSendRun BufferEntry RootSegment.
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AuditDecode Located Gimso SelectRep
  SelectRuntime SelectFile SelectFragment SelectInv SelectRouting SelectSpill SelectRoutes SelectImport
  SelectStubPrefix SelectPacket SelectGenericSetup SelectNamedSend SelectIndirectLink SelectLibraryMachine SelectTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectCall LibraryPacket SelectReturn SelectNamedSend.
Section Packet.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (w : world) (md : Syntax.module) {rt code}
  (a : addresses rt code) (mode : routing a) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop).
Context (public : function_call) (apc : nat) (Exit : local_exit result) (Addr0 : line_at a (caller_pc (call_machine c)) = Some apc).
Let s := call_machine c.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut inv public.

(** The argument copies finish before the machine pushes a return
    address. Both a library call and a call into another compiled file
    need the packet and a mapped word for that push. *)
Theorem copies_to_call pc entry alloc rc parent before e R packet xs zs n base v :
  let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (SelectNamedSend.lines packet))%nat in
  BufferedBase.setup w md public c -> function_lower w n = Some base -> (last < List.length code)%nat ->
  guarded w s entry bottom (lc_mem l) n zs v -> FixedSender.backed public entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  8 <= bottom -> limit s - stack_slack <= bottom-8 -> sp+8 <= stack s ->
  packed rc parent before e R packet xs zs -> (List.length packet <= 32)%nat ->
  placed_at code pc (SelectNamedSend.lines packet) -> (forall j, (pc <= j < last)%nat -> cut j = false) ->
  (forall u, let mid := push_address u (address_of a last) in
    stack u = bottom -> represents_memory w u (lc_mem l) -> get_reg S64 RSI u = base ->
    get_reg S64 RDX u = 8 * Z.of_nat (List.length packet) -> tls u = tls s ->
    sent c entry alloc R packet xs (address_of a last) mid ->
    accessible S64 (stack u-8) u = true ->
    run false l (pc + List.length (SelectThunkPacket.setup packet))%nat u) ->
  run (cut pc) l pc v.
Proof.
  intros sp bottom last Ready Pin Resume Guard Back Fit Low Floor Top Pack Count At Quiet Reply.
  set (prefix := SelectThunkPacket.setup packet).
  set (p := (pc + List.length prefix)%nat).
  assert (End : last = S p) by (unfold last,p,prefix,SelectNamedSend.lines; rewrite length_app; cbn [List.length]; lia).
  assert (NE : prefix <> []) by (unfold prefix,SelectThunkPacket.setup; intro Bad; apply app_eq_nil in Bad; discriminate || intuition discriminate).
  destruct (placed_split _ _ _ _ At) as [Setup _].
  replace (cut pc) with (match prefix with [] => cut pc | _ => false end)
    by (destruct prefix; [contradiction|symmetry; apply Quiet; unfold p in End; lia]).
  refine (RootSegment.placed_local mode public ge lo cut inv (fun d next t => d = None /\ next = l /\ run (cut p) l p t)
    p l _ prefix pc l v (ImageLibraryLines.plain mode _ (copies packet Count)) (rt_refl _ _ _) Setup eq_refl _ _).
  - intros d next t j _ (-> & -> & Done) To. change (j = p) in To. now subst j.
  - intros. apply Quiet. lia.
  - refine (BufferedSegment.adapter_fragment Exit public c a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) Addr0 _).
    refine (trace_fragment a c lo l ge pc prefix v (fun t => run (cut p) l p t) _ NE _ _).
    2: { intros t Done. exists l. split; [apply rt_refl|auto]. }
    refine (BufferedSendRun.packet_trace public w md a c lo l pc entry alloc rc parent before e R packet xs zs n base v _
      Ready Pin Resume Guard Back Fit Low Floor Top Pack Count _).
    intros u mid SU History Base Size TLS Sent. rewrite Quiet by (unfold p in *; lia).
    apply (Reply u SU History Base Size TLS Sent).
    pose proof Sent as (_ & _ & _ & Map & _).
    change (mapped u = mapped entry) in Map. unfold accessible. rewrite Map.
    pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair. pose proof (proj1 Pair).
    destruct Pair as (_ & _ & _ & Lim & _).
    apply (BufferedScan.stack_word _ _ _ _ _ (BufferedBase.public _ _ _ _ Ready) Back); unfold s in *; lia.
Qed.
End Packet.

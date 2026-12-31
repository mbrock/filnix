(** One file passes a pointer nine times to a function in another file.
    The function takes four named arguments and opens a cursor over the rest. *)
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
  SelectSnapshotPacket SelectVariadicStep.
Import ListNotations Semantics.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Nanofil Require Import IRNotation.
Definition sender := ir_fn{ "export" "sender"(P %"p") -> RVoid {
  @"entry": call void $"leaf"(P %"p", P %"p", P %"p", P %"p", P %"p",
    P %"p", P %"p", P %"p", P %"p") => ret void
} }.
Definition leaf := ir_fn{ "export" "leaf"(P %"a", P %"b", P %"c", P %"d") -> RVoid {
  @"entry": %"cursor" : P = VaArgs #32 => ret void
} }.

From Backend Require Import SelectCrossEdge SelectCrossLinks FunctionImage PacketRoot.

(** A fixed function can also have only a generic entry. Its seventeen
    arguments do not make it a variadic function. *)
Definition fixed17 := ir_fn{ "export" "fixed"(L %"a", L %"b", L %"c", L %"d", L %"e",
  L %"f", L %"g", L %"h", L %"i", L %"j", L %"k", L %"l", L %"m", L %"n", L %"o", L %"p", L %"q")
  -> RVoid { @"start": => ret void } }.

Lemma fixed_not_packet B site : program B = [IFunc fixed17] -> site_name site = fn_name fixed17 ->
  (exists words result, Abi.public_object fixed17 = Some (GenericOnly 136 words result)) /\
  ~ defines_packet B site /\ ~ (~ defines B site).
Proof.
  intros Mod Name. split; [do 2 eexists; reflexivity|]. split.
  - intros (g & InB & _ & Var & _). rewrite Mod in InB. destruct InB as [E|[]]. injection E as <-. discriminate.
  - intro Miss. apply Miss. exists fixed17. rewrite Mod,Name. split; [now left|reflexivity].
Qed.

(** The private body would read four words on the caller's stack.
    The adapter receives the arguments in a buffer and may read none of them. *)
Lemma private_inputs c m v : call_function c = leaf -> adapter c = true -> m_regions m = [] ->
  tls (call_machine c)+640 <= stack (call_machine c) ->
  forall i, 0 <= i < 4 -> let p := stack (call_machine c)+8+8*i in
  FileCall.owned c m v p 8 Read /\ ~ image_owned c m v p 8 Read.
Proof.
  intros Fn Tag Empty Apart i Range p. split.
  - right. right. left. split; [reflexivity|]. exists i. rewrite Fn. split; [|unfold p; lia].
    assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct H as [->|[->|[->| ->]]]; vm_compute; tauto.
  - unfold p. intros [[_ [H _]]|[[_ [H _]]|[[Bad _]|[(_ & K & ro & a & b & obj & _ & Found & _)|
      [(b & obj & Found & _)|[(_ & _ & K & ro & a & b & x & q & _ & _ & (obj & Found & _) & _)|(_ & j & J & H)]]]]]];
      try lia; try congruence; try (rewrite Empty in Found; discriminate).
    unfold thread_cc_inline_buffer,thread_cc_inline_aux_buffer in H. lia.
Qed.

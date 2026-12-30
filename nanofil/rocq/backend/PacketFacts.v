(** Passing arguments in a buffer gives the callee no right to read
    the caller's stack. We check the type of each argument from its
    value and its [[lower]], then rule out those stack reads. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Procedure
  SelectTerms SelectRep SelectRuntime SelectGenericSend SelectCrossEdge SelectCrossLinks FunctionImage PacketRoot PacketFixture.
From Backend Require LocatedMemory LocatedTyped SelectPacket.
Import ListNotations.
Local Open Scope Z_scope.

Lemma described c R v i args xs : packet_at c R v i args xs ->
  LocatedTyped.pointer_arguments xs /\
  Forall2 (fun k x => LocatedTyped.canonical k x /\ match x with WLimit _ _ => False | _ => True end)
    (map SelectPacket.arg_class args) xs.
Proof.
  revert i xs. induction args as [|[k src] rest IH]; intros i [|x xs] Given; try contradiction.
  - split; constructor.
  - destruct Given as ((data & aux & [Read _] & Desc) & Tail).
    destruct (IH _ _ Tail) as [Bound Canon]. split; constructor; try assumption.
    + destruct k,x; try contradiction; try exact I. destruct Desc as [Addr _].
      unfold LocatedMemory.bounded_word,LocatedMemory.pointer_bound. rewrite <- Addr,<- Read. apply read_at_range.
    + destruct k,x; try contradiction; split; try exact I;
        destruct Desc as [_ [_ Eq]]; rewrite <- Eq; apply wrap_range.
Qed.

Lemma cells_from_packet w c K ro args : prefix_ok (call_function c) args ->
  get_reg S64 RDX (call_machine c) = 8 * Z.of_nat (List.length args) ->
  packet_at c (home_lower w K (call_memory c) ro (call_machine c)) (call_machine c) 0 args (call_arguments c) ->
  cells w c K ro args.
Proof.
  intros Pre Size Packet. refine (conj Pre (conj Size (conj Packet _))).
  destruct (described _ _ _ _ _ _ Packet) as [Bound Classes]. split; [exact Bound|].
  unfold LocatedTyped.canonical_args. rewrite (proj1 (proj2 Pre)).
  generalize (List.length (fn_params (call_function c))). clear -Classes.
  induction Classes; intros [|n]; cbn; constructor; auto.
Qed.

From Nanofil Require Import IRNotation.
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

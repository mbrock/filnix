(** The adapter receives its arguments in a buffer. We recover each
    argument's type from its value and its [[lower]], without reading
    any stack arguments. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Procedure
  SelectTerms SelectRep SelectRuntime SelectGenericSend PacketRoot.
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

(** A caller supplies machine words in registers and on the stack.
    Their widths give the IR its initial argument bounds. The typing
    invariant then supplies the operands that instruction selection
    needs at every reachable point of this call. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld
  LocatedAllocation LocatedTyped Gimso SelectRep SelectDriver.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

(** Both a register read and a stack read deliver a 64-bit word. *)
Lemma incoming_range w loc x : incoming w loc = Some x -> 0 <= x < 2^64.
Proof.
  destruct loc; cbn [incoming]; try discriminate.
  - destruct (Amd64Asm.sized_register _ _) eqn:R; [|discriminate].
    intros [= <-]. apply get_reg_range.
  - intros [= <-]. apply read_at_range.
Qed.

(** The fast entry takes one word for an integer and two for a
    pointer. Only the address word contributes to the pointer bound. *)
Lemma argument_bounds w ps xs ls : arguments w ps xs ls ->
  pointer_arguments xs /\
  Forall2 (fun k x => canonical k x /\ match x with WLimit _ _ => False | _ => True end)
    (map fst ps) xs.
Proof.
  revert xs ls. induction ps as [|[k n] ps IH]; intros [|x xs] ls H; try contradiction; try solve [destruct k; contradiction].
  - split; constructor.
  - destruct k,x,ls as [|loc ls]; try contradiction.
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A].
      destruct (incoming _ _) eqn:E; [|discriminate]. injection X as <-.
      split; constructor; [exact I|exact P|split; [apply wrap_range|exact I]|exact A].
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A].
      split; constructor; [exact I|exact P|split; [exact (incoming_range _ _ _ X)|exact I]|exact A].
    + destruct ls; [contradiction|]. destruct H as (X & _ & Rest). destruct (IH _ _ Rest) as [P A].
      split; constructor; [exact (incoming_range _ _ _ X)|exact P|now split|exact A].
Qed.

(** The entry conditions discharge the typing premise of the selection
    driver. The proof works for every fuel value, including the negative
    value that the driver uses for unbounded execution. *)
Theorem typed_call w md : validated md ->
  forall ge c fuel init first,
  environment_of md ge -> SelectRuntime.ready w md c ->
  canonical_environment ge -> canonical_memory (call_memory c) -> fuel < 0 ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, reachable ge init state -> typed_operands md (c_frame state).
Proof.
  intros V ge c fuel init first G Ready Env Mem _ Start.
  destruct (SelectRuntime.ready_file _ _ _ Ready) as [(M & spec & entry & _ & _ & _ & _ & _ & _ & _ & Args) _].
  destruct (argument_bounds _ _ _ _ Args) as [Ptr A].
  apply (typed_run md ge _ _ _ fuel init V (proj1 G) M Env Mem Ptr).
  - unfold canonical_args. pose proof (Forall2_length A) as Len. rewrite length_map in Len.
    rewrite firstn_all2; [exact A|now rewrite Len].
  - destruct Start as (fr & st & F & _ & Init & _). now exists fr.
Qed.

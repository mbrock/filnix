(** A caller supplies machine words in registers and on the stack.
    Their widths give the IR its initial argument bounds. The typing
    invariant then supplies the operands that instruction selection
    needs at every reachable point of this call. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld
  Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedTyped Gimso SelectRep SelectDriver.
From Backend Require SelectRuntime LocatedBindings LocatedSharedCaps.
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
Lemma argument_bounds {T} w ps xs ls : arguments T w ps xs ls ->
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
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A]. unfold incoming_float in X.
      match type of X with context [option_map _ ?v] => destruct v end; [|discriminate]. injection X as <-.
      split; constructor; [exact I|exact P|split; [apply wrap_range|exact I]|exact A].
    + destruct H as [X Rest]. destruct (IH _ _ Rest) as [P A]. unfold incoming_float in X.
      match type of X with context [option_map _ ?v] => destruct v end; [|discriminate]. injection X as <-.
      split; constructor; [exact I|exact P|split; [apply wrap_range|exact I]|exact A].
Qed.

(** The argument bounds hold at entry. The IR preserves the types of
    the bindings as execution passes from one function to another. *)
Theorem bindings_call w md : validated md ->
  forall ge c fuel init first,
  program_environment md ge -> SelectRuntime.ready w md c ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, reachable ge init state -> LocatedBindings.state_form md state.
Proof.
  intros V ge c fuel init first [G Env] Ready Start.
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [(M & spec & entry & _ & _ & _ & _ & _ & _ & _ & Args) _].
  destruct (argument_bounds _ _ _ _ Args) as [Ptr A].
  apply (bindings_run md ge _ _ _ fuel init V G M Env (SelectRuntime.initial_bytes w md c Ready) Ptr).
  - unfold canonical_args. pose proof (Forall2_length A) as Len. rewrite length_map in Len.
    rewrite firstn_all2; [exact A|now rewrite Len].
  - destruct Start as (fr & st & F & _ & Init & _). now exists fr.
Qed.

(** If the caller supplies values of the right types, each instruction
    can rely on the types of its operands. The selector uses this fact
    for runs with no limit on the number of steps. *)
Theorem typed_call w md : validated md ->
  forall ge c fuel init first,
  program_environment md ge -> SelectRuntime.ready w md c -> fuel < 0 ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first ->
  forall state, reachable ge init state -> typed_operands md (c_frame state).
Proof.
  intros V ge c fuel init first Env Ready _ Start state Run. apply state_operands; [exact V|].
  exact (bindings_call w md V ge c fuel init first Env Ready Start state Run).
Qed.

(** A pointer that the function will use later can survive several
    instructions without appearing among their operands. The IR still
    binds its name, and the allocator keeps both words readable. *)
Theorem needed_pointer w md ge c l state n :
  let fr := lc_frame l in let f := lf_fn fr in
  validated md -> plain_module md -> program_environment md ge -> SelectRuntime.ready w md c ->
  LocatedLive.invariant needed (layout_of md) md state l ->
  (exists fuel init first, starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
    reachable ge init state) ->
  In (n,P) (function_temps f) -> needed f (lf_at fr) n ->
  exists p, read_temp (lo_place (layout_of md) f) (lf_store fr) n P = Some (WPtr p).
Proof.
  intros fr f V Plain Env Ready Link (fuel & init & first & Start & Run). subst f fr.
  pose proof (bindings_call w md V ge c fuel init first Env Ready Start state Run) as Form.
  destruct Link as [f e st ls why pt cs ds m z D M Stack R Cov Agree].
  destruct Form as (_ & _ & Bound & E & Entry & Present). cbn [lc_frame lf_fn lf_store lf_at fr_env fr_fn fr_at c_frame] in *.
  intros Class Need. pose proof (LocatedSharedCaps.needed_ready md f pt n V M (Plain f M) Need) as Known.
  specialize (Present n (Known _ Entry)). specialize (Agree n (conj (Known _ R) Need)).
  destruct (lookup n e) as [x|] eqn:X; [|contradiction]. specialize (Bound n P x Class X).
  destruct x as [|p|]; try contradiction. exists p. rewrite Agree. symmetry. apply view_read.
  - unfold layout_of. rewrite allocated_inventory. exact (in_map fst _ _ Class).
  - intros k K. unfold layout_of in K. rewrite allocated_inventory in K.
    now rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V M) K Class).
Qed.

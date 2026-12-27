(** A heap access that follows its own [[check]] can use
    a scalar move, an extended precision instruction, a
    pointer protocol or an atomic helper. We determine which
    case applies from the actual instruction that fusion
    selected and the types that the validator accepted. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Regs Amd64Word Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopOperand Amd64LoopAccess
  Amd64LoopAttempt Amd64NativeReuseSetup Amd64NativeReuse Amd64AtomicAttempt
  Amd64StackAtomic Amd64NativeAtomic Amd64ScalarMove Amd64LocalAccessKinds
  Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry Amd64PointerReadAttempt
  Amd64PointerStoreAttemptWrite Amd64PointerStoreAttempt Amd64StaticUsesMappedX87
  Amd64StaticUsesMappedReuse.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Cases accepted by the validator

    The result class of a [[cas]] selects either an integer
    comparison or the atomic pointer helper. The effects on
    pointer loads and stores distinguish the ordinary protocol
    from calls to the runtime. *)

Inductive heap_family : access -> access_type -> rights -> Prop :=
| HeapScalar ac x need z :
    scalar_payload ac = Some z -> integer_kind ac = Some (x,need) ->
    heap_family ac x need
| HeapExtended ac x need :
    extended_payload ac x need -> heap_family ac x need
| HeapRead d p : heap_family (ALoadPointer d 0 load_effects p) XPtr Read
| HeapWrite v p : heap_family (AStorePointer 0 v (AtValue p) store_effects) XPtr Write
| HeapAtomic ac x need :
    payload_kind ac = Some (x,need) ->
    (forall setup, exists moves name addr lower,
      atomic_call setup ac moves name addr lower) ->
    heap_family ac x need.

Local Lemma scalar_load md defs d k t q p :
  valid_inst md defs (Let d k (RawLoad t 0) [Tmp q]) = true ->
  heap_family (ALoad d k t 0 p) (XLoad t) Read.
Proof.
  intro Valid.
  pose proof (Amd64LocalAccessKinds.valid_local_load _ _ _ _ _ _ p Valid) as Local.
  inversion Local; subst.
  - eapply HeapScalar; eassumption.
  - apply HeapExtended. constructor.
Qed.

Local Lemma scalar_store md defs w v q p :
  valid_inst md defs (RawStore w 0 v (Tmp q)) = true ->
  heap_family (AStore w 0 v p) (XWidth w) Write.
Proof.
  intro Valid.
  pose proof (Amd64LocalAccessKinds.valid_local_store _ _ _ _ _ p Valid) as Local.
  inversion Local; subst.
  - eapply HeapScalar; eassumption.
  - apply HeapExtended. constructor.
Qed.

Local Lemma compare_exchange md defs d k t q p e v :
  valid_inst md defs (Let d k (RawCas t 0) [Tmp q;e;v]) = true ->
  heap_family (ACas d k t 0 p e v) (XCas t) Write.
Proof.
  intro Valid.
  assert (Typed : op_result_ok (RawCas t 0) k = true).
  { destruct k; cbn [valid_inst] in Valid; rewrite !andb_true_iff in Valid; tauto. }
  destruct t as [| |[]], k; try discriminate Typed;
    try solve [eapply HeapScalar; reflexivity].
  apply HeapAtomic; [reflexivity|]. intro moves. do 4 eexists. constructor.
Qed.

Lemma effects_equal es expected :
  effects_eqb es expected = true -> es = expected.
Proof.
  unfold effects_eqb. revert expected.
  induction es as [|e es IH]; intros [|x xs] Eq; try discriminate; [reflexivity|].
  cbn [length combine forallb fst snd] in Eq. rewrite !andb_true_iff, Nat.eqb_eq in Eq.
  destruct Eq as (Len & Same & Rest). f_equal.
  - destruct e,x; reflexivity || discriminate.
  - apply IH. rewrite andb_true_iff, Nat.eqb_eq. split; [lia|exact Rest].
Qed.

Lemma selected_heap_family md defs raw q p ac x need :
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  valid_inst md defs raw = true ->
  heap_family ac x need.
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t eqn:?; try discriminate
  end; intros Found Raw Valid; injection Found as <-; try discriminate Raw;
    injection Raw as _ <- -> <-.
  all: first [exact (scalar_load _ _ _ _ _ _ _ Valid)
             |exact (scalar_store _ _ _ _ _ _ Valid)
             |exact (compare_exchange _ _ _ _ _ _ _ _ _ Valid)
             |match goal with
              | H : name_eqb _ _ && (_ || _) = true |- _ =>
                apply andb_true_iff in H as [_ Effects];
                apply orb_true_iff in Effects as [Normal|Atomic];
                [apply effects_equal in Normal; subst; first [apply HeapRead|apply HeapWrite]
                |apply effects_equal in Atomic; subst; apply HeapAtomic; [reflexivity|];
                 intro setup; do 4 eexists; constructor]
              end].
Qed.

(** ## The selected instructions

    A memory move has a decoded operand. A pointer read
    starts a lookup in the [[aux|shadow array]], and a
    pointer store starts by ensuring that the array exists.
    For an atomic helper the setup ends at the call itself. *)

Definition setup_for em :=
  match em with ReuseAllocated rc => native_setup rc | ReuseStack cx => stack_setup cx end.

Inductive heap_at_line code first em b i : access -> access_type -> rights -> Prop :=
| ScalarHeapLine ac x need z l :
    scalar_payload ac = Some z -> integer_kind ac = Some (x,need) ->
    nth_error code (first + reuse_moves em ac) = Some l ->
    decoded_payload l = Some (z,mkAddress (payload_register ac) 0) ->
    heap_at_line code first em b i ac x need
| ExtendedHeapLine ac x need :
    extended_payload ac x need -> extended_at code first em ac x need ->
    heap_at_line code first em b i ac x need
| ReadHeapLine d p :
    placed_at code first (read_region (reuse_context em) b (decimal i)) ->
    heap_at_line code first em b i (ALoadPointer d 0 load_effects p) XPtr Read
| WriteHeapLine v p :
    placed_at code first (store_lines em b (decimal i) p v) ->
    placed_at code first (prepare_store em b (decimal i) p v) ->
    heap_at_line code first em b i (AStorePointer 0 v (AtValue p) store_effects) XPtr Write
| AtomicHeapLine ac x need moves name addr lower :
    payload_kind ac = Some (x,need) ->
    atomic_call (setup_for em) ac moves name addr lower ->
    placed_at code first moves ->
    nth_error code (first + List.length moves) = Some (ins0 "call" [plt name]) ->
    heap_at_line code first em b i ac x need.

Theorem transfers_at_heap code first em b i ac x need :
  heap_family ac x need -> placed_at code first (reuse_body em b i ac) ->
  heap_at_line code first em b i ac x need.
Proof.
  intros Family Body. destruct Family as
    [ac x need z Width Kind|ac x need Ext|d p|v p|ac x need Kind Calls].
  - destruct (scalar_layout em b i ac z Width)
      as (moves & op & suffix & args & rest & Layout & Length & _ & _ & Decoded).
    eapply ScalarHeapLine; [exact Width|exact Kind| |exact Decoded].
    rewrite Layout in Body. rewrite <- Length. exact (proj2 (placed_setup _ _ _ _ _ Body)).
  - apply ExtendedHeapLine; [exact Ext|]. exact (extended_body _ _ _ _ _ _ _ _ Ext Body).
  - apply ReadHeapLine. destruct em as [rc|cx].
    + exact (region_prefix code first (rc_cx rc) b (decimal i)
        (ins "mov" "q" [reg "rsi"; reg "rcx"] :: rflight_store rc d) Body).
    + exact (region_prefix code first cx b (decimal i)
        (ins "mov" "q" [reg "rsi"; reg "rcx"] :: flight_store cx d) Body).
  - unfold reuse_body in Body. rewrite (store_emission em b (decimal i) p v 0) in Body.
    apply WriteHeapLine; [exact Body|]. unfold store_lines in Body.
    exact (proj1 (placed_split _ _ _ _ Body)).
  - destruct (Calls (setup_for em)) as (moves & name & addr & lower & Call).
    assert (Layout : call_layout (setup_for em) ac (reuse_body em b i ac)).
    { destruct em; [apply native_call_layout|apply stack_call_layout]. }
    destruct (Layout _ _ _ _ Call) as (rest & Eq & _). rewrite Eq in Body.
    destruct (placed_setup _ _ _ _ _ Body) as [Setup At].
    exact (AtomicHeapLine _ _ _ _ _ _ _ _ _ _ _ _ Kind Call Setup At).
Qed.

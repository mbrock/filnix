(** An extended floating value occupies ten bytes. The local
    load pushes those bytes onto the x87 stack. The store
    pops one value and writes it through the checked address.

    To store an immediate, the emitter first assembles the
    value below the stack pointer. We include those scratch
    bytes in the stack when proving that the rest of memory
    is unchanged. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64Frame Amd64LoopGuard
  Amd64LoopAttempt Amd64NativeReuseSetup Amd64LocalAccess Amd64LocalAccessLayout
  Amd64LocalAccessGuard Amd64LocalAccessOperand Amd64LocalAccessKinds
  Amd64LocalAccessPreserve Amd64LocalAccessAttempts Amd64StaticUsesMappedX87
  Amd64X87 Amd64X87Setup Amd64X87Operand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The ten-byte transfer

    The setup can use the data register. It preserves the
    accumulator that holds the payload address. The transfer
    therefore uses the address computed by the local check. *)

Definition scratch_below em w :=
  16 <= get_reg S64 RSP w <= slot_address (cx_size (reuse_context em)) w.

Lemma local_x87_protected rt h em id ac obj off n al need w v :
  let p := local_target obj LocalPayload off w in
  let l := local_extended_line need in
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_frame (reuse_context em) w ->
  local_in_bounds (reuse_context em) obj LocalPayload off n al w ->
  10 <= n -> extended_ready em ac w v ->
  extended_transfer rt h v need p ->
  (forall action t, procedure_step rt h l v = Some (action,t) ->
    local_preserved em id obj w v t) /\
  (scratch_below em w ->
    protected_attempt_from rt h l em id obj w v (get_reg S64 RSP w - 16)).
Proof.
  intros p l Layout Found Frame Inside Width Setup Exact.
  destruct Inside as (_ & Start & End & _).
  assert (Changes : forall action t, procedure_step rt h l v = Some (action,t) ->
      local_changes obj w v t).
  { intros action t Step a Outside.
    destruct (proj2 (proj2 Exact) _ _ Step) as (_ & _ & _ & Change).
    apply Change. specialize (Outside LocalPayload).
    unfold p. cbn zeta in Outside. lia. }
  split.
  - intros action t Step. apply local_changes_preserve;
      [exact Layout|exact Found|exact Frame|exact (Changes _ _ Step)].
  - intros [Room Low].
    assert (Scratch : forall a,
        a < get_reg S64 RSP w - 16 \/ slot_address (cx_size (reuse_context em)) w <= a ->
        bytes v a = bytes w a).
    { intros a Range. apply (extended_scratch _ _ _ _ Setup Room). lia. }
    split.
    + apply local_changes_preserve_from; [exact Layout|exact Found|exact Frame|lia|].
      intros a Range _. exact (Scratch a Range).
    + intros action t Step. apply local_changes_preserve_from;
        [exact Layout|exact Found|exact Frame|lia|].
      intros a Range Outside. rewrite (Changes _ _ Step a Outside). exact (Scratch a Range).
Qed.

(** ## Reaching the operand

    We recover the start of this visit from the setup lines.
    Even when the x87 stack cannot accept the transfer, the
    operand is the checked payload address. *)

Definition local_extended_attempts rt hs entry code s first em id ac obj off n al need :=
  let pos := extended_pc first em ac in
  let l := local_extended_line need in
  forall k v, arrives rt hs entry code s k pos v ->
  exists tick w,
    let p := local_target obj LocalPayload off w in
    k = (tick + List.length (local_extended_setup em ac))%nat /\
    arrives rt hs entry code s tick first w /\
    local_ready obj off n al w /\ extended_ready em ac w v /\
    extended_transfer rt (hs k pos) v need p /\
    (local_frame (reuse_context em) w ->
      local_in_bounds (reuse_context em) obj LocalPayload off n al w /\
      x87_mapped p v = true /\
      (forall action t, procedure_step rt (hs k pos) l v = Some (action,t) ->
        local_preserved em id obj w v t) /\
      (scratch_below em w ->
        protected_attempt_from rt (hs k pos) l em id obj w v (get_reg S64 RSP w - 16))).

Theorem protected_extended rt hs entry code s first em id ac obj off n al x need :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_parameters off n al -> 10 <= n ->
  extended_payload ac x need -> extended_at code first em ac x need ->
  local_entries rt hs entry code s first obj off n al ->
  local_extended_attempts rt hs entry code s first em id ac obj off n al need.
Proof.
  intros Layout Found Params Width Extended Here Entries.
  unfold local_extended_attempts. set (pos := extended_pc first em ac). intros k v Seen.
  destruct (extended_arrival _ _ _ _ _ _ _ _ _ _ _ _ Extended Here Seen)
    as (tick & w & Count & Start & Setup).
  pose proof (Entries _ _ Start) as Ready.
  assert (Address : get_reg S64 RAX v = local_target obj LocalPayload off w).
  { rewrite (extended_register _ _ _ _ Setup RAX ltac:(discriminate)).
    exact (proj1 (proj2 Ready)). }
  pose proof (extended_step rt (hs k pos) v need) as Transfer. rewrite Address in Transfer.
  exists tick,w. cbn zeta.
  split; [exact Count|]. split; [exact Start|]. split; [exact Ready|].
  split; [exact Setup|]. split; [exact Transfer|]. intro Frame.
  pose proof (isolated_bounds _ _ _ Layout Found) as Bounds.
  pose proof (local_target_bounds _ _ LocalPayload _ _ _ _ Params (proj1 Ready) Bounds Frame)
    as Inside.
  split; [exact Inside|]. split.
  - apply x87_mapped_spec. intros j Range. rewrite (extended_mapping _ _ _ _ Setup).
    destruct Inside as (_ & _ & _ & _ & _ & _ & Mapped). apply Mapped. lia.
  - exact (local_x87_protected _ _ _ _ _ _ _ _ _ _ _ _
      Layout Found Frame Inside Width Setup Transfer).
Qed.

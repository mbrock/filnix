(** A local pointer store writes its [[lower]] word before
    its address word. If the second instruction faults, the
    first store has already changed memory. We prove that
    every visit preserves unrelated bytes up to the attempt
    and after any successful transfer. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Frame Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64LoopOperand
  Amd64NativeReuseSetup Amd64NativeReuse Amd64ScalarMove
  Amd64LocalAccess Amd64LocalAccessLayout Amd64LocalAccessGuard
  Amd64LocalAccessOperand Amd64LocalAccessPointer Amd64LocalAccessPreserve.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The prefix of a pointer store

    A visit to the first word starts with the original memory.
    At the second word we can reconstruct the exact write to
    the shadow array. Its extent follows from the same check. *)

Lemma local_prior_changes em id src area obj off n al w v :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_parameters off n al -> 8 <= n ->
  local_ready obj off n al w ->
  local_frame (reuse_context em) w ->
  local_prior_word em src area w v ->
  local_changes obj w w v.
Proof.
  intros Layout Found Params Width [Pass [_ Shadow]] Frame Prior a Outside.
  destruct area; [|now rewrite (proj1 Prior)].
  destruct src as [x|]; [|now rewrite (proj1 Prior)].
  destruct Prior as (root & _ & Bytes). rewrite Bytes, Shadow.
  pose proof (isolated_bounds _ _ _ Layout Found) as Bounds.
  destruct (local_target_bounds _ _ LocalShadow _ _ _ _ Params Pass Bounds Frame)
    as (_ & Start & End & _).
  specialize (Outside LocalShadow). cbn zeta in Outside.
  apply write_bytes_outside. change (Z.of_nat (size_bytes S64)) with 8. lia.
Qed.

Definition protected_attempt_from rt h l em id obj w v low :=
  local_preserved_from em id obj w w v low /\
  forall action t, procedure_step rt h l v = Some (action,t) ->
    local_preserved_from em id obj w w t low.

Definition protected_attempt rt h l em id obj w v :=
  protected_attempt_from rt h l em id obj w v (slot_address (cx_size (reuse_context em)) w).

Lemma local_preserved_attempt rt h l em id obj area off n al x need w v z addr :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_frame (reuse_context em) w ->
  local_changes obj w w v ->
  local_transfer rt h l (reuse_context em) obj area off n al x need w v z addr ->
  protected_attempt rt h l em id obj w v.
Proof.
  intros Layout Found Frame Prior Transfer. split.
  - exact (local_changes_preserve _ _ _ _ _ _ Layout Found Frame Prior).
  - intros action t Step. apply local_changes_preserve; [exact Layout|exact Found|exact Frame|].
    intros a Outside. transitivity (bytes v a); [|exact (Prior a Outside)].
    exact (local_transfer_changes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Transfer Frame Step a Outside).
Qed.

(** ## A visit to the selected operand

    We identify the actual instruction and recover the start
    of this visit from its position. The transfer records the
    address, width, mapping and effects of that instruction. *)

Local Open Scope nat_scope.

Definition protected_line rt hs entry code s first em id obj area off n al x need
    count l z addr :=
  let pc := first + count in
  nth_error code pc = Some l /\
  forall k v, arrives rt hs entry code s k pc v ->
    exists tick w,
      k = tick + count /\ arrives rt hs entry code s tick first w /\
      local_transfer rt (hs k pc) l (reuse_context em) obj area off n al x need w v z addr /\
      (local_frame (reuse_context em) w -> protected_attempt rt (hs k pc) l em id obj w v).

Theorem protected_scalar rt hs entry code s first em id ac obj off n al x need z l :
  let count := reuse_moves em ac in
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  scalar_payload ac = Some z ->
  nth_error code (first + count) = Some l ->
  local_scalar_attempts rt hs entry code s first em ac obj off n al x need ->
  protected_line rt hs entry code s first em id obj LocalPayload off n al x need
    count l z (mkAddress (payload_register ac) 0).
Proof.
  intros count Layout Found Width At Attempts. split; [exact At|].
  intros k v Seen. destruct (Attempts _ _ _ Width Seen)
    as (Bound & w & op & Start & Line & Same & Transfer).
  fold count in Bound, Start, Line, Transfer. rewrite At in Line. injection Line as <-.
  exists (k-count),w. split; [lia|]. split; [exact Start|]. split; [exact Transfer|].
  intro Frame. eapply local_preserved_attempt;
    [exact Layout|exact Found|exact Frame| |exact Transfer].
  intros a _. now rewrite Same.
Qed.

Theorem protected_pointer rt hs entry code s first em id src obj off n al :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_parameters off n al -> (8 <= n)%Z ->
  local_pointer_attempts rt hs entry code s first em src obj off n al ->
  forall area,
    protected_line rt hs entry code s first em id obj area off n al Validate.XPtr
      (local_mode src) (local_word_offset em src area) (local_word_line src area)
      S64 (local_word_address area).
Proof.
  intros Layout Found Params Width Attempts area. split; [exact (proj1 (Attempts area))|].
  intros k v Seen.
  destruct (proj2 (Attempts area) _ _ Seen) as (Bound & _ & w & Start & Prior & Transfer).
  exists (k - local_word_offset em src area),w. split; [lia|].
  split; [exact Start|]. split; [exact Transfer|]. intro Frame.
  eapply local_preserved_attempt; [exact Layout|exact Found|exact Frame| |exact Transfer].
  destruct Transfer as (_ & _ & _ & _ & Ready & _).
  exact (local_prior_changes _ _ _ _ _ _ _ _ _ _ Layout Found Params Width Ready Frame Prior).
Qed.

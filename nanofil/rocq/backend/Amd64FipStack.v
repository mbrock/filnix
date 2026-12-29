(** A direct call pushes a return address below the live
    stack pointer. The callee can reuse scratch bytes below
    this word. It must leave the caller's live words alone.

    We reserve an interval for the entire stack. A bound on
    simultaneous activations gives the space required below
    each frame. It places no limit on loops or on calls that
    return before another call starts. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64Poll Amd64NativeHeader Amd64NativeHeap Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64AuditCheck Amd64AuditBytes
  Amd64AuditABI.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Space for nested frames

    Each declared depth includes the saved base pointer and
    sixteen scratch bytes below the live frame. We first
    reserve space independently of the registers that carry
    a [[capability]] into the procedure. *)

Definition scalar_bounds depth := CallBounds depth [].
Definition live_delta depth := 16 - depth.

Record stack_area := StackArea {
  floor : Z;
  ceiling : Z;
  stride : Z
}.

Record reserved area depth n w : Prop := {
  placed : well_placed (scalar_bounds depth) w;
  in_space : 0 <= floor area /\ ceiling area <= size_modulus S64;
  frame_size : 24 <= depth <= stride area;
  frame_alignment : depth mod 16 = 8;
  entry_alignment : sp w mod 16 = 8;
  room_below : floor area + Z.of_nat n * stride area <= sp w - depth;
  room_above : sp w + 8 <= ceiling area;
  thread_outside : thread w + 24 <= floor area \/ ceiling area <= thread w;
  heap_outside : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    Z.max (addr b) (r_end obj) <= floor area \/ ceiling area <= addr b - 16
}.

Lemma frame_floor area depth n w :
  reserved area depth n w -> floor area <= sp w - depth.
Proof.
  intros Layout. pose proof (room_below _ _ _ _ Layout).
  pose proof (frame_size _ _ _ _ Layout). nia.
Qed.

Definition older area w v :=
  forall x, sp w <= x < ceiling area -> bytes v x = bytes (initial w) x.

(** A rooted procedure also has to justify every incoming
    lower word against the same objects as its caller. The
    scalar case makes this obligation trivial. *)

Definition rooted_stack area a n w :=
  reserved area (stack_depth a) n w /\ well_placed a w.

Lemma scalar_stack area depth n w :
  reserved area depth n w -> rooted_stack area (scalar_bounds depth) n w.
Proof. intros Layout. split; [exact Layout|exact (placed _ _ _ _ Layout)]. Qed.

Definition rooted_result area a w target t :=
  restored a w target t /\ older area w t.

Definition call_result area depth := rooted_result area (scalar_bounds depth).

(** ## Polling within the stack interval

    A poll can change caller-saved registers and thread data.
    We require the helper to preserve heap objects, their
    headers and every byte in the reserved stack interval.
    These requirements apply to each activation. *)

Definition stack_poll area w rt :=
  forall v t, get_reg S64 RDI v = thread w ->
    call_helper rt poll_helper v = Some t ->
    kept_regs v t caller_saved /\ same_headers (objects w) v t /\
    (forall x, floor area <= x < ceiling area -> bytes t x = bytes v x) /\
    forall b obj, object_region b (m_regions (objects w)) = Some obj ->
      forall x, addr b <= x < r_end obj -> bytes t x = bytes v x.

Theorem rooted_poll area a n w rt :
  reserved area (stack_depth a) n w -> stack_poll area w rt ->
  poll_contract a w rt.
Proof.
  intros Layout Contract v t Thread Done.
  destruct (Contract _ _ Thread Done) as (Saved & Headers & Frame & Objects).
  pose proof (room_above _ _ _ _ Layout). pose proof (frame_floor _ _ _ _ Layout).
  pose proof (frame_size _ _ _ _ Layout).
  split; [exact Saved|]. split.
  - constructor; [exact Headers| |].
    + intros x Range. apply Frame. lia.
    + intros b obj Found _. exact (Objects _ _ Found).
  - intros x Range. apply Frame. lia.
Qed.

Theorem ordinary_poll area depth n w rt :
  reserved area depth n w -> stack_poll area w rt ->
  poll_contract (scalar_bounds depth) w rt.
Proof. apply (rooted_poll area (scalar_bounds depth) n w rt). Qed.

Lemma rooted_protected area a n w rt x :
  rooted_stack area a n w -> stack_poll area w rt ->
  sp w <= x < ceiling area ->
  outside_writes a w x /\ outside_poll w rt x.
Proof.
  intros [Layout Fit] Contract Bound.
  pose proof (frame_floor _ _ _ _ Layout).
  pose proof (frame_size _ _ _ _ Layout). split.
  - apply caller_byte_outside; [exact Fit|].
    split; [lia|]. split; [pose proof (thread_outside _ _ _ _ Layout); lia|].
    intros r obj Root _ Found. pose proof (root_address _ _ _ Fit Root). pose proof (heap_outside _ _ _ _ Layout _ _ Found). lia.
  - intros v t Thread Done. destruct (Contract _ _ Thread Done) as (_ & _ & Frame & _).
    apply Frame. lia.
Qed.

Lemma older_protected area depth n w rt x :
  reserved area depth n w -> stack_poll area w rt ->
  sp w <= x < ceiling area ->
  outside_writes (scalar_bounds depth) w x /\ outside_poll w rt x.
Proof.
  intros Layout. exact (rooted_protected _ _ _ _ _ _ (scalar_stack _ _ _ _ Layout)).
Qed.

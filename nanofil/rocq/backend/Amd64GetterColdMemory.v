(** We identify which bytes a caller needs after
    a cold [[getter]] call. The runtime can replace
    an origin in the caller's frame. We protect
    tracked live slots and suspended frames instead
    of assuming that every frame byte is unchanged.

    We keep the ordinary policy for object headers
    and unwritable objects. The runtime must meet
    that policy whenever a helper returns. We prove
    the obligations for the pushes in the emitted
    assembly here. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditState Amd64AuditClaims Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64FipStack Amd64FipPush Amd64FipFacts
  Amd64GetterLayout Amd64GetterCold Amd64GetterColdPath Amd64GetterColdABI.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Protected bytes

    A slot can survive only if it lies above the
    caller's current stack pointer. The older frames
    extend from the caller's original stack pointer
    to the end of the reservation. *)

Definition needed area a w k x :=
  sp w <= x < ceiling area \/
  exists d o i, In (d,o) (slots (live_facts (stack_depth a) k)) /\
    0 <= i < 8 /\ x = sp w + d + i.

Definition caller_effect area a w k v t :=
  preserves a w v t /\ forall x, needed area a w k x -> bytes t x = bytes v x.

Lemma effect_same area a w k v t :
  mapped t = mapped v -> bytes t = bytes v -> caller_effect area a w k v t.
Proof.
  intros Map Bytes. split; [now apply preserves_same|]. intros x Need. now rewrite Bytes.
Qed.

Lemma effect_trans area a w k v t u :
  caller_effect area a w k v t -> caller_effect area a w k t u ->
  caller_effect area a w k v u.
Proof.
  intros [First Bytes] [Second Keep]. split.
  - exact (preserves_trans _ _ _ _ _ First Second).
  - intros x Need. rewrite (Keep x Need). now apply Bytes.
Qed.

Lemma live_above area a n w k v x :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  needed area a w k x -> get_reg S64 RSP v <= x.
Proof.
  intros [Layout _] [_ SP] [Old|(d & o & i & Slot & Byte & ->)].
  - pose proof (frame_size _ _ _ _ Layout). unfold live_delta in SP. lia.
  - pose proof (proj2 (live_slot _ _ _ _ Slot)). lia.
Qed.

(** ## The two pushes

    The live stack pointer leaves sixteen bytes
    of scratch space. The direct call uses the
    upper word and the getter uses the lower word. *)

Lemma scratch_words area a n w v address :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  16 <= get_reg S64 RSP v /\
  push_at v = get_reg S64 RSP v - 8 /\
  push_at (pushed v address) = get_reg S64 RSP v - 16 /\
  allowed a w (push_at (pushed v address)) 8 Write.
Proof.
  intros [Layout Fit] Ready.
  pose proof (active_stack _ _ _ Ready) as Stack. unfold live_delta in Stack.
  pose proof (frame_size _ _ _ _ Layout). pose proof (stack_extent _ _ Fit).
  pose proof (save_below v ltac:(lia)) as Below.
  assert (SP : get_reg S64 RSP (pushed v address) = push_at v)
    by exact (push_stack w v address).
  pose proof (save_below (pushed v address) ltac:(lia)).
  split; [lia|]. split; [lia|]. split; [lia|]. apply InStack; intros; lia.
Qed.

Lemma arguments_effect area a n w k v address gp base h :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  caller_effect area a w k v (init_arguments gp base (pushed v address) h).
Proof.
  intros Layout Ready.
  destruct (scratch_words _ _ _ _ _ address Layout Ready) as (_ & Upper & Lower & Grant).
  split.
  - eapply preserves_trans; [exact (rooted_push_preserves _ _ _ _ _ address Layout Ready)|].
    eapply preserves_write; [exact (proj2 Layout)|exact Grant|reflexivity|].
    intros x Outside. exact (push_outside (pushed v address)
      (get_reg S64 RBX (pushed v address)) x Outside).
  - intros x Need. pose proof (live_above _ _ _ _ _ _ _ Layout Ready Need).
    transitivity (bytes (pushed v address) x).
    + exact (push_outside (pushed v address) (get_reg S64 RBX (pushed v address))
        x ltac:(lia)).
    + apply push_outside. lia.
Qed.

(** ## The helper effects

    We require the runtime to preserve the
    protected bytes on each return. An abort
    creates no obligation for a continuation.
    The second helper need meet this condition
    only on a path that calls it. *)

Definition init_memory area a w k rt gp base s :=
  (forall h t, call_helper rt begin_name (init_arguments gp base s h) = Some t ->
     caller_effect area a w k (init_arguments gp base s h) t) /\
  (forall t h u, began rt gp base s t -> init_completed t = false ->
     call_helper rt end_name (finish_arguments t h) = Some u ->
     caller_effect area a w k (finish_arguments t h) u).

Lemma began_effect area a n w k v address rt gp base t :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  init_memory area a w k rt gp base (pushed v address) ->
  began rt gp base (pushed v address) t ->
  caller_effect area a w k v t.
Proof.
  intros Layout Ready [First _] [_ [h Call]].
  eapply effect_trans; [|exact (First h _ Call)]. eapply arguments_effect; eassumption.
Qed.

Lemma initialized_effect area a n w k v address rt gp base t :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  init_memory area a w k rt gp base (pushed v address) ->
  initialized rt gp base (pushed v address) t ->
  caller_effect area a w k v (slow_return base t).
Proof.
  intros Layout Ready Memory Init.
  assert (Kept : caller_effect area a w k v t).
  { destruct Init as [u h First Test|u (t & h & First & Test & End)].
    - eapply effect_trans; [exact (began_effect _ _ _ _ _ _ _ _ _ _ _ Layout Ready Memory First)|].
      apply effect_same; reflexivity.
    - eapply effect_trans; [|exact (proj2 Memory _ _ _ First Test End)].
      eapply effect_trans; [exact (began_effect _ _ _ _ _ _ _ _ _ _ _ Layout Ready Memory First)|].
      apply effect_same; reflexivity. }
  eapply effect_trans; [exact Kept|]. apply effect_same; reflexivity.
Qed.

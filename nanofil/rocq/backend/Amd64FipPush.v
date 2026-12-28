(** A direct call stores the return address at the word
    just below the caller's stack pointer. We show that
    the word is inside the reservation before testing its
    mapping. We then place the callee in the same interval. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64NativeHeader Amd64NativeHeap Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64AuditCheck Amd64AuditABI
  Amd64FipStack.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The return word

    The model stores the linked address of the continuation.
    The return instruction will have to read that exact word.
    A failed mapping check prevents entry into the callee. *)

Definition push_at v := wrap S64 (get_reg S64 RSP v - 8).

Definition pushed v address :=
  let p := push_at v in
  set_reg S64 RSP p (set_bytes (write_at S64 (bytes v) p address) v).

Definition child w v address :=
  World (pushed v address) (objects w) (read_only w) (authority w).

Record prepared depth w v : Prop := {
  active_thread : get_reg S64 RDI v = thread w;
  active_stack : get_reg S64 RSP v = sp w + live_delta depth
}.

Lemma push_stack w v address :
  sp (child w v address) = push_at v.
Proof.
  unfold sp, child, pushed. cbn [initial].
  rewrite get_set_reg_same by reflexivity. unfold push_at. apply wrap_wrap.
Qed.

Lemma push_read v address :
  read_at S64 (bytes (pushed v address)) (push_at v) = wrap S64 address.
Proof. unfold pushed. cbn [set_reg set_bytes bytes]. apply read_write_at_same. Qed.

Lemma push_outside v address x :
  x < push_at v \/ push_at v + 8 <= x ->
  bytes (pushed v address) x = bytes v x.
Proof.
  unfold pushed. cbn [set_reg set_bytes bytes write_at].
  apply write_bytes_outside.
Qed.

Theorem push_location area depth n w v :
  reserved area depth n w -> prepared depth w v ->
  push_at v = sp w - depth + 8 /\
  floor area <= push_at v /\ push_at v + 8 <= ceiling area /\
  allowed (scalar_bounds depth) w (push_at v) 8 Write.
Proof.
  intros Layout [_ At].
  pose proof (room_above _ _ _ _ Layout). pose proof (frame_floor _ _ _ _ Layout).
  pose proof (frame_size _ _ _ _ Layout). pose proof (in_space _ _ _ _ Layout).
  unfold push_at. rewrite At. unfold live_delta. rewrite wrap_small by lia.
  split; [lia|]. split; [lia|]. split; [lia|].
  apply InStack; cbn [stack_depth scalar_bounds]; intros; lia.
Qed.

Lemma rooted_push_location area a n w v :
  reserved area (stack_depth a) n w -> prepared (stack_depth a) w v ->
  allowed a w (push_at v) 8 Write.
Proof.
  intros Layout Ready. pose proof (frame_size _ _ _ _ Layout).
  destruct (push_location _ _ _ _ _ Layout Ready) as [P _].
  apply InStack; intros; lia.
Qed.

Lemma rooted_push_preserves area a n w v address :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  preserves a w v (pushed v address).
Proof.
  intros [Layout Fit] Ready.
  pose proof (rooted_push_location _ a _ _ _ Layout Ready) as Permission.
  apply (preserves_write _ _ _ _ _ _ Fit Permission); [reflexivity|apply push_outside].
Qed.

Lemma push_preserves area depth n w v address :
  reserved area depth n w -> prepared depth w v ->
  preserves (scalar_bounds depth) w v (pushed v address).
Proof.
  intros Layout. apply (rooted_push_preserves _ _ _ _ _ _ (scalar_stack _ _ _ _ Layout)).
Qed.

(** ## A callee gets a smaller budget

    The compiler aligns every frame. The push makes the
    new entry stack congruent to eight modulo sixteen.
    All objects and the thread remain outside the stack. *)

Lemma push_thread depth w v address :
  prepared depth w v -> thread (child w v address) = thread w.
Proof. intros [Thread _]. exact Thread. Qed.

Lemma push_poll area depth w v address rt :
  prepared depth w v -> stack_poll area w rt ->
  stack_poll area (child w v address) rt.
Proof.
  intros Ready Poll u t H. rewrite (push_thread _ _ _ _ Ready) in H.
  exact (Poll _ _ H).
Qed.

Theorem child_reserved_from area a callee n w v address :
  rooted_stack area a (S n) w -> prepared (stack_depth a) w v ->
  intact a w v ->
  24 <= callee <= stride area -> callee mod 16 = 8 ->
  reserved area callee n (child w v address).
Proof.
  intros [Layout Parent] Ready Safe Size Align.
  pose proof (push_thread _ _ _ address Ready) as Th.
  pose proof (push_stack w v address) as Stack.
  destruct (push_location _ _ _ _ _ Layout Ready) as (P & Lo & Hi & _).
  pose proof (in_space _ _ _ _ Layout) as Range.
  pose proof (room_below _ _ _ _ Layout) as Room.
  rewrite Nat2Z.inj_succ, Z.mul_succ_l in Room.
  assert (Free : floor area + Z.of_nat n * stride area <= sp (child w v address) - callee)
    by lia.
  assert (Begin : floor area <= sp (child w v address) - callee) by nia.
  assert (Aligned : sp (child w v address) mod 16 = 8).
  { rewrite Stack, P, Z.add_mod by lia. rewrite Zminus_mod.
    rewrite (entry_alignment _ _ _ _ Layout), (frame_alignment _ _ _ _ Layout). reflexivity. }
  constructor; try assumption; [|lia|rewrite Th; exact (thread_outside _ _ _ _ Layout)|
    exact (heap_outside _ _ _ _ Layout)].
  constructor.
  - cbn [stack_depth scalar_bounds]. lia.
  - lia.
  - rewrite Th. exact (thread_top _ _ Parent).
  - cbn [stack_depth scalar_bounds]. rewrite Th. pose proof (thread_outside _ _ _ _ Layout). lia.
  - cbn [stack_depth scalar_bounds]. intros b obj Found.
    pose proof (heap_outside _ _ _ _ Layout _ _ Found). lia.
  - rewrite Th. exact (threads_apart _ _ Parent).
  - exact (objects_apart _ _ Parent).
  - exact (small_objects _ _ Parent).
  - exact (intact_headers _ _ _ Parent
      (preserves_trans _ _ _ _ _ Safe (rooted_push_preserves _ a _ _ _ address (conj Layout Parent) Ready))).
  - intros r [].
Qed.


Theorem child_reserved area depth callee n w v address :
  reserved area depth (S n) w -> prepared depth w v ->
  intact (scalar_bounds depth) w v ->
  24 <= callee <= stride area -> callee mod 16 = 8 ->
  reserved area callee n (child w v address).
Proof.
  intros Layout. apply (child_reserved_from _ _ _ _ _ _ _ (scalar_stack _ _ _ _ Layout)).
Qed.

(** The callee may use a subset of the caller's roots.
    Each lower word must come from the corresponding
    incoming register. The address above it may change. *)

Definition forwards a b w u :=
  forall r, In r (root_registers b) ->
    In r (root_registers a) /\ root_word u r = root_word w r.

Lemma supply_roots a w :
  well_placed (scalar_bounds (stack_depth a)) w ->
  (forall r, In r (root_registers a) ->
    native_root (objects w) (read_only w) (root_word w r) (authority w r)) ->
  well_placed a w.
Proof. intros [] Roots. constructor; assumption. Qed.

Theorem rooted_child area a b n w v address :
  rooted_stack area a (S n) w -> prepared (stack_depth a) w v ->
  intact a w v -> forwards a b w (child w v address) ->
  24 <= stack_depth b <= stride area -> stack_depth b mod 16 = 8 ->
  rooted_stack area b n (child w v address).
Proof.
  intros Layout Ready Safe Pass Size Align.
  pose proof (child_reserved_from _ _ _ _ _ _ address Layout Ready Safe Size Align) as Child.
  split; [exact Child|]. apply supply_roots; [exact (placed _ _ _ _ Child)|].
  intros r Input. destruct (Pass _ Input) as [Old Same]. rewrite Same.
  exact (entry_roots _ _ (proj2 Layout) _ Old).
Qed.

(** ## Returning to the caller

    A callee may overwrite the scratch area below the call.
    Every byte from the old stack pointer up to the top of
    the reservation must survive. That includes all earlier
    return words and all live slots in suspended frames. *)

Record resumed area depth w v t : Prop := {
  resumed_registers : kept_regs v t caller_saved;
  resumed_memory : preserves (scalar_bounds depth) w v t;
  resumed_stack : forall x, get_reg S64 RSP v <= x < ceiling area ->
    bytes t x = bytes v x
}.

Record rooted_resumed area a w v t : Prop := {
  rooted_registers : kept_regs v t caller_saved;
  rooted_memory : preserves a w v t;
  rooted_bytes : forall x, get_reg S64 RSP v <= x < ceiling area ->
    bytes t x = bytes v x
}.

Lemma scalar_resumed area a w v t :
  resumed area (stack_depth a) w v t -> rooted_resumed area a w v t.
Proof.
  intros [Regs Mem Live]. constructor; [exact Regs| |exact Live].
  destruct Mem as [Headers Back Heap]. constructor; [exact Headers|exact Back|].
  intros b obj Found _. apply (Heap _ _ Found). intros r [].
Qed.

Theorem rooted_resume_summary area a n w v address callee target t :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  (forall r, In r (root_registers callee) -> In r (root_registers a)) ->
  rooted_result area callee (child w v address) target t ->
  target = wrap S64 address /\ rooted_resumed area a w v t.
Proof.
  intros [Layout Fit] Ready Subset [Result Older].
  pose proof (push_stack w v address) as Stack.
  destruct (push_location _ _ _ _ _ Layout Ready) as (P & _ & _ & _).
  destruct Result as [Memory Return SP Registers].
  pose proof (active_stack _ _ _ Ready) as Live.
  unfold live_delta in Live.
  assert (Kept : forall x, get_reg S64 RSP v <= x < ceiling area -> bytes t x = bytes v x).
  { intros x Bound. rewrite (Older x) by lia. apply push_outside. lia. }
  split.
  - rewrite Return, Stack. apply push_read.
  - constructor; [| |exact Kept].
    + intros r Protected. destruct (gpr_eqb r RSP) eqn:Same.
      * apply gpr_eqb_eq in Same as ->. rewrite SP, Stack, P.
        replace (sp w - stack_depth a + 8 + 8) with (get_reg S64 RSP v) by lia.
        apply wrap_small, get_reg_range.
      * assert (Diff : r <> RSP) by (intros ->; discriminate). rewrite Registers.
        -- unfold child, pushed. cbn [initial].
           rewrite get_set_reg_other by congruence. reflexivity.
        -- intros [Equal|Caller]; congruence.
    + eapply preserves_trans; [exact (rooted_push_preserves _ a _ _ _ address (conj Layout Fit) Ready)|].
      constructor.
      * exact (keep_headers _ _ _ _ Memory).
      * intros x Here. apply Older. pose proof (room_above _ _ _ _ Layout).
        pose proof (frame_size _ _ _ _ Layout). lia.
      * intros b obj Found Protected. apply (keep_unwritable _ _ _ _ Memory _ _ Found).
        intros r Input. exact (Protected _ (Subset _ Input)).
Qed.

Theorem resume_summary area depth n w v address callee target t :
  reserved area depth n w -> prepared depth w v ->
  call_result area callee (child w v address) target t ->
  target = wrap S64 address /\ resumed area depth w v t.
Proof.
  intros Layout Ready Done.
  destruct (rooted_resume_summary _ _ _ _ _ address (scalar_bounds callee) _ _
    (scalar_stack _ _ _ _ Layout) Ready (fun r H => H) Done) as [Target []].
  split; [exact Target|]. constructor; assumption.
Qed.

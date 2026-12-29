(** We give one object a name in the caller's
    proof. The name RAX denotes the address of the
    linked payload. It does not describe the actual
    entry register, whose value may be arbitrary.
    We discard that fact at entry.

    Only the [[getter]] call establishes the new
    register facts. We relate the logical name to
    the declaration through the linked header, and
    protect the cache throughout the caller. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64NativeHeader Amd64NativeHeap
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditTransfer
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditABI Amd64AuditBytes
  Amd64FipStack Amd64FipPush Amd64FipFacts Amd64GetterLayout Amd64GetterCache
  Amd64GetterCall.
Import ListNotations.
Local Open Scope Z_scope.

(** ## A linked object in a scalar caller

    The caller can receive arbitrary integer inputs.
    It has no incoming pointer roots. Its runtime
    supplies the cache and the object it names. *)

Definition getter_bounds depth := CallBounds depth [RAX].

Definition getter_world d base w :=
  World (set_reg S64 RAX base (initial w)) (objects w) (read_only w)
    (fun r => if gpr_eqb r RAX then object_cap (global_id base) (local_readonly d) else authority w r).

Record getter_input area depth n w d rt gp base : Prop := {
  getter_stack : reserved area depth n w;
  getter_region : object_region (global_id base) (m_regions (objects w)) = Some (local_region d base);
  getter_header : linked_header d base (initial w);
  getter_warm : warm_cache d rt gp base (initial w);
  getter_apart : separate_cache area gp;
  cache_thread : gp + 16 <= thread w \/ thread w + 24 <= gp;
  cache_heap : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    gp + 16 <= addr b - 16 \/ Z.max (addr b) (r_end obj) <= gp;
  cache_poll : forall x, gp <= x < gp + 16 -> outside_poll w rt x;
  getter_poll : stack_poll area w rt
}.

Section Input.
Context {area : stack_area} {depth : Z} {n : nat} {w : world}
        {d : local_data} {rt : linkage} {gp base : Z}.
Hypothesis Input : getter_input area depth n w d rt gp base.

Lemma getter_base : root_word (getter_world d base w) RAX = base.
Proof.
  unfold root_word, getter_world. cbn [initial]. rewrite get_set_reg_same by reflexivity.
  exact (proj1 (warm_value _ _ _ _ _ (getter_warm _ _ _ _ _ _ _ _ Input))).
Qed.

Lemma getter_readonly : read_only w (global_id base) = local_readonly d.
Proof.
  destruct Input as [Stack Region Header].
  pose proof (entry_headers _ _ (placed _ _ _ _ Stack) _ _ Region) as At.
  exact (proj2 (proj2 (global_shape _ _ _ _ _ Header At))).
Qed.

Lemma getter_placed :
  well_placed (getter_bounds depth) (getter_world d base w).
Proof.
  pose proof (placed _ _ _ _ (getter_stack _ _ _ _ _ _ _ _ Input)) as Placement.
  destruct Placement as [Extent Top Thread Distinct Frames Threads Apart Small Headers _].
  constructor; try assumption.
  - eapply headers_unchanged; [exact Headers|]. split; reflexivity.
  - intros r [<-|[]]. rewrite getter_base.
    change (native_root (objects w) (read_only w) base (object_cap (global_id base) (local_readonly d))).
    rewrite <- getter_readonly. apply (RegionRoot _ _ (global_id base) (local_region d base)). exact (getter_region _ _ _ _ _ _ _ _ Input).
Qed.

Lemma getter_reserved :
  rooted_stack area (getter_bounds depth) n (getter_world d base w).
Proof.
  split; [|exact getter_placed].
  pose proof (getter_stack _ _ _ _ _ _ _ _ Input) as Stack.
  destruct Stack as [_ Space Size Align Entry Low High Thread Heap].
  constructor; try assumption.
  destruct getter_placed. constructor; try assumption. intros r [].
Qed.

Lemma getter_protected x :
  gp <= x < gp + 16 ->
  outside_writes (getter_bounds depth) (getter_world d base w) x /\
  outside_poll (getter_world d base w) rt x.
Proof.
  intro Bound. pose proof (getter_placed) as Fit.
  destruct Input as [Stack _ _ _ Apart Thread Heap Poll _].
  split; [|exact (Poll _ Bound)]. apply caller_byte_outside; [exact Fit|].
  pose proof (frame_floor _ _ _ _ Stack).
  pose proof (room_above _ _ _ _ Stack).
  unfold separate_cache in Apart. split.
  - change (x < sp w - depth \/ sp w <= x). lia.
  - split.
    + change (x < thread w + 16 \/ thread w + 24 <= x). lia.
    + intros root obj Root _ Found. pose proof (root_address _ _ _ Fit Root). specialize (Heap _ _ Found). lia.
Qed.

Lemma getter_read_only :
  local_readonly d = true ->
  write_protected (getter_bounds depth) (getter_world d base w) (global_id base).
Proof.
  intros ReadOnly r [<-|[]].
  change (object_cap (global_id base) (local_readonly d) <> Obj (global_id base)). rewrite ReadOnly. discriminate.
Qed.

Lemma getter_return_preserved v :
  local_readonly d = true ->
  intact (getter_bounds depth) (getter_world d base w) v ->
  forall x, base <= x < base + local_extent d -> bytes v x = bytes (initial w) x.
Proof.
  intros ReadOnly Kept x Range.
  exact (keep_unwritable _ _ _ _ Kept _ _
    (getter_region _ _ _ _ _ _ _ _ Input) (getter_read_only ReadOnly) x Range).
Qed.
End Input.

(** ## Entry facts

    The execution starts with the actual machine.
    We use the linked base only to interpret facts
    that the checker establishes later. *)

Definition getter_start := Knowledge (forget initial_facts [RAX]) [].

Lemma getter_start_sound area depth w d base :
  rooted_facts area (getter_bounds depth) (getter_world d base w) getter_start (initial w).
Proof.
  split; [|intros x Bound; reflexivity].
  split; [apply preserves_same; reflexivity|]. split.
  - eapply forget_sound; [apply initial_holds| |].
    + intros r Other. unfold getter_world. cbn [initial].
      rewrite get_set_reg_other; [reflexivity|]. intro Eq. apply Other. left. congruence.
    + apply kept_slots_same. reflexivity.
  - split; [apply initial_inside|constructor].
Qed.

Definition getter_after depth k :=
  let old := words (after_call depth k) in
  let value := Some (Origin RAX 0) in
  Knowledge (remember_reg (remember_reg old RAX value) RDX value) [].

Lemma getter_reg s t words r :
  holds s t words -> get_reg S64 r t = get_reg S64 RAX s ->
  holds s t (remember_reg words r (Some (Origin RAX 0))).
Proof.
  intros Known Value. apply remember_reg_sound with (v:=t); try reflexivity.
  - exact Known.
  - apply kept_slots_same. reflexivity.
  - intros o At. injection At as <-. unfold word_of. rewrite Z.add_0_r, Value.
    symmetry. apply wrap_small, get_reg_range.
Qed.

Theorem getter_after_sound area a n w k v t :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  rooted_facts area a w k v -> rooted_resumed area a w v t ->
  get_reg S64 RAX t = root_word w RAX -> get_reg S64 RDX t = root_word w RAX ->
  rooted_facts area a w (getter_after (stack_depth a) k) t.
Proof.
  intros Layout Ready Before Resume Left Right.
  destruct (rooted_after_call_sound _ _ _ _ _ _ _ Layout Ready Before Resume)
    as [(Memory & Facts & Slots & _) Older].
  split; [|exact Older]. split; [exact Memory|]. split.
  - exact (getter_reg _ _ _ _ (getter_reg _ _ _ _ Facts Left) Right).
  - split; [exact Slots|constructor].
Qed.

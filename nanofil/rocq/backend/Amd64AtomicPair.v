(** Atomic pointer instructions leave the actual memory operation
    to a [[runtime]] helper. We compare the IR evaluator with the
    code around that call. The contract supplies the helper's
    single-threaded effect on a stable object. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Ops Validate.
From Backend Require Import Plan Layout Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Flight Amd64Access Amd64Flow
  Amd64Reload Amd64Origin Amd64Atomic Amd64Shadow Amd64AtomicSlot
  Amd64AtomicAccess Amd64IR Amd64PointerLoad Amd64PointerStore Amd64Pair.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Loading through the helper

    A successful load records one call. The returned words go to
    the two destination slots. Rejection needs no assumptions about
    the helper or the shadow representation. *)

Theorem atomic_load_pair ge cfg b rest j e m p q earlier side d rt hs cx i s
    a base c symbols origin off root :
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  let x := loaded_ptr m a in
  let lower := native_lower symbols (ptr_cap x) in
  (access_res m a c 8 Read 8 = Some ok ->
    origin_layout cx /\ call_origin rt cx origin /\
    slot cx (KTmp d) = Some off /\ slot cx (KLower (KTmp d)) = Some root /\
    off <> root /\ stable_shadow cx s m base a (ptr_addr x) lower /\
    atomic_load_contract rt cx s a base origin) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side 8 Read 8)
    (Let d P (RawLoadPointer 0 Validate.atomic_load_effects) [Tmp q]) rt hs cx i s
    (access_res m a c 8 Read 8) (failure_label_aligned cx 8 Read 8)
    (put d (WPtr x) e') m
    (fun t trace => exists call ret,
       trace = [(atomic_load_symbol,call)] /\
       atomic_load_args cx s a base origin call /\
       call_helper rt atomic_load_symbol call = Some ret /\
       restored_slots cx s ret /\ pointer_slot cx t d (ptr_addr x) lower /\
       bytes t = flight_bytes ret off root (ptr_addr x) lower /\
       mapped t = mapped ret /\ regs t RBP = regs ret RBP /\
       atomic_slot cx t m base a symbols).
Proof.
  intros Env L E F Ptr Heap x lower Valid e' single proofs.
  unfold emitted_pair. rewrite select_check, fuse_pointer_load by now right.
  pose proof (fused_atomic_load_correct rt hs cx b i s m p a base c side d
                L E F Ptr Heap) as Run.
  pose proof (slot_address_exact _ _ _ _ _ Ptr) as W.
  pose proof (operand_prior _ _ _ _ _ _ _ _ Heap) as Prior.
  destruct (access_res m a c 8 Read 8) as [[[]|why|why]|] eqn:Access; try contradiction;
    rewrite (checked_steps ge cfg b rest j e m p q earlier side a c 8 Read 8 _ _ Env W
               (eq_refl : 0 < 8) Prior Access).
  - destruct (Valid eq_refl) as [O [Link [P [Q [N [Shadow Contract]]]]]].
    destruct (Run symbols origin off root O Link P Q N Shadow Contract)
      as [call [ret [t [Load [Args [Return [Keep [Exec Post]]]]]]]].
    split.
    + exact (load_pointer_step ge cfg b rest j e m q a c d _ x W Access Load).
    + exists t, [(atomic_load_symbol,call)]. split; [exact Exec|].
      exists call, ret. exact (conj eq_refl (conj Args (conj Return (conj Keep Post)))).
  - destruct Run as [t [Exec [B [Keep _]]]]. split; [reflexivity|].
    exists t. exact (conj Exec (conj B Keep)).
Qed.

(** ## Storing through the helper

    A successful store must pass the source words in their argument
    registers. The helper leaves the frame intact and the updated
    slot readable as the pointer written by the IR. *)

Theorem atomic_store_pair ge cfg b rest j e m p q earlier side v rt hs cx i s
    a base c symbols origin thread x :
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  let addr := ptr_addr x in
  let lower := native_lower symbols (ptr_cap x) in
  (access_res m a c 8 Write 8 = Some ok ->
    value_x ge e' P v = Some (WPtr x) /\
    origin_layout cx /\ call_origin rt cx origin /\ thread_slot cx s thread /\
    stored_pointer cx s v addr lower /\
    atomic_store_contract rt cx s a base origin thread addr lower) ->
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side 8 Write 8)
    (RawStorePointer 0 v (Tmp q) Validate.atomic_store_effects) rt hs cx i s
    (access_res m a c 8 Write 8) (failure_label_aligned cx 8 Write 8)
    e' (store_atomic m a x)
    (fun t trace => exists call,
       trace = [(atomic_store_symbol,call)] /\
       atomic_store_args cx s a base origin thread addr lower call /\
       call_helper rt atomic_store_symbol call = Some t /\
       restored_slots cx s t /\
       Ops.pointer_load_effects (store_atomic m a x) a Validate.atomic_load_effects = Some x /\
       atomic_slot cx t (store_atomic m a x) base a symbols).
Proof.
  intros Env L E F Ptr Heap e' addr lower Valid single proofs.
  unfold emitted_pair. rewrite select_check, fuse_pointer_store by now right.
  pose proof (fused_atomic_store_correct rt hs cx b i s m p a base c side v
                L E F Ptr Heap) as Run.
  pose proof (slot_address_exact _ _ _ _ _ Ptr) as W.
  pose proof (operand_prior _ _ _ _ _ _ _ _ Heap) as Prior.
  destruct (access_res m a c 8 Write 8) as [[[]|why|why]|] eqn:Access; try contradiction;
    rewrite (checked_steps ge cfg b rest j e m p q earlier side a c 8 Write 8 _ _ Env W
               (eq_refl : 0 < 8) Prior Access).
  - destruct (Valid eq_refl) as [V [O [Link [T [Source Contract]]]]].
    destruct (Run symbols origin thread x O Link T Source Contract)
      as [call [t [m' [Args [Return [Exec [Keep [_ [Store Post]]]]]]]]].
    change (Some (store_atomic m a x) = Some m') in Store. injection Store as <-.
    split.
    + exact (store_pointer_step ge cfg b rest j e m q a c v Validate.atomic_store_effects
               x _ W Access eq_refl V).
    + exists t, [(atomic_store_symbol,call)]. split; [exact Exec|].
      exists call. exact (conj eq_refl (conj Args (conj Return (conj Keep Post)))).
  - destruct Run as [t [Exec [B [Keep _]]]]. split; [reflexivity|].
    exists t. exact (conj Exec (conj B Keep)).
Qed.

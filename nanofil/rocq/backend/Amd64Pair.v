(** We compare two steps of the IR evaluator with the instructions
    the backend emits after [[fusion]]. The comparison begins before
    the [[check]]. It ends either after the raw access or at the
    branch to the failure block.

    The IR keeps the checked pointer in its environment. The fused
    code can omit that binding because it still has the pointer in
    registers. We describe both results separately so that the next
    access can use the appropriate representation. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Ops Validate.
From Backend Require Fuse.
From Backend Require Import Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Flight Amd64Access Amd64Flow Amd64IR
  Amd64Shadow Amd64StoreContracts Amd64PointerLoad Amd64PointerStore.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Comparing the results

    We ask the compiler which instruction it would select with its
    current proof tables. It must consume the pair. We run the
    resulting instruction with arbitrary choices for undefined flags. *)

Definition emitted_pair rt hs cx b i s first raw rest single proofs :=
  match Fuse.fused_step single proofs first (raw :: rest) with
  | Some (f,true) => run_flow rt hs (inst_lines cx b i (PInst f)) s
  | _ => None
  end.

(** Success specifies the entire next IR configuration. Rejection
    preserves the trap reason on the IR side and reaches the matching
    failure block on the machine side, with no writes or calls. *)
Definition agree (verdict : option (res unit)) (ir : step_result)
    (native : flow_result) (s : machine) failure (next : config)
    (post : machine -> calls -> Prop) :=
  match verdict with
  | Some (RVal _) => ir = Next next /\ exists t trace,
      native = Some (None,t,trace) /\ post t trace
  | Some (RTrap why) => ir = Done (Trap why) /\ exists t,
      native = Some (Some failure,t,[]) /\ bytes t = bytes s /\ scratch_only s t
  | _ => False
  end.

Definition pair_agrees ge cfg b rest j e m first raw rt hs cx i s
    verdict failure e' m' post :=
  forall single proofs,
    agree verdict (two_steps ge (at_code cfg b (first :: raw :: rest) j e m))
      (emitted_pair rt hs cx b i s first raw rest single proofs)
      s failure (at_code cfg b rest j e' m') post.

Lemma select_check single proofs p q earlier side n rights al rest :
  Fuse.fused_step single proofs (aligned_test p q earlier side n rights al) rest =
  Fuse.fused_inst (aligned_test p q earlier side n rights al) rest.
Proof. destruct side; reflexivity. Qed.

(** ## Ordinary pointer accesses

    The loaded pointer combines an address and a capability. A
    successful load binds that pair in the IR and writes the two
    corresponding machine words into the frame. *)

Theorem pointer_load_pair ge cfg b rest j e m p q earlier side d rt hs cx i s
    a base c off root symbols :
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  (access_res m a c 8 Read 8 = Some ok ->
    slot cx (KTmp d) = Some off /\ slot cx (KLower (KTmp d)) = Some root /\
    off <> root /\ shadow_at s base a (native_lower symbols (aux_at m a))) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side 8 Read 8)
    (Let d P (RawLoadPointer 0 load_effects) [Tmp q]) rt hs cx i s
    (access_res m a c 8 Read 8) (failure_label_aligned cx 8 Read 8)
    (put d (WPtr (loaded_ptr m a)) e') m
    (fun t trace => trace = [] /\ load_result cx s t d off root (loaded_ptr m a) symbols).
Proof.
  intros Env L E F Ptr Obj Valid e' single proofs.
  unfold emitted_pair. rewrite select_check, fuse_pointer_load by now left.
  destruct (fused_pointer_load_correct rt hs cx b i s m p a base c side d off root symbols
              L E F Ptr Obj Valid) as [t Run].
  pose proof (slot_address_exact _ _ _ _ _ Ptr) as W.
  pose proof (operand_prior _ _ _ _ _ _ _ _ Obj) as Prior.
  destruct (access_res m a c 8 Read 8) as [[[]|why|why]|] eqn:Access; try contradiction;
    rewrite (checked_steps ge cfg b rest j e m p q earlier side a c 8 _ 8 _ _ Env W
               (eq_refl : 0 < 8) Prior Access).
  - destruct Run as [Run [Load Result]]. split.
    + now apply load_pointer_step with (x := loaded_ptr m a).
    + exists t, []. exact (conj Run (conj eq_refl Result)).
  - destruct Run as [Run [B [Keep _]]]. split; [reflexivity|].
    exists t. exact (conj Run (conj B Keep)).
Qed.

(** On success the store updates the object and its shadow as the
    IR does. Its trace depends on the presence of the auxiliary
    array and on the marking state when the code tests it. *)
Theorem pointer_store_pair ge cfg b rest j e m p q earlier side v rt hs cx i s
    a base c x symbols thread off marking :
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (access_res m a c 8 Write 8 = Some ok ->
    value_x ge e' P v = Some (WPtr x) /\
    store_inputs rt cx s m p a base v x symbols thread off marking) ->
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side 8 Write 8)
    (RawStorePointer 0 v (Tmp q) Validate.store_effects) rt hs cx i s
    (access_res m a c 8 Write 8) (failure_label_aligned cx 8 Write 8)
    e' (stored_mem m a x)
    (fun t trace =>
       store_trace rt s base thread (native_lower symbols (ptr_cap x)) marking trace /\
       exists id r, base = addr id /\ c = Obj id /\ object_region id (m_regions m) = Some r /\
         store_result cx s t m a base r false (ptr_addr x) symbols (ptr_cap x) off).
Proof.
  intros Env L E F Ptr Heap e' Valid single proofs.
  unfold emitted_pair. rewrite select_check, fuse_pointer_store by now left.
  destruct (fused_pointer_store_correct rt hs cx b i s m p a base c side v x symbols
              thread off marking L E F Ptr Heap (fun H => proj2 (Valid H))) as [t [trace Run]].
  pose proof (slot_address_exact _ _ _ _ _ Ptr) as W.
  pose proof (operand_prior _ _ _ _ _ _ _ _ Heap) as Prior.
  destruct (access_res m a c 8 Write 8) as [[[]|why|why]|] eqn:Access; try contradiction;
    rewrite (checked_steps ge cfg b rest j e m p q earlier side a c 8 _ 8 _ _ Env W
               (eq_refl : 0 < 8) Prior Access).
  - destruct Run as [Run [Store Result]]. split.
    + exact (store_pointer_step ge cfg b rest j e m q a c v Validate.store_effects
               x _ W Access Store (proj1 (Valid eq_refl))).
    + exists t, trace. exact (conj Run Result).
  - destruct Run as [Run [-> [B [Keep _]]]]. split; [reflexivity|].
    exists t. exact (conj Run (conj B Keep)).
Qed.

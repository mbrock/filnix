(** The register emitter keeps a pointer store that can call the
    runtime as a separate instruction. We locate its lines and
    the frame link in the same allocated function. We compare
    the store with the two IR steps when the intervening code
    reaches those lines with the [[origin]] intact. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Ops Validate.
From Backend Require Fuse.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Flow Amd64Reload
  Amd64Origin Amd64Access Amd64IR Amd64PointerStore Amd64Shadow
  Amd64StoreContracts Amd64Pair Amd64ReusedCheck Amd64PointerSpan
  Amd64Covering Amd64Atomic Amd64AtomicAccess Amd64AtomicSlot
  Amd64AllocatedHome Amd64AllocatedCheck Amd64Callee Amd64AllocatedPair
  Amd64AllocatedPointerStore Amd64AllocatedAtomicStore Amd64AllocatedOrigin.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two store protocols

    Both protocols start with the same [[check]]. An ordinary
    store may allocate an [[aux]] array and run a write barrier.
    An atomic store makes a single runtime call. *)

Definition store_protocol (atomic : bool) :=
  if atomic then Validate.atomic_store_effects else Validate.store_effects.

Definition store_instruction atomic p side n rights al v :=
  PInst (FFused (aligned_check side n rights al)
    (AStorePointer 0 v (AtValue (Tmp p)) (store_protocol atomic))).

(** The contract describes only the runtime's part of the store.
    The allocator establishes which operands survive its calls. *)
Definition store_runtime (atomic : bool) rt rc s m p a base origin thread v lower
    addr off marking :=
  let cx := rc_cx rc in
  if atomic then
    thread_slot cx s thread /\ atomic_store_helper rt cx a base origin thread addr lower
  else
    (forall trace, store_trace rt s base thread lower marking trace -> calls_preserve rt trace) /\
    forall id r, base = Values.addr id -> object_region id (m_regions m) = Some r ->
      store_requirements rt cx s m p a base r false v lower thread off marking.

(** A successful store updates the address and its [[capability]].
    The trace records each helper's actual arguments. *)
Definition store_observation (atomic : bool) rt cx s m a base c origin thread x symbols
    off marking t trace :=
  let lower := native_lower symbols (ptr_cap x) in
  if atomic then exists call,
    trace = [(atomic_store_symbol,call)] /\
    call_origin rt cx origin /\ atomic_store_entry cx a base origin thread (ptr_addr x) lower call /\
    callee_preserved s call /\ call_helper rt atomic_store_symbol call = Some t /\
    restored_slots cx s t /\
    Ops.pointer_load_effects (store_atomic m a x) a Validate.atomic_load_effects = Some x /\
    atomic_slot cx t (store_atomic m a x) base a symbols
  else
    store_trace rt s base thread lower marking trace /\ callee_preserved s t /\ exists id r, base = Values.addr id /\ c = Obj id /\
    object_region id (m_regions m) = Some r /\
      store_result cx s t m a base r false (ptr_addr x) symbols (ptr_cap x) off.

(** The IR pair selects exactly the instruction that occurs in
    the function. This fact lets us run its lines at the index
    chosen by the allocator. *)
Local Lemma selected_store atomic rt hs rc b i s p q earlier side n rights al v rest :
  supported_check n al ->
  emitted_allocated_pair rt hs rc b i s (aligned_test p q earlier side n rights al)
    (RawStorePointer 0 v (Tmp q) (store_protocol atomic)) rest nm_empty Fuse.proofs_empty =
  run_flow rt hs (reinst_lines rc b
    (EPlain i (store_instruction atomic p side n rights al v))) s.
Proof.
  intro N. unfold emitted_allocated_pair.
  set (raw := RawStorePointer 0 v (Tmp q) (store_protocol atomic)).
  set (ac := AStorePointer 0 v (AtValue (Tmp p)) (store_protocol atomic)).
  assert (Select : Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac).
  { unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl.
    destruct atomic; reflexivity. }
  rewrite select_check, (fuse_check_access side p q earlier n rights al raw ac rest
                          N Select eq_refl). reflexivity.
Qed.

(** We require the value and the runtime contracts only for a
    successful check. A rejected access reaches neither protocol. *)
Definition store_agreement atomic rt hs rc b i s p side n rights al v thread origin :=
  let cx := rc_cx rc in
  let pi := store_instruction atomic p side n rights al v in
  forall ge cfg rest j e m q earlier a base c x symbols off marking,
    supported_check n al -> covers_operand Validate.XPtr Write n rights al ->
    test_inputs e p earlier side a c ->
    frame_placed cx s -> allocated_pointer rc s p a base ->
    heap_operand cx s m a n base c side ->
    let e' := put q (WPtr (mkPtr a c)) e in
    let lower := native_lower symbols (ptr_cap x) in
    (access_res m a c n rights al = Some ok ->
      value_x ge e' P v = Some (WPtr x) /\
      allocated_source rc s v (ptr_addr x) lower /\
      (atomic = false -> encodable_cap symbols (ptr_cap x)) /\
      store_runtime atomic rt rc s m p a base origin thread v lower (ptr_addr x) off marking) ->
    let first := aligned_test p q earlier side n rights al in
    let raw := RawStorePointer 0 v (Tmp q) (store_protocol atomic) in
    agree (access_res m a c n rights al)
      (two_steps ge (at_code cfg b (first :: raw :: rest) j e m))
      (run_flow rt hs (reinst_lines rc b (EPlain i pi)) s)
      s (failure_label_aligned cx n rights al) (at_code cfg b rest j e' (if atomic then store_atomic m a x else stored_mem m a x))
      (store_observation atomic rt cx s m a base c origin thread x symbols off marking).

Lemma agree_at_store atomic rt hs rc b i s p side n rights al v thread origin :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx ->
  survives_call rc p -> source_survives_call rc v ->
  call_origin rt cx origin -> read_at S64 (bytes s) (origin_address cx s) = origin ->
  store_agreement atomic rt hs rc b i s p side n rights al v thread origin.
Proof.
  intros cx L E Dest Val Link Saved. unfold store_agreement. cbn zeta.
  intros ge cfg rest j e m q earlier a base c x symbols off marking N Cover Env F Ptr Heap Valid.
  rewrite <- (selected_store atomic rt hs rc b i s p q earlier side n rights al v rest N).
  destruct atomic.
  - refine (allocated_atomic_store_pair ge cfg b rest j e m p q earlier side v rt hs rc i s
              a base c symbols origin thread x n rights al N Cover Env L E F Ptr Heap _
              nm_empty Fuse.proofs_empty).
    intro Pass. destruct (Valid Pass) as [Value [Source [_ [Slot Helper]]]].
    exact (conj Value (conj Link (conj Saved (conj Slot (conj Source Helper))))).
  - refine (allocated_pointer_store_pair ge cfg b rest j e m p q earlier side v rt hs rc i s
              a base c x symbols thread off marking n rights al N Cover Env L E F Ptr Heap _
              nm_empty Fuse.proofs_empty).
    intro Pass. destruct (Valid Pass) as [Value [Source [Cap Helpers]]].
    exact (conj Value (conj Source (conj Dest (conj Val (conj (Cap eq_refl) Helpers))))).
Qed.

(** ## From the link to the store

    Execution starts at the part of the prologue that links the
    frame. The intervening instructions can make calls. We ask
    that they reach the store and leave the origin word as they
    found it. *)

Definition function_store_agrees code b atomic p side n rights al v :=
  let pi := store_instruction atomic p side n rights al v in
  exists rc i pre mid post,
    let cx := rc_cx rc in
    let link := link_lines cx false in
    let store := reinst_lines rc b (EPlain i pi) in
    code = pre ++ link ++ mid ++ store ++ post /\
    rc_framed rc = true /\ survives_call rc p /\ source_survives_call rc v /\
    slots_laid_out cx /\ origin_layout cx /\
    forall rt hs entry thread origin,
      frame_encodable cx -> frame_placed cx entry -> call_origin rt cx origin ->
      get_reg S64 RDI entry = thread -> top_access cx entry thread ->
      exists u, run_flow rt hs link entry = Some (None,u,[]) /\
        linked_frame cx entry u thread origin /\
        forall s prior,
          run_flow rt (advance hs link) mid u = Some (None,s,prior) ->
          read_at S64 (bytes s) (origin_address cx s) =
          read_at S64 (bytes u) (origin_address cx u) ->
          let next := advance (advance hs link) mid in
          read_at S64 (bytes s) (origin_address cx s) = origin /\
          run_flow rt hs (link ++ mid ++ store) entry =
            record_calls prior (run_flow rt next store s) /\
          store_agreement atomic rt next rc b i s p side n rights al v thread origin.

Theorem allocated_function_store sy f plan code block atomic p side n rights al v :
  let pi := store_instruction atomic p side n rights al v in
  let b := pb_label block in
  function_code_allocated sy f plan = Some code -> locals_sized plan ->
  In block (pl_blocks plan) -> In pi (pb_insts block) ->
  function_store_agrees code b atomic p side n rights al v.
Proof.
  intros pi b Run Sized Block Inst. unfold function_store_agrees. fold pi.
  assert (Calls : In AuxEnsure (store_protocol atomic) \/ In AtomicWrite (store_protocol atomic)).
  { destruct atomic; [right|left]; now left. }
  destruct (allocated_pointer_entry sy f plan code block side n rights al 0 v p
              (store_protocol atomic) Run Block Inst Calls)
    as [rc [i [pre [mid [post [Eq [Layout [Frame [Dest Val]]]]]]]]].
  destruct (Layout Sized) as [L O].
  exists rc, i, pre, mid, post. cbn zeta.
  split; [exact Eq|]. split; [exact Frame|]. split; [exact Dest|].
  split; [exact Val|]. split; [exact L|]. split; [exact O|].
  intros rt hs entry thread origin E F Symbol Thread Top.
  destruct (link_correct rt hs (rc_cx rc) entry thread origin false E F O Symbol Thread Top)
    as [u [Link [Linked _]]].
  exists u. split; [exact Link|]. split; [exact Linked|].
  intros s prior Reach Pres.
  destruct Linked as [_ [_ [_ [_ [_ Saved]]]]].
  rewrite Saved in Pres. split; [exact Pres|]. split.
  - rewrite run_flow_app, Link, record_empty.
    fold (run_flow rt (advance hs (link_lines (rc_cx rc) false))
      (mid ++ reinst_lines rc b (EPlain i pi)) u).
    now rewrite run_flow_app, Reach.
  - now apply agree_at_store.
Qed.

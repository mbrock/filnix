(** A [[check]] can protect a pointer field and more of its
    enclosing object. It can also grant write permission when
    the first instruction only reads the field. We compare the
    two IR steps with the emitted code for the entire checked span.

    A load still uses just one address and one [[aux]] entry.
    A store can call the [[runtime]] to allocate that array or run
    a write barrier. Failure of any part of the check skips the
    entire protocol. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64IR Amd64Pair Amd64Covering Amd64ReusedCheck Amd64PointerCheck
  Amd64Shadow Amd64PointerLoad Amd64StoreContracts Amd64StoreEffects Amd64PointerStore.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The validator requires an aligned pointer word at the start
    of the checked span. Once the check passes, even a half check
    establishes both bounds for that word. *)
Lemma pointer_in_span cx s m a n base c side rights al need :
  covers_operand Validate.XPtr need n rights al ->
  heap_operand cx s m a n base c side ->
  access_res m a c n rights al = Some ok ->
  access_res m a c 8 need 8 = Some ok /\
  heap_operand cx s m a 8 base c None /\ 16 <= base < 2 ^ 48.
Proof.
  intros [Size [Allow Div]] Heap Access.
  split.
  - exact (access_in_span m a c n rights al 8 need 8 Size Allow eq_refl Div Access).
  - destruct Heap as [|base r ro side H Region Data Prior].
    + discriminate.
    + split; [eapply ObjectOperand; [exact H|exact Region|exact Data|exact I]|].
      exact (lower_range _ _ _ _ H).
Qed.

(** The destination and shadow need to exist only when the entire
    check succeeds. On that path the result occupies both slots
    of the destination, including its [[root]]. *)
Theorem span_pointer_load_pair ge cfg b rest j e m p q earlier side d rt hs cx i s
    a base c off root symbols n rights al :
  supported_check n al -> covers_operand Validate.XPtr Read n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  (access_res m a c n rights al = Some ok ->
    slot cx (KTmp d) = Some off /\ slot cx (KLower (KTmp d)) = Some root /\
    off <> root /\ shadow_at s base a (native_lower symbols (aux_at m a))) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (Let d P (RawLoadPointer 0 load_effects) [Tmp q]) rt hs cx i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    (put d (WPtr (loaded_ptr m a)) e') m
    (fun t trace => trace = [] /\ load_result cx s t d off root (loaded_ptr m a) symbols).
Proof.
  intros N Cover Env L E F Ptr Heap Valid e'.
  refine (covering_pair ge cfg b rest j e m p q earlier side _
    (ALoadPointer d 0 load_effects (AtValue (Tmp p))) rt hs cx i s a base c S64 n rights al
    _ _ _ N (proj1 Cover) Env L E F Ptr Heap _ eq_refl eq_refl _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - intro Access. destruct (Valid Access) as [D [R [Apart Shadow]]].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ _ Cover Heap Access)
      as [Pass [_ Range]]. split.
    + exact (load_pointer_step ge cfg b rest j e m q a c d load_effects (loaded_ptr m a)
               (slot_address_exact _ _ _ _ _ Ptr) Pass eq_refl).
    + intros u [M G] B A C Ready.
      assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
      pose proof (frame_placed_preserved _ _ _ F BP M) as Placed.
      pose proof (shadow_kept s u _ _ _ B M Shadow) as Entry.
      destruct (raw_pointer_load_correct rt (advance hs (prefix_lines_aligned cx p side n rights al))
        cx b (decimal i) u m a base p d off root symbols L E Placed D R Apart A C
        Range Ready Entry) as [t [Run [Pair X Y Bytes Map Reg]]].
      exists t, []. split; [exact Run|]. split; [reflexivity|]. constructor; try assumption.
      * unfold flight_bytes, slot_address in Bytes. now rewrite B, BP in Bytes.
      * now rewrite Map.
      * intros g X' Y' D' I. now rewrite Reg, G by assumption.
Qed.

(** The first pointer word must be writable. The helper contracts
    and the trace still concern only this store. The rest of the
    span contributes to the check without extending the write. *)
Theorem span_pointer_store_pair ge cfg b rest j e m p q earlier side v rt hs cx i s
    a base c x symbols thread off marking n rights al :
  supported_check n al -> covers_operand Validate.XPtr Write n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (access_res m a c n rights al = Some ok ->
    value_x ge e' P v = Some (WPtr x) /\
    store_inputs rt cx s m p a base v x symbols thread off marking) ->
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (RawStorePointer 0 v (Tmp q) Validate.store_effects) rt hs cx i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    e' (stored_mem m a x)
    (fun t trace =>
       store_trace rt s base thread (native_lower symbols (ptr_cap x)) marking trace /\
       exists id r, base = addr id /\ c = Obj id /\ object_region id (m_regions m) = Some r /\
         store_result cx s t m a base r false (ptr_addr x) symbols (ptr_cap x) off).
Proof.
  intros N Cover Env L E F Ptr Heap e' Valid.
  refine (covering_pair ge cfg b rest j e m p q earlier side _
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects)
    rt hs cx i s a base c S64 n rights al
    _ _ _ N (proj1 Cover) Env L E F Ptr Heap _ eq_refl eq_refl _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - intro Access. destruct (Valid Access) as [Value [V [Enc Req]]].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ _ Cover Heap Access)
      as [Pass [Word Range]].
    destruct (writable_destination _ _ _ _ _ _ _ Word Pass) as (id & Lower & Cap & r & Region).
    split.
    + exact (store_pointer_step ge cfg b rest j e m q a c v Validate.store_effects x
               (stored_mem m a x) (slot_address_exact _ _ _ _ _ Ptr) Pass eq_refl Value).
    + intros u Keep B _ C _.
      destruct (store_operands _ _ _ _ _ _ _ _ _ Keep B Ptr V) as [Dest Val].
      destruct Keep as [M G].
      assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
      pose proof (frame_placed_preserved _ _ _ F BP M) as Placed.
      pose proof (store_requirements_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        B M BP (Req id r Lower Region)) as Runtime.
      destruct (store_effects_correct rt (advance hs (prefix_lines_aligned cx p side n rights al))
        cx b (decimal i) u m p a base r false v (ptr_addr x) symbols (ptr_cap x)
        thread off marking L E Placed C Range Dest Val Enc Runtime)
        as [t [trace [Run [Calls Result]]]].
      exists t, trace. split; [exact Run|]. split.
      * eapply store_trace_kept; eassumption.
      * exists id,r. split; [exact Lower|]. split; [exact Cap|]. split; [exact Region|].
        eapply store_result_kept; eassumption.
Qed.

(** A pointer store can follow a wider full or half check, but
    the validator clears all live facts at this store. It also
    forbids a scheduled check from relying on instructions beyond
    the store to justify checking more bytes. *)
Lemma pointer_store_ends_reuse src p q n rights al own delta v es rest live :
  let raw := RawStorePointer delta v (Tmp q) es in
  Validate.evidence_after raw live = [] /\
  Validate.checked_inst_rest src (scheduled_test p q n rights al own)
    (raw :: rest) live = None.
Proof.
  intro raw. split; [reflexivity|].
  cbn [Validate.checked_inst_rest scheduled_test].
  destruct (Validate.proof_use raw q 0 own rights al),
    (negb (Validate.mem q (Validate.s_ahead src))); reflexivity.
Qed.

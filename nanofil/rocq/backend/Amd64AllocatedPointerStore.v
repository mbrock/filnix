(** A pointer store can call the runtime after the allocator puts
    an address in a register. Both pointers must survive until the
    final reload. We follow the instructions that recover them from
    callee-saved registers or spills and read their [[lower]] bounds
    from the frame.

    The check can cover a larger span than this store. We compare
    its two IR steps with the register emitter's code for a fused
    [[check]] and an ordinary pointer store. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64Reload Amd64Shadow Amd64Published Amd64StoreFrame Amd64StoreContracts
  Amd64StoreEffects Amd64PointerStore Amd64FailAccess Amd64PointerCheck Amd64IR
  Amd64Pair Amd64Covering Amd64ReusedCheck Amd64PointerSpan
  Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedPair Amd64Callee
  Amd64AllocatedReload Amd64AllocatedPublish.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The helper calls

    Only a call that appears in the trace must preserve the
    callee-saved registers. The barrier itself needs just the root
    of the value. It can leave the address in its assigned register
    until after the last call. *)

Definition calls_preserve rt (trace : calls) :=
  forall f call ret, In (f,call) trace -> call_helper rt f call = Some ret ->
    callee_preserved call ret.

Lemma store_saved_registers rt trace s t :
  saved_through rt trace s t -> calls_preserve rt trace -> callee_preserved s t.
Proof.
  intros Run ABI r C. apply Run; try (destruct r; discriminate).
  intros f call ret Event H. exact (ABI f call ret Event H r C).
Qed.

Lemma barrier_root rc s v addr lower off u aux flags :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> slot cx KAux = Some off ->
  source_away_from_aux cx v -> allocated_source rc s v addr lower ->
  store_frame cx s u off aux ->
  run_check flags (lower_load cx v "rsi") u = Some (None,set_reg S64 RSI lower u).
Proof.
  intros cx L E O Apart Value Frame.
  pose proof (proj1 (proj2 Frame)) as F.
  destruct v as [p|n|g].
  - apply (allocated_lower_load rc u p lower flags "rsi" RSI eq_refl L E F).
    destruct Value as [_ [root [Q Word]]]. exists root. split; [exact Q|].
    rewrite (store_frame_read _ _ _ _ _ _ _ L O Frame Q (proj2 Apart)). exact Word.
  - exact (stored_lower_load cx u (Const n) addr _ _ L E F Value).
  - contradiction.
Qed.

(** Both emitters use the same instructions up to the reload.
    Afterwards the address can come from a register. The scratch
    registers used by the writes are outside the allocator's set. *)
Theorem allocated_store_effects rt hs rc b index s m p a base r ro v addr symbols c
    thread off marking :
  let cx := rc_cx rc in
  let lower := native_lower symbols c in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  allocated_pointer rc s p a base -> allocated_source rc s v addr lower ->
  survives_call rc p -> source_survives_call rc v -> encodable_cap symbols c ->
  store_requirements rt cx s m p a base r ro v lower thread off marking ->
  (forall trace, store_trace rt s base thread lower marking trace -> calls_preserve rt trace) ->
  exists t trace,
    run_flow rt hs (rraw_access rc b index
      (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects)) s =
      Some (None,t,trace) /\
    store_trace rt s base thread lower marking trace /\ callee_preserved s t /\
    store_result cx s t m a base r ro addr symbols c off.
Proof.
  intros cx lower L E F C Low Dest Value P V Cap Require ABI.
  pose proof Require as [O _ _ D N _ _ _ _].
  destruct (allocated_source_range _ _ _ _ _ Value) as [Address Bound].
  destruct (store_prepare rt hs cx b index s m p a base r ro v lower thread off marking _
              L E F C Low Bound Require
              (fun u aux flags => barrier_root rc s v addr lower off u aux flags L E O N Value))
    as [w [aux [trace [Prepare [Calls [Saved [Range [Frame [Space _]]]]]]]]].
  pose proof (store_saved_registers _ _ _ _ Saved (ABI trace Calls)) as Kept.
  pose proof (store_frame_allocated_pointer rc s w off aux p a base L O Frame Kept P D Dest)
    as Pointer.
  pose proof (store_frame_allocated_source rc s w off aux v addr lower L O Frame Kept V N Value)
    as Source.
  pose proof (store_frame_aux _ _ _ _ _ L O Frame Range) as Array.
  set (next := advance hs (prepare_lines cx b index v p)).
  destruct (allocated_publish_correct rt rc b index w p a base aux v addr lower next
              L E (proj1 (proj2 Frame)) Pointer Array Source (publish_ready _ _ _ _ _ _ _ _ Space)
              (publish_shadow_mapped _ _ _ _ _ _ _ _ Space)
              (publish_shadow_range _ _ _ _ _ _ _ _ Space))
    as [t [Write [Bytes [Map Reg]]]].
  exists t, trace. split.
  - cbn [rraw_access Validate.store_effects flat_map]. rewrite app_assoc.
    rewrite <- (app_nil_r trace). exact (flow_continue rt hs _ _ _ _ _ _ _ _ Prepare Write).
  - split; [exact Calls|]. split.
    + intros g H. rewrite Reg by (destruct g; discriminate). now apply Kept.
    + eapply store_finished; try eassumption. apply Reg; discriminate.
Qed.

(** ## Skipping the store

    Neither reloading the pointers nor moving the arguments of an
    atomic store introduces a new label. The allocated and stack
    versions therefore skip the same labels on a failed check. *)

Local Lemma avoids_address dst rc v r :
  avoids dst (rload rc v L r) = true /\ avoids dst (load (rc_cx rc) v L r) = true /\
  avoids dst (lower_load (rc_cx rc) v r) = true.
Proof.
  destruct v as [p|n|g]; [|repeat split|repeat split].
  unfold rload, load, lower_load, slot_load, with_slot.
  destruct (nm_find p (rc_reg rc)), (slot (rc_cx rc) (KTmp p)),
    (slot (rc_cx rc) (KLower (KTmp p))); repeat split.
  cbn [rload class_half load_const_reg].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Local Lemma avoids_join dst xs ys :
  avoids dst (xs ++ ys) = avoids dst xs && avoids dst ys.
Proof. unfold avoids. apply forallb_app. Qed.

Lemma allocated_effect_labels rc b i p v e dst :
  avoids dst (rpointer_store_effect rc b i v (Tmp p) e) =
  avoids dst (pointer_store_effect (rc_cx rc) b i v (Tmp p) e).
Proof.
  destruct e; try reflexivity;
    unfold pointer_store_effect, rpointer_store_effect; cbv iota zeta;
    unfold rflight_load, rlower_load, flight_load;
    rewrite !avoids_join;
    repeat match goal with
    | |- context [avoids dst (rload rc ?v L ?r)] =>
        rewrite (proj1 (avoids_address dst rc v r))
    | |- context [avoids dst (load (rc_cx rc) ?v L ?r)] =>
        rewrite (proj1 (proj2 (avoids_address dst rc v r)))
    | |- context [avoids dst (lower_load (rc_cx rc) ?v ?r)] =>
        rewrite (proj2 (proj2 (avoids_address dst rc v r)))
    end; reflexivity.
Qed.

Lemma avoids_allocated_pointer_store rc b i p v es n rights al :
  supported_check n al ->
  let dst := failure_label_aligned (rc_cx rc) n rights al in
  avoids dst (rraw_access rc b i (AStorePointer 0 v (AtValue (Tmp p)) es)) = true.
Proof.
  intros N dst.
  assert (Skip : avoids dst (raw_access (rc_cx rc) b i
      (AStorePointer 0 v (AtValue (Tmp p)) es)) = true).
  { now apply avoids_raw_access. }
  cbn [raw_access] in Skip. cbn [rraw_access]. refine (eq_trans _ Skip). clear Skip.
  induction es as [|e es IH]; [reflexivity|]. cbn [flat_map].
  now rewrite !avoids_join, allocated_effect_labels, IH.
Qed.

(** ## The checked store

    The successful case needs the value, its home and the runtime
    contracts. On failure the check branches before it even reads
    the value. The statement therefore asks for the store inputs
    only when the IR check succeeds. *)

Definition allocated_store_inputs rt rc s m p a base v (x : ptr) symbols thread off marking :=
  let lower := native_lower symbols (ptr_cap x) in
  allocated_source rc s v (ptr_addr x) lower /\
  survives_call rc p /\ source_survives_call rc v /\ encodable_cap symbols (ptr_cap x) /\
  (forall trace, store_trace rt s base thread lower marking trace -> calls_preserve rt trace) /\
  forall id r, base = addr id -> object_region id (m_regions m) = Some r ->
    store_requirements rt (rc_cx rc) s m p a base r false v lower thread off marking.

Theorem allocated_pointer_store_pair ge cfg b rest j e m p q earlier side v rt hs rc i s
    a base c x symbols thread off marking n rights al :
  let cx := rc_cx rc in
  supported_check n al -> covers_operand Validate.XPtr Write n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (access_res m a c n rights al = Some ok ->
    value_x ge e' P v = Some (WPtr x) /\
    allocated_store_inputs rt rc s m p a base v x symbols thread off marking) ->
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (RawStorePointer 0 v (Tmp q) Validate.store_effects) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    e' (stored_mem m a x)
    (fun t trace =>
       store_trace rt s base thread (native_lower symbols (ptr_cap x)) marking trace /\
       callee_preserved s t /\ exists id r, base = addr id /\ c = Obj id /\
       object_region id (m_regions m) = Some r /\
         store_result cx s t m a base r false (ptr_addr x) symbols (ptr_cap x) off).
Proof.
  intros cx N Cover Env L E F Ptr Heap e' Valid.
  refine (allocated_pair ge cfg b rest j e m p q earlier side _
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects)
    rt hs rc i s a base c S64 n rights al
    _ _ _ N (proj1 Cover) Env L E F Ptr Heap _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - now apply avoids_allocated_pointer_store.
  - intro Access. destruct (Valid Access) as [Value [V [P [Saved [Enc [ABI Req]]]]]].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ _ Cover Heap Access)
      as [Pass [Word Range]].
    destruct (writable_destination _ _ _ _ _ _ _ Word Pass) as (id & Lower & Cap & r & Region).
    split.
    + exact (store_pointer_step ge cfg b rest j e m q a c v Validate.store_effects x
               (stored_mem m a x) (allocated_address_exact _ _ _ _ _ Ptr) Pass eq_refl Value).
    + intros u Keep B _ C _.
      pose proof (allocated_pointer_preserved _ _ _ _ _ _ Keep B Ptr) as Dest.
      pose proof (allocated_source_preserved _ _ _ _ _ _ Keep B V) as Val.
      destruct Keep as [M G].
      assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
      pose proof (frame_placed_preserved _ _ _ F BP M) as Placed.
      pose proof (store_requirements_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        B M BP (Req id r Lower Region)) as Runtime.
      destruct (allocated_store_effects rt (advance hs (allocated_prefix rc p side n rights al))
        rc b (decimal i) u m p a base r false v (ptr_addr x) symbols (ptr_cap x)
        thread off marking L E Placed C Range Dest Val P Saved Enc Runtime
        (fun tr H => ABI tr (store_trace_kept _ _ _ _ _ _ _ _ B M BP H)))
        as [t [trace [Run [Calls [Kept Result]]]]].
      exists t, trace. split; [exact Run|]. split.
      * eapply store_trace_kept; eassumption.
      * split.
        -- intros g H. rewrite (Kept g H). apply G; destruct g; discriminate.
        -- exists id,r. split; [exact Lower|]. split; [exact Cap|]. split; [exact Region|].
           eapply store_result_kept; eassumption.
Qed.

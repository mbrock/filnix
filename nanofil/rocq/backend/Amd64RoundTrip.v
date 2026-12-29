(** A program stores a pointer and immediately loads it through
    the same destination. The store can call the runtime twice,
    and both calls can overwrite scratch registers. The load must
    still find the address and the [[lower]] bound of the pointer
    the program stored.

    We compose the emitted instructions. A successful store
    supplies the frame, object header, primary bytes and [[aux]]
    entry that the second access needs. A failed store skips the
    load, including its initial address calculation. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Ops Validate.
From Backend Require Import Text Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Access
  Amd64Flow Amd64PointerCheck Amd64Shadow Amd64FailAccess Amd64Reload
  Amd64StoreFrame Amd64StoreContracts Amd64PointerStore Amd64PointerLoad.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The second check

    The destination was writable and properly aligned. Storing
    the pointer changes neither the region bounds nor permissions,
    so a full read check at that destination must succeed. *)

(** A successful store through an object gives a full read check
    the same bounds and alignment test on the updated memory. *)
Lemma read_after_pointer_store m a base x :
  access_res m a (Obj base) 8 Write 8 = Some ok ->
  access_res (stored_mem m a x) a (Obj base) 8 Read 8 = Some ok.
Proof. exact (fun H => H). Qed.

(** The object data gives us the address word. The IR's shadow map
    supplies the same capability that the store wrote. *)
Lemma stored_pointer_readback cx t m a base r x :
  payload cx t (stored_mem m a x) base r ->
  base <= a /\ a + 8 <= r_end r ->
  read_at S64 (bytes t) a = ptr_addr x ->
  loaded_ptr (stored_mem m a x) a = x.
Proof.
  intros Data Bounds Word.
  destruct (payload_ready _ _ _ _ _ _ S64 Data Bounds) as [_ [_ Read]].
  assert (Cap : aux_at (stored_mem m a x) a = ptr_cap x).
  { unfold stored_mem, aux_at. cbn [store_aux m_aux]. now rewrite Z.eqb_refl. }
  change (Z.of_nat (size_bytes S64)) with 8 in Read.
  unfold loaded_ptr. rewrite <- Read, Word, Cap. destruct x. reflexivity.
Qed.

(** The slot holding the saved array address differs from both
    slots of the destination pointer. The load can therefore reload
    the same destination even after calls to both runtime helpers. *)
Lemma load_after_pointer_store rt hs cx b i s u m p a base r v x symbols
    thread off marking d dst root :
  slots_laid_out cx -> frame_encodable cx ->
  pointer_slot cx s p a (addr base) ->
  access_res m a (Obj base) 8 Write 8 = Some ok ->
  object_region base (m_regions m) = Some r ->
  store_inputs rt cx s m p a (addr base) v x symbols thread off marking ->
  store_result cx s u m a (addr base) r false (ptr_addr x) symbols (ptr_cap x) off ->
  slot cx (KTmp d) = Some dst -> slot cx (KLower (KTmp d)) = Some root -> dst <> root ->
  exists t,
    run_flow rt hs (fused_pointer_load cx b i p None d) u = Some (None, t, []) /\
    Ops.pointer_load_effects (stored_mem m a x) a load_effects = Some x /\
    load_result cx u t d dst root x symbols.
Proof.
  intros L E Ptr WriteOk Region [_ [_ Require]]
    [aux [Frame [_ [Header [Data [Shadow Word]]]]]] D R Apart.
  destruct (Require base r eq_refl Region) as [Slot _ _ Away].
  pose proof (store_frame_pointer _ _ _ _ _ _ _ _ L Slot Frame Away Ptr) as Dest.
  pose proof (proj1 (proj2 Frame)) as Placed.
  assert (Obj' : heap_operand cx u (stored_mem m a x) a 8 (addr base) (Obj base) None).
  { apply (ObjectOperand _ _ _ _ _ _ r false); [exact Header|exact Region|exact Data|exact I]. }
  destruct (fused_pointer_load_correct rt hs cx b i u (stored_mem m a x) p a (addr base)
              (Obj base) None d dst root symbols L E Placed Dest Obj'
              (fun _ => conj D (conj R (conj Apart Shadow)))) as [t Load].
  rewrite (read_after_pointer_store m a base x WriteOk) in Load.
  pose proof (access_bounds m base false r a 8 Write 8 Region WriteOk) as Bounds.
  rewrite (stored_pointer_readback cx u m a (addr base) r x Data Bounds Word) in Load.
  now exists t.
Qed.

(** ## Executing the two instructions

    The store may use either a full [[check]] or a [[half_check]].
    The following load always uses a full check. Only a successful
    store needs the source value, runtime contracts and result slots. *)

Definition pointer_round_trip cx b i p side v d :=
  fused_pointer_store cx b i p side v ++ fused_pointer_load cx b (i + 1) p None d.

(** The two branches inside the load look for local labels.
    Neither label can intercept the preceding store's failure jump. *)
Lemma store_failure_skips_load cx b i p d :
  avoids (failure_label_aligned cx 8 Write 8) (fused_pointer_load cx b i p None d) = true.
Proof.
  set (xs := prefix_lines_aligned cx p None 8 Read 8).
  set (ys := raw_access cx b (decimal i) (ALoadPointer d 0 load_effects (AtValue (Tmp p)))).
  assert (Code : fused_pointer_load cx b i p None d = xs ++ ys).
  { unfold fused_pointer_load, xs, ys, prefix_lines_aligned.
    cbn [aligned_check inst_lines access_place]. now rewrite app_assoc. }
  rewrite Code. unfold avoids at 1. rewrite forallb_app.
  apply andb_true_iff. split.
  - apply avoids_pointer_prefix.
  - apply avoids_raw_access.
Qed.

(** The entire trace consists of the store's helper calls. On
    success the load puts the original pair in its slots and in
    the two result registers. On failure neither instruction
    writes any byte. *)
Theorem pointer_round_trip_correct rt hs cx b i s m p a base c side v x symbols
    thread off marking d dst root :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  (access_res m a c 8 Write 8 = Some ok ->
    store_inputs rt cx s m p a base v x symbols thread off marking /\
    slot cx (KTmp d) = Some dst /\ slot cx (KLower (KTmp d)) = Some root /\ dst <> root) ->
  exists t trace,
    let run := run_flow rt hs (pointer_round_trip cx b i p side v d) s in
    match access_res m a c 8 Write 8 with
    | Some (RVal _) =>
        run = Some (None, t, trace) /\
        Ops.pointer_store_effects a x m Validate.store_effects = Some (stored_mem m a x) /\
        access_res (stored_mem m a x) a c 8 Read 8 = Some ok /\
        Ops.pointer_load_effects (stored_mem m a x) a load_effects = Some x /\
        store_trace rt s base thread (native_lower symbols (ptr_cap x)) marking trace /\
        exists u id r, base = addr id /\ object_region id (m_regions m) = Some r /\
          run_flow rt hs (fused_pointer_store cx b i p side v) s = Some (None, u, trace) /\
          run_flow rt (advance hs (fused_pointer_store cx b i p side v))
            (fused_pointer_load cx b (i + 1) p None d) u = Some (None, t, []) /\
          store_result cx s u m a base r false (ptr_addr x) symbols (ptr_cap x) off /\
          load_result cx u t d dst root x symbols
    | Some (RTrap _) =>
        run = Some (Some (failure_label_aligned cx 8 Write 8), t, []) /\
        trace = [] /\ bytes t = bytes s /\ scratch_only s t /\
        get_reg S64 RAX t = a /\ get_reg S64 RCX t = base
    | _ => False
    end.
Proof.
  intros L E F Ptr Obj' Valid.
  destruct (fused_pointer_store_correct rt hs cx b i s m p a base c side v x symbols
    thread off marking L E F Ptr Obj' (fun Ok => proj1 (Valid Ok))) as [u [trace Store]].
  unfold pointer_round_trip.
  destruct (access_res m a c 8 Write 8) as [[[]|why|why]|] eqn:Access; try contradiction.
  - destruct Store as (Write & IR & Calls & id & r & -> & -> & Region & Result).
    destruct (Valid eq_refl) as [Inputs [D [R Apart]]].
    set (next := advance hs (fused_pointer_store cx b i p side v)).
    destruct (load_after_pointer_store rt next cx b (i + 1) s u m p a id r v x symbols
                thread off marking d dst root L E Ptr Access Region Inputs Result D R Apart)
      as [t [Read [Loaded Pair]]].
    exists t, trace. split.
    + rewrite <- (app_nil_r trace). exact (flow_continue rt hs _ _ _ _ _ _ _ _ Write Read).
    + split; [exact IR|]. split; [exact (read_after_pointer_store _ _ _ _ Access)|].
      split; [exact Loaded|]. split; [exact Calls|]. exists u, id, r. split; [reflexivity|]. auto.
  - destruct Store as [Failed [-> Rest]]. exists u, []. split.
    + eapply flow_exit; [exact Failed|apply store_failure_skips_load].
    + auto.
Qed.

(** A later instruction can still read live integers that use none
    of the three slots written by this pair. The IR environment now
    binds the load's destination to the original pointer. *)
Lemma round_trip_environment cx s u t m a base r x symbols off d dst root live e :
  slots_laid_out cx -> slot cx KAux = Some off ->
  slot cx (KTmp d) = Some dst -> slot cx (KLower (KTmp d)) = Some root ->
  store_result cx s u m a base r false (ptr_addr x) symbols (ptr_cap x) off ->
  load_result cx u t d dst root x symbols ->
  represents cx live e s ->
  let kept := fun n => live n /\ slot cx KAux <> slot cx (KTmp n) in
  represents cx (live_after_flight cx kept d) (put d (WPtr x) e) t.
Proof.
  intros L O D R [aux [Frame _]] Pair Rep kept.
  apply (load_result_represents _ _ _ _ _ _ _ _ _ _ L D R Pair).
  eapply (store_frame_represents cx s u off aux kept e L O Frame).
  - intros n [_ Away]. exact Away.
  - apply (represents_subset cx live kept e s); [intros n [Live _]; exact Live|exact Rep].
Qed.

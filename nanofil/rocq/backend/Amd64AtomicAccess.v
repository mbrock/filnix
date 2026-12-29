(** A checked atomic pointer access can call the [[runtime]] only
    after the [[capability]] check succeeds. We follow the emitted
    code from the two input slots to the failure label or through
    the call and any stores of its result.

    We assume a contract for each helper on a stable object. The
    contract describes the machine words it reads or writes and
    the frame it preserves. It leaves concurrent execution and
    the helper's implementation open. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Ops Validate.
From Backend Require Import Text Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Flight
  Amd64Access Amd64Flow Amd64PointerCheck Amd64Reload Amd64Origin
  Amd64Atomic Amd64Shadow Amd64AtomicSlot Amd64StoreFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The helper contracts

    The arguments include the checked address and its [[lower]]
    bound. The caller also sets the [[origin]] in its frame and
    passes the thread pointer for a store. *)

(** The load helper returns both words in registers. It leaves
    the same pair readable at the checked address. *)
Definition atomic_load_contract rt cx s a base origin :=
  forall call addr lower,
    atomic_load_args cx s a base origin call ->
    16 <= base < 2 ^ 48 -> base <= a -> a mod 8 = 0 ->
    atomic_pair cx call base a addr lower ->
    exists ret, call_helper rt atomic_load_symbol call = Some ret /\
      helper_frame cx call ret /\
      get_reg S64 RAX ret = addr /\ get_reg S64 RDX ret = lower /\
      atomic_pair cx ret base a addr lower.

(** The store helper publishes the supplied pair. Its choice of
    shadow representation can depend on the old slot. *)
Definition atomic_store_contract rt cx s a base origin thread addr lower :=
  forall call,
    atomic_store_args cx s a base origin thread addr lower call ->
    16 <= base < 2 ^ 48 -> base <= a -> a mod 8 = 0 ->
    outside_word cx call a ->
    exists ret, call_helper rt atomic_store_symbol call = Some ret /\
      helper_frame cx call ret /\ atomic_pair cx ret base a addr lower.

(** ## The caller's slots

    The check leaves the frame alone. The origin store changes
    the frame record, but all slots sit above that record. *)

Definition restored_slots cx s ret :=
  regs ret RBP = regs s RBP /\ frame_placed cx ret /\
  forall k off, slot cx k = Some off ->
    read_at S64 (bytes ret) (slot_address off ret) =
    read_at S64 (bytes s) (slot_address off s).

Lemma atomic_return_slots cx s origin call ret :
  slots_laid_out cx -> origin_layout cx ->
  origin_saved cx s origin call -> helper_frame cx call ret ->
  restored_slots cx s ret.
Proof.
  intros L O [R [_ [B _]]] [T [F Pres]].
  split; [congruence|]. split; [exact F|]. intros k off K.
  rewrite <- (slot_after_origin cx s origin k off O K).
  unfold slot_address. rewrite T, R.
  change (read_at S64 (bytes ret) (regs s RBP - off) =
          read_at S64 (write_at S64 (bytes s) (origin_address cx s) origin)
            (regs s RBP - off)).
  rewrite <- B. apply read_at_agree. intros j J.
  apply Pres. rewrite R. destruct (L _ _ K). cbn in J. lia.
Qed.

Lemma restored_slots_represents cx s ret live e :
  restored_slots cx s ret -> represents cx live e s -> represents cx live e ret.
Proof.
  intros [_ [_ Keep]] Rep n v i Live V K.
  rewrite (Keep _ _ K). exact (Rep n v i Live V K).
Qed.

(** The check supplies the primary word. Its scratch registers
    cannot affect the address of that word relative to the frame. *)
Local Lemma checked_word cx s u m a :
  scratch_only s u -> bytes u = bytes s -> get_reg S64 RAX u = a ->
  ready cx u m a S64 ->
  outside_word cx s a /\ read_at S64 (bytes s) a = load_bytes m a 8.
Proof.
  intros [M G] B A [Acc [Apart Addr]].
  split; [|now rewrite <- B]. split.
  - rewrite <- A. apply get_reg_range.
  - split.
    + unfold accessible in *. now rewrite <- M.
    + rewrite <- (G RBP) by discriminate. exact Apart.
Qed.

(** ## Checked loads

    A successful check supplies the address word. The shadow
    supplies the lower bound and confirms the same address if the
    slot holds a box. The two destination stores leave both words
    readable in the object. *)

Definition fused_atomic_load cx b i p side d :=
  inst_lines cx b i (PInst (FFused (aligned_check side 8 Read 8)
    (ALoadPointer d 0 Validate.atomic_load_effects (AtValue (Tmp p))))).

(** The contract and shadow matter only on the path through the
    helper. A rejected access reaches the failure label with its
    original address and lower bound in registers. *)
Theorem fused_atomic_load_correct rt hs cx b i s m p a base c side d :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  let run := run_flow rt hs (fused_atomic_load cx b i p side d) s in
  match access_res m a c 8 Read 8 with
  | Some (RVal _) =>
      forall symbols origin off root,
        origin_layout cx -> call_origin rt cx origin ->
        slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
        off <> root ->
        let x := mkPtr (load_bytes m a 8) (aux_at m a) in
        let lower := native_lower symbols (ptr_cap x) in
        stable_shadow cx s m base a (ptr_addr x) lower ->
        atomic_load_contract rt cx s a base origin ->
        exists call ret t,
          Ops.pointer_load_effects m a Validate.atomic_load_effects = Some x /\
          atomic_load_args cx s a base origin call /\
          call_helper rt atomic_load_symbol call = Some ret /\
          restored_slots cx s ret /\
          run = Some (None,t,[(atomic_load_symbol,call)]) /\
          pointer_slot cx t d (ptr_addr x) lower /\
          bytes t = flight_bytes ret off root (ptr_addr x) lower /\
          mapped t = mapped ret /\ regs t RBP = regs ret RBP /\
          atomic_slot cx t m base a symbols
  | Some (RTrap _) =>
      exists t, run = Some (Some (failure_label_aligned cx 8 Read 8),t,[]) /\
        bytes t = bytes s /\ scratch_only s t /\
        get_reg S64 RAX t = a /\ get_reg S64 RCX t = base
  | _ => False
  end.
Proof.
  intros L E F Ptr Obj run.
  set (xs := prefix_lines_aligned cx p side 8 Read 8).
  set (ys := raw_access cx b (decimal i)
    (ALoadPointer d 0 Validate.atomic_load_effects (AtValue (Tmp p)))).
  assert (Code : fused_atomic_load cx b i p side d = xs ++ ys).
  { unfold fused_atomic_load, xs, ys, prefix_lines_aligned. destruct side;
      cbn [aligned_check inst_lines access_place]; now rewrite app_assoc. }
  unfold run. rewrite Code.
  destruct (pointer_prefix rt hs cx s m p a base c side Read L E F Ptr Obj)
    as [u [Keep [B [A [C H]]]]].
  destruct (access_res m a c 8 Read 8) as [[[]|why|why]|] eqn:Access; try contradiction.
  - intros symbols origin off root O Res D R N [Same Shadow] Helper.
    set (x := mkPtr (load_bytes m a 8) (aux_at m a)).
    set (lower := native_lower symbols (ptr_cap x)).
    destruct H as [Prefix [Ready [Range [Le Al]]]].
    destruct (checked_word _ _ _ _ _ Keep B A Ready) as [Word Addr].
    destruct Keep as [M G].
    assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
    pose proof (frame_placed_preserved cx s u F BP M) as Placed.
    destruct (raw_atomic_load_correct rt (advance hs xs) cx b (decimal i) u p
      a base origin d off root L E Placed O Res A C D R N) as [call [Args Resume]].
    unfold atomic_load_args, origin_saved, origin_address in Args.
    rewrite BP, M, B in Args.
    assert (Saved : origin_saved cx s origin call) by exact (proj2 (proj2 Args)).
    assert (Pair : atomic_pair cx call base a (ptr_addr x) lower).
    { apply (atomic_pair_kept _ s _ _ _ _ _ (origin_keeps_words _ _ _ _ O Saved)).
      exact (conj Word (conj Addr Shadow)). }
    destruct (Helper call _ _ Args Range Le Al Pair)
      as [ret [Return [Frame [X [Y After]]]]].
    pose proof (atomic_return_slots _ _ _ _ _ L O Saved Frame) as Slots.
    destruct (Resume ret Return (proj1 (proj2 Frame)))
      as [t [Load [Dest [Bytes [Map Reg]]]]].
    rewrite X, Y in Dest, Bytes.
    exists call, ret, t. split; [exact (stable_read _ _ Same)|]. split; [exact Args|].
    split; [exact Return|]. split; [exact Slots|].
    split; [exact (flow_continue rt hs xs ys s u t [] _ None Prefix Load)|].
    split; [exact Dest|]. split; [exact Bytes|]. split; [exact Map|]. split; [exact Reg|].
    split; [exact Same|]. exact (atomic_pair_kept _ _ _ _ _ _ _
      (flight_keeps_words _ _ _ _ _ _ _ _ L D R Reg Map Bytes) After).
  - exists u. split; [|auto]. apply flow_exit with (t := u); [exact H|].
    apply avoids_atomic_load.
Qed.

(** ## Checked stores

    A store passes both words of the source pointer to the helper.
    We compare the published pair with the IR memory after the
    store and show what the next atomic load can read. *)

Definition fused_atomic_store cx b i p side v :=
  inst_lines cx b i (PInst (FFused (aligned_check side 8 Write 8)
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects))).

(** The contract describes only the machine slot. The IR check
    and the source representation determine the corresponding
    update of primary bytes and [[aux]] in the IR. *)
Theorem fused_atomic_store_correct rt hs cx b i s m p a base c side v :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  let run := run_flow rt hs (fused_atomic_store cx b i p side v) s in
  match access_res m a c 8 Write 8 with
  | Some (RVal _) =>
      forall symbols origin thread x,
        origin_layout cx -> call_origin rt cx origin -> thread_slot cx s thread ->
        let addr := ptr_addr x in
        let lower := native_lower symbols (ptr_cap x) in
        stored_pointer cx s v addr lower ->
        atomic_store_contract rt cx s a base origin thread addr lower ->
        exists call t m',
          atomic_store_args cx s a base origin thread addr lower call /\
          call_helper rt atomic_store_symbol call = Some t /\
          run = Some (None,t,[(atomic_store_symbol,call)]) /\
          restored_slots cx s t /\
          (exists plain, Ops.store_res Wp m a c (WPtr x) = Some (ok,plain) /\
            m_bytes plain = m_bytes m' /\ m_aux plain = m_aux m') /\
          Ops.pointer_store_effects a x m Validate.atomic_store_effects = Some m' /\
          Ops.pointer_load_effects m' a Validate.atomic_load_effects = Some x /\
          atomic_slot cx t m' base a symbols
  | Some (RTrap _) =>
      exists t, run = Some (Some (failure_label_aligned cx 8 Write 8),t,[]) /\
        bytes t = bytes s /\ scratch_only s t /\
        get_reg S64 RAX t = a /\ get_reg S64 RCX t = base
  | _ => False
  end.
Proof.
  intros L E F Ptr Obj run.
  set (xs := prefix_lines_aligned cx p side 8 Write 8).
  set (ys := raw_access cx b (decimal i)
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects)).
  assert (Code : fused_atomic_store cx b i p side v = xs ++ ys).
  { unfold fused_atomic_store, xs, ys, prefix_lines_aligned. destruct side;
      cbn [aligned_check inst_lines access_place]; now rewrite app_assoc. }
  unfold run. rewrite Code.
  destruct (pointer_prefix rt hs cx s m p a base c side Write L E F Ptr Obj)
    as [u [Keep [B [A [C H]]]]].
  destruct (access_res m a c 8 Write 8) as [[[]|why|why]|] eqn:Access; try contradiction.
  - intros symbols origin thread x O Res Thread Source Helper.
    destruct H as [Prefix [Ready [Range [Le Al]]]].
    destruct (checked_word _ _ _ _ _ Keep B A Ready) as [Word _].
    destruct Keep as [M G].
    assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
    pose proof (frame_placed_preserved cx s u F BP M) as Placed.
    assert (T : thread_slot cx u thread).
    { unfold thread_slot, slot_address. now rewrite BP, B. }
    pose proof (stored_pointer_preserved _ _ _ _ _ _ BP B Source) as V.
    destruct (raw_atomic_store_correct rt (advance hs xs) cx b (decimal i) u p
      a base origin thread v _ _ L E Placed O Res A C T V) as [call [Args Resume]].
    unfold atomic_store_args, origin_saved, origin_address in Args.
    rewrite BP, M, B in Args.
    assert (Saved : origin_saved cx s origin call).
    { now destruct Args as [_ [_ [_ [_ [_ Saved]]]]]. }
    destruct (origin_keeps_words _ _ _ _ O Saved _ Word) as [Mapped _].
    destruct (Helper call Args Range Le Al Mapped) as [t [Return [Frame Pair]]].
    pose proof (atomic_return_slots _ _ _ _ _ L O Saved Frame) as Slots.
    destruct (stored_pointer_range _ _ _ _ _ Source) as [Fit _].
    destruct (atomic_write_readback cx t m base a c x symbols Access Fit Pair)
      as [m' Effects].
    exists call, t, m'. split; [exact Args|]. split; [exact Return|].
    split; [exact (flow_continue rt hs xs ys s u t [] _ None Prefix (Resume t Return))|].
    exact (conj Slots Effects).
  - exists u. split; [|auto]. apply flow_exit with (t := u); [exact H|].
    apply avoids_atomic_store.
Qed.

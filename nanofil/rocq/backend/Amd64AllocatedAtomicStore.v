(** A function with a frame records its catching [[origin]] on
    entry. The register emitter uses that origin for an atomic
    pointer store. It moves the checked address and its [[lower]]
    bound out of the way, loads three more arguments and calls
    the [[runtime]] without writing the frame again.

    We start the fragment with the origin in place. We follow the
    argument moves and prove that the helper sees both words of
    each pointer and the thread. We compare the resulting slot with
    the IR update under the helper's contract on a stable object. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Flight
  Amd64Access Amd64Flow Amd64Reload Amd64IR Amd64PointerCheck Amd64Shadow
  Amd64StoreFrame Amd64PointerStore Amd64Origin Amd64Atomic Amd64AtomicSlot
  Amd64AtomicAccess Amd64ReusedCheck Amd64PointerSpan Amd64AllocatedHome
  Amd64AllocatedCheck Amd64AllocatedPair Amd64Callee Amd64AllocatedReload
  Amd64AllocatedPointerStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The helper interface

    Both backends pass the same registers and the same origin.
    The following contract asks what the helper can observe at the
    call, independently of when the caller installed that origin. *)

Definition atomic_store_entry cx a base origin thread addr lower call :=
  get_reg S64 RDI call = thread /\ get_reg S64 RSI call = a /\
  get_reg S64 RDX call = base /\ get_reg S64 RCX call = addr /\
  get_reg S64 R8 call = lower /\
  read_at S64 (bytes call) (origin_address cx call) = origin.

Definition atomic_store_helper rt cx a base origin thread addr lower :=
  forall call, atomic_store_entry cx a base origin thread addr lower call ->
    16 <= base < 2 ^ 48 -> base <= a -> a mod 8 = 0 ->
    outside_word cx call a ->
    exists ret, call_helper rt atomic_store_symbol call = Some ret /\
      helper_frame cx call ret /\ atomic_pair cx ret base a addr lower.

Lemma stack_atomic_store_contract rt cx s a base origin thread addr lower :
  atomic_store_helper rt cx a base origin thread addr lower ->
  atomic_store_contract rt cx s a base origin thread addr lower.
Proof.
  intros Helper call [T [A [B [X [Y [_ [_ [_ O]]]]]]]].
  apply Helper. exact (conj T (conj A (conj B (conj X (conj Y O))))).
Qed.

(** ## Moving the arguments

    The destination arrives in the two registers that the check
    used. Moving it to the second and third argument registers
    leaves the homes of the value and the thread intact. *)

Definition atomic_moves rc v :=
  [ins "mov" "q" [reg "rax"; reg "rsi"]; ins "mov" "q" [reg "rcx"; reg "rdx"]]
  ++ slot_load (rc_cx rc) KThread "rdi" ++ rload rc v L "c" ++ rlower_load rc v "r8".

Lemma atomic_moves_correct rt hs rc s a base origin thread v addr lower :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  read_at S64 (bytes s) (origin_address cx s) = origin ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  thread_slot cx s thread -> allocated_source rc s v addr lower ->
  exists call, run_flow rt hs (atomic_moves rc v) s = Some (None,call,[]) /\
    atomic_store_entry cx a base origin thread addr lower call /\
    regs call RBP = regs s RBP /\ mapped call = mapped s /\ bytes call = bytes s /\
    callee_preserved s call.
Proof.
  intros cx L E F O <- <- T V.
  set (u := set_reg S64 RDX (get_reg S64 RCX s) (set_reg S64 RSI (get_reg S64 RAX s) s)).
  set (w := set_reg S64 RDI thread u).
  set (y := set_reg S64 RCX addr w).
  pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
  pose proof (frame_placed_preserved cx s w F eq_refl eq_refl) as W.
  pose proof (frame_placed_preserved cx s y F eq_refl eq_refl) as Y.
  assert (Vw : allocated_source rc w v addr lower).
  { apply (allocated_source_kept rc s w); try reflexivity; [intros r; destruct r; reflexivity|exact V]. }
  assert (Vy : allocated_source rc y v addr lower).
  { apply (allocated_source_kept rc s y); try reflexivity; [intros r; destruct r; reflexivity|exact V]. }
  exists (set_reg S64 R8 lower y). split.
  - apply checked_flow. unfold atomic_moves.
    rewrite run_check_app. change (run_check hs
      [ins "mov" "q" [reg "rax"; reg "rsi"]; ins "mov" "q" [reg "rcx"; reg "rdx"]] s)
      with (@Some (option string * machine) (None,u)).
    cbn beta iota. rewrite run_check_app, (thread_load cx u thread _ L E U T).
    rewrite run_check_app, (allocated_source_load _ _ _ _ _ _ "c" RCX eq_refl eq_refl L E W Vw).
    exact (allocated_source_lower_load _ _ _ _ _ _ "r8" R8 eq_refl L E Y Vy).
  - split.
    + assert (Thread : 0 <= thread < size_modulus S64).
      { destruct T as [off [_ <-]]. apply read_at_range. }
      destruct (allocated_source_range _ _ _ _ _ V) as [Addr Lower].
      unfold atomic_store_entry, y, w, u.
      do 5 (split;
        [ repeat rewrite get_set_reg_other by discriminate;
          rewrite get_set_reg_same by reflexivity;
          apply wrap_small; auto using get_reg_range
        | ]).
      exact O.
    + do 3 (split; [reflexivity|]). intros r _. destruct r; reflexivity.
Qed.

Theorem allocated_atomic_store rt hs rc b index s p a base origin thread v addr lower :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  read_at S64 (bytes s) (origin_address cx s) = origin ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  thread_slot cx s thread -> allocated_source rc s v addr lower ->
  exists call, atomic_store_entry cx a base origin thread addr lower call /\
    regs call RBP = regs s RBP /\ mapped call = mapped s /\ bytes call = bytes s /\
    callee_preserved s call /\
    forall ret, call_helper rt atomic_store_symbol call = Some ret ->
      run_flow rt hs (rraw_access rc b index
        (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects)) s =
        Some (None, ret, [(atomic_store_symbol,call)]).
Proof.
  intros cx L E F O A C T V.
  destruct (atomic_moves_correct rt hs rc s a base origin thread v addr lower L E F O A C T V)
    as [call [Run [Args [BP [M [B Homes]]]]]].
  exists call. split; [exact Args|]. split; [exact BP|]. split; [exact M|].
  split; [exact B|]. split; [exact Homes|]. intros ret Return.
  assert (Code : rraw_access rc b index
     (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects) =
     atomic_moves rc v ++ [ins0 "call" [plt atomic_store_symbol]]).
  { cbn [rraw_access Validate.atomic_store_effects flat_map rpointer_store_effect].
    rewrite app_nil_r. unfold atomic_moves. rewrite !app_assoc. reflexivity. }
  rewrite Code.
  eapply flow_continue with (events := []) (more := [(atomic_store_symbol,call)]);
    [exact Run|now apply helper_call].
Qed.

(** The argument moves leave every byte of the frame alone. On
    return, the helper's preservation of the frame therefore gives
    back the caller's original slots. *)
Lemma atomic_store_slots cx s call ret :
  slots_laid_out cx -> regs call RBP = regs s RBP -> bytes call = bytes s ->
  helper_frame cx call ret -> restored_slots cx s ret.
Proof.
  intros L R B [T [F Pres]]. split; [congruence|]. split; [exact F|].
  intros k i K. unfold slot_address. rewrite T, <- R, <- B.
  apply read_at_agree. intros j J. apply Pres. destruct (L _ _ K). cbn in J. lia.
Qed.

(** ## The checked atomic store

    A successful check establishes the range and alignment that
    the helper needs. The call publishes the same pointer that an
    atomic IR load would read back. A failed check reaches neither
    the argument moves nor the call. *)

Theorem allocated_atomic_store_pair ge cfg b rest j e m p q earlier side v rt hs rc i s
    a base c symbols origin thread x n rights al :
  let cx := rc_cx rc in
  supported_check n al -> covers_operand Validate.XPtr Write n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  let addr := ptr_addr x in
  let lower := native_lower symbols (ptr_cap x) in
  (access_res m a c n rights al = Some ok ->
    value_x ge e' P v = Some (WPtr x) /\
    call_origin rt cx origin /\ read_at S64 (bytes s) (origin_address cx s) = origin /\
    thread_slot cx s thread /\ allocated_source rc s v addr lower /\
    atomic_store_helper rt cx a base origin thread addr lower) ->
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (RawStorePointer 0 v (Tmp q) Validate.atomic_store_effects) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    e' (store_atomic m a x)
    (fun t trace => exists call,
       trace = [(atomic_store_symbol,call)] /\
       call_origin rt cx origin /\ atomic_store_entry cx a base origin thread addr lower call /\
       callee_preserved s call /\ call_helper rt atomic_store_symbol call = Some t /\
       restored_slots cx s t /\
       Ops.pointer_load_effects (store_atomic m a x) a Validate.atomic_load_effects = Some x /\
       atomic_slot cx t (store_atomic m a x) base a symbols).
Proof.
  intros cx N Cover Env L E F Ptr Heap e' addr lower Valid.
  refine (allocated_pair ge cfg b rest j e m p q earlier side _
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects)
    rt hs rc i s a base c S64 n rights al
    _ _ _ N (proj1 Cover) Env L E F Ptr Heap _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - now apply avoids_allocated_pointer_store.
  - intro Access. destruct (Valid Access) as [Value [Link [Origin [Thread [Source Helper]]]]].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ _ Cover Heap Access)
      as [Pass [Word Range]].
    destruct (pointer_bounds _ _ _ _ _ _ _ _ Word Pass) as [_ [Le Al]].
    split.
    + exact (store_pointer_step ge cfg b rest j e m q a c v Validate.atomic_store_effects x
               (store_atomic m a x) (allocated_address_exact _ _ _ _ _ Ptr) Pass eq_refl Value).
    + intros u Keep B A C [Acc [Apart _]].
      pose proof (allocated_source_preserved _ _ _ _ _ _ Keep B Source) as Val.
      destruct Keep as [M G].
      assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
      pose proof (frame_placed_preserved cx s u F BP M) as Placed.
      assert (T : thread_slot cx u thread).
      { unfold thread_slot, slot_address. now rewrite BP, B. }
      assert (O : read_at S64 (bytes u) (origin_address cx u) = origin).
      { unfold origin_address. now rewrite BP, B. }
      destruct (allocated_atomic_store rt (advance hs (allocated_prefix rc p side n rights al))
        rc b (decimal i) u p a base origin thread v addr lower L E Placed O A C T Val)
        as [call [Args [R [Map [Bytes [Saved Resume]]]]]].
      assert (Out : outside_word cx call a).
      { split; [rewrite <- A; apply get_reg_range|]. split.
        - unfold accessible. now rewrite Map.
        - now rewrite R. }
      destruct (Helper call Args Range Le Al Out) as [t [Return [Frame Pair]]].
      rewrite BP in R. rewrite B in Bytes.
      pose proof (atomic_store_slots _ _ _ _ L R Bytes Frame) as Slots.
      destruct (allocated_source_range _ _ _ _ _ Source) as [Fit _].
      destruct (atomic_write_readback cx t m base a c x symbols Pass Fit Pair)
        as [m' [_ [Store Post]]].
      change (Some (store_atomic m a x) = Some m') in Store. injection Store as <-.
      exists t, [(atomic_store_symbol,call)]. split; [exact (Resume t Return)|].
      exists call. split; [reflexivity|]. split; [exact Link|]. split; [exact Args|].
      split.
      * intros r H. rewrite (Saved r H). apply G; destruct r; discriminate.
      * exact (conj Return (conj Slots Post)).
Qed.

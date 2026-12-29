(** An atomic pointer load returns the address and [[lower]] bound
    in two registers. The allocator can keep the address in a
    register or spill it. It always writes the lower bound to the
    destination's [[root]].

    We follow the native instructions before and after the helper.
    We assume the helper's contract on a stable object only after
    the check passes. We track the registers that a later access
    can still read if the helper respects the calling convention. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Flight
  Amd64Access Amd64Flow Amd64IR Amd64PointerCheck Amd64Shadow Amd64PointerLoad
  Amd64Origin Amd64Atomic Amd64AtomicSlot Amd64AtomicAccess
  Amd64ReusedCheck Amd64PointerSpan Amd64AllocatedHome Amd64AllocatedCheck
  Amd64AllocatedPair Amd64AllocatedPointerLoad Amd64Callee.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The helper call

    The arguments and the [[origin]] are the same as for the
    stack backend. The two paths differ only in the moves that
    save the result. *)

(** The helper returns the lower bound in the data register.
    The code copies it into the register used by pointer moves. *)
Lemma allocated_atomic_return rt hs rc ret d l root :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx ret ->
  pointer_destination rc d l root ->
  exists t,
    run_flow rt hs (ins "mov" "q" [reg "rdx"; reg "rcx"] :: rflight_store rc d) ret =
      Some (None,t,[]) /\
    allocated_load_result rc ret t d l root (get_reg S64 RAX ret) (get_reg S64 RDX ret).
Proof.
  intros cx L E F Dest.
  set (u := set_reg S64 RCX (get_reg S64 RDX ret) ret).
  pose proof (frame_placed_preserved cx ret u F eq_refl eq_refl) as U.
  destruct (allocated_flight_store rc u d l root (fun j => hs (S j)) L E U Dest)
    as [t [Save Result]].
  assert (C : get_reg S64 RCX u = get_reg S64 RDX ret).
  { unfold u. rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range. }
  exists t. split; [apply checked_flow; exact Save|].
  rewrite C in Result.
  refine (allocated_load_result_kept _ ret u _ _ _ _ _ _ eq_refl eq_refl eq_refl _ Result).
  intro r. apply regs_set_reg_other. destruct r; discriminate.
Qed.

(** The argument state is independent of the helper. Any
    successful return with a mapped frame can resume execution. *)
Theorem allocated_atomic_load rt hs rc b index s p a base origin d l root :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  origin_layout cx -> call_origin rt cx origin ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  pointer_destination rc d l root ->
  exists call, atomic_load_args cx s a base origin call /\ saved_through rt [] s call /\
    forall ret, call_helper rt atomic_load_symbol call = Some ret ->
      frame_placed cx ret ->
      exists t,
        run_flow rt hs (rraw_access rc b index
          (ALoadPointer d 0 Validate.atomic_load_effects (AtValue (Tmp p)))) s =
          Some (None,t,[(atomic_load_symbol,call)]) /\
        allocated_load_result rc ret t d l root (get_reg S64 RAX ret) (get_reg S64 RDX ret).
Proof.
  intros cx L E F O C A B Dest.
  destruct (atomic_load_setup rt hs cx s a base origin E F O C A B)
    as [call [Run [Args Keep]]].
  exists call. split; [exact Args|]. split; [exact Keep|]. intros ret Return Frame.
  set (invoke := [ins0 "call" [plt atomic_load_symbol]]).
  set (after := advance (advance hs (atomic_load_setup_lines cx)) invoke).
  destruct (allocated_atomic_return rt after rc ret d l root L E Frame Dest)
    as [t [Save Result]].
  exists t. split; [|exact Result].
  change (run_flow rt hs (atomic_load_setup_lines cx ++ invoke ++
    ins "mov" "q" [reg "rdx"; reg "rcx"] :: rflight_store rc d) s =
    Some (None,t,[(atomic_load_symbol,call)])).
  eapply flow_continue with (events := []) (more := [(atomic_load_symbol,call)]);
    [exact Run|].
  eapply flow_continue with (events := [(atomic_load_symbol,call)]) (more := []);
    [apply helper_call; exact Return|exact Save].
Qed.

(** ## What survives the call

    The destination stores cannot overwrite the object, the
    shadow entry or the words of a box. A live pointer in a
    different home also survives when its address is spilled
    or kept in a register that the helper preserves. *)

Lemma allocated_flight_keeps_words rc ret t d l root addr lower :
  let cx := rc_cx rc in
  slots_laid_out cx -> allocated_load_result rc ret t d l root addr lower ->
  keeps_outside_words cx ret t.
Proof.
  intros cx L [[Loc [Root _]] _ _ _ Bytes BP Map _] a Word. split.
  - unfold outside_word, accessible. now rewrite BP, Map.
  - destruct Word as [_ [_ Apart]]. pose proof (L _ _ Root).
    rewrite Bytes. unfold allocated_flight_bytes.
    rewrite read_write_at_apart by (cbn; unfold slot_address; lia).
    pose proof (home_cases _ _ _ Loc) as Home. destruct l; try reflexivity.
    pose proof (L _ _ (proj2 Home)). apply read_write_at_apart.
    cbn. unfold slot_address. lia.
Qed.

(** The preparation instructions leave all home registers alone.
    The calling convention need only cover the callee-saved ones. *)
Lemma atomic_setup_keeps_homes rt s u call :
  scratch_only s u -> saved_through rt [] u call -> callee_preserved s call.
Proof.
  intros [_ G] Save r _. transitivity (regs u (home_register r)).
  - apply Save; try (destruct r; discriminate). intros f x t H. contradiction.
  - apply G; destruct r; discriminate.
Qed.

(** A later access can reuse an unrelated pointer if neither
    component shares a home with the loaded pair. The assumption
    about preserved registers concerns the actual helper call. *)
Lemma pointer_after_atomic_load rc s call ret t d l root addr lower p a base :
  slots_laid_out (rc_cx rc) ->
  callee_preserved s call -> callee_preserved call ret ->
  restored_slots (rc_cx rc) s ret -> allocated_load_result rc ret t d l root addr lower ->
  survives_call rc p ->
  away_from_result rc (KTmp p) l root -> away_from_result rc (KLower (KTmp p)) l root ->
  allocated_pointer rc s p a base -> allocated_pointer rc t p a base.
Proof.
  intros L Setup Helper [_ [_ Slots]] Result Live Home Root Ptr.
  apply (pointer_after_allocated_load _ _ _ _ _ _ _ _ _ _ _ L Result Home Root).
  apply (pointer_transfer rc s ret p a base); [|intros k i _; apply Slots|exact Ptr].
  intros r H. apply (callee_preserved_trans _ _ _ Setup Helper). now apply Live.
Qed.

(** ## Executing the checked pair

    The successful check gives the primary word at the checked
    address. The shadow agrees with this word even when it points
    to a box. The origin store leaves both representations intact
    when control reaches the helper. *)

Theorem allocated_atomic_load_pair ge cfg b rest j e m p q earlier side d rt hs rc i s
    a base c symbols origin l root n rights al :
  let cx := rc_cx rc in
  supported_check n al -> covers_operand Validate.XPtr Read n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  let x := loaded_ptr m a in
  let lower := native_lower symbols (ptr_cap x) in
  (access_res m a c n rights al = Some ok ->
    origin_layout cx /\ call_origin rt cx origin /\ pointer_destination rc d l root /\
    stable_shadow cx s m base a (ptr_addr x) lower /\
    atomic_load_contract rt cx s a base origin) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (Let d P (RawLoadPointer 0 Validate.atomic_load_effects) [Tmp q]) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    (put d (WPtr x) e') m
    (fun t trace => exists call ret,
       trace = [(atomic_load_symbol,call)] /\
       atomic_load_args cx s a base origin call /\ callee_preserved s call /\
       call_helper rt atomic_load_symbol call = Some ret /\
       restored_slots cx s ret /\ allocated_load_result rc ret t d l root (ptr_addr x) lower /\
       atomic_slot cx t m base a symbols).
Proof.
  intros cx N Cover Env L E F Ptr Heap x lower Valid e'.
  refine (allocated_pair ge cfg b rest j e m p q earlier side _
    (ALoadPointer d 0 Validate.atomic_load_effects (AtValue (Tmp p)))
    rt hs rc i s a base c S64 n rights al
    _ _ _ N (proj1 Cover) Env L E F Ptr Heap _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - now apply avoids_allocated_pointer_load.
  - intro Access. destruct (Valid Access) as [O [Link [Dest [[Same Shadow] Helper]]]].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ _ Cover Heap Access)
      as [Pass [Word Range]].
    destruct (pointer_bounds _ _ _ _ _ _ _ _ Word Pass) as [_ [Le Al]].
    split.
    + exact (load_pointer_step ge cfg b rest j e m q a c d Validate.atomic_load_effects x
               (allocated_address_exact _ _ _ _ _ Ptr) Pass (stable_read _ _ Same)).
    + intros u Keep B A C [Acc [Apart Addr]].
      destruct Keep as [M G].
      assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
      pose proof (frame_placed_preserved cx s u F BP M) as Placed.
      destruct (allocated_atomic_load rt (advance hs (allocated_prefix rc p side n rights al))
        rc b (decimal i) u p a base origin d l root L E Placed O Link A C Dest)
        as [call [Args [Save Resume]]].
      pose proof (atomic_setup_keeps_homes rt s u call (conj M G) Save) as Homes.
      unfold atomic_load_args, origin_saved, origin_address in Args.
      rewrite BP, M, B in Args.
      assert (Saved : origin_saved cx s origin call) by exact (proj2 (proj2 Args)).
      assert (Pair : atomic_pair cx call base a (ptr_addr x) lower).
      { apply (atomic_pair_kept _ s _ _ _ _ _ (origin_keeps_words _ _ _ _ O Saved)).
        split.
        - split; [exact (allocated_word_range _ _ _ _ (proj1 Ptr))|].
          unfold accessible in Acc. rewrite M in Acc. rewrite BP in Apart.
          exact (conj Acc Apart).
        - rewrite B in Addr. exact (conj Addr Shadow). }
      destruct (Helper call _ _ Args Range Le Al Pair)
        as [ret [Return [Frame [X [Y After]]]]].
      pose proof (atomic_return_slots _ _ _ _ _ L O Saved Frame) as Slots.
      destruct (Resume ret Return (proj1 (proj2 Frame))) as [t [Run Result]].
      rewrite X, Y in Result.
      exists t, [(atomic_load_symbol,call)]. split; [exact Run|].
      exists call, ret. split; [reflexivity|]. split; [exact Args|]. split; [exact Homes|].
      split; [exact Return|]. split; [exact Slots|]. split; [exact Result|].
      split; [exact Same|]. exact (atomic_pair_kept _ _ _ _ _ _ _
        (allocated_flight_keeps_words _ _ _ _ _ _ _ _ L Result) After).
Qed.

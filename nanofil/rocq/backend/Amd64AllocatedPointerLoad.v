(** The register allocator can keep a pointer address in a
    register or spill it to the frame. The [[lower]] bound stays
    in a [[root]] slot in either case. We follow a checked pointer
    load through the two writes to its destination.

    The check can cover more than one field. Even if only a
    later field lies outside the object, the failure branch must
    skip the shadow lookup and both destination writes. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64IR Amd64Shadow Amd64PointerLoad Amd64ReusedCheck Amd64PointerSpan
  Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedPair Amd64FailAccess.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Saving a pointer

    A spilled address must occupy a different word from the root.
    A register destination must take the full 64-bit address. The
    allocator's scratch registers never serve as destinations. *)

Definition pointer_destination rc d l root :=
  key_pm_loc rc (KTmp d) = Some l /\
  slot (rc_cx rc) (KLower (KTmp d)) = Some root /\
  l <> PmSlot root /\
  match l with PmReg _ => temp_is_w rc d = false | _ => True end.

Definition allocated_flight_bytes s l root addr lower :=
  write_at S64 (home_bytes s l addr) (slot_address root s) lower.

(** Both register and spill destinations leave the two result
    words in the scratch registers too. The byte equation records
    the exact writes to the caller's frame. *)
Record allocated_load_result rc s t d l root addr lower : Prop := {
  saved_destination : pointer_destination rc d l root;
  saved_pointer : allocated_pointer rc t d addr lower;
  saved_address : get_reg S64 RAX t = addr;
  saved_lower : get_reg S64 RCX t = lower;
  saved_bytes : bytes t = allocated_flight_bytes s l root addr lower;
  saved_base : regs t RBP = regs s RBP;
  saved_map : mapped t = mapped s;
  saved_homes : forall r, PmReg r <> l -> regs t (home_register r) = regs s (home_register r)
}.

(** For a spill, the code after the lookup agrees with the stack
    backend's two stores. For a register, only the root store
    reaches memory. *)
Theorem allocated_flight_store rc s d l root hs :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_destination rc d l root ->
  exists t, run_check hs (rflight_store rc d) s = Some (None,t) /\
    allocated_load_result rc s t d l root (get_reg S64 RAX s) (get_reg S64 RCX s).
Proof.
  intros cx L E F Dest.
  destruct Dest as [Home [Root [Apart Class]]].
  pose proof (home_cases _ _ _ Home) as Loc.
  unfold rflight_store, rstore_key. destruct l as [r|off|]; [| |contradiction].
  - rewrite Loc, Class.
    set (u := set_reg S64 (home_register r) (get_reg S64 RAX s) s).
    assert (BP : regs u RBP = regs s RBP) by (unfold u; apply regs_set_reg_other;
      destruct r; discriminate).
    assert (C : get_reg S64 RCX u = get_reg S64 RCX s) by
      (unfold u; apply get_set_reg_other; destruct r; discriminate).
    pose proof (frame_placed_preserved cx s u F BP eq_refl) as U.
    set (t := set_bytes (write_at S64 (bytes s) (slot_address root s) (get_reg S64 RCX s)) u).
    exists t. split.
    + rewrite run_check_app.
      assert (Move : run_check hs
        [ins "mov" (class_suffix false) [reg "rax"; reg (hreg_at r false)]] s = Some (None,u)).
      { destruct r; reflexivity. }
      rewrite Move, (slot_store_word _ _ _ _ "rcx" RCX _ L E U Root eq_refl), C.
      unfold slot_address. rewrite BP. reflexivity.
    + constructor.
      * exact (conj Home (conj Root (conj Apart Class))).
      * split.
        -- exists (PmReg r). split; [exact Home|]. cbn [read_home].
           unfold t, u. rewrite get_reg_set_bytes, get_set_reg_same by reflexivity.
           apply wrap_small, get_reg_range.
        -- exists root. split; [exact Root|]. unfold slot_address, t.
           rewrite regs_set_bytes, BP, bytes_set_bytes, read_write_at_same.
           apply wrap_small, get_reg_range.
      * unfold t, u. rewrite get_reg_set_bytes, get_set_reg_other by (destruct r; discriminate).
        reflexivity.
      * exact C.
      * reflexivity.
      * exact BP.
      * reflexivity.
      * intros r' N. unfold t, u. rewrite regs_set_bytes.
        apply regs_set_reg_other. intro Eq. apply home_register_injective in Eq. congruence.
  - destruct Loc as [Reg Slot]. rewrite Reg.
    destruct (flight_store_correct cx s d off root hs L E F Slot Root ltac:(congruence))
      as [t [Run [Pair [B [M G]]]]].
    exists t. split; [exact Run|]. constructor.
    + exact (conj Home (conj Root (conj Apart Class))).
    + destruct Pair as [i [j [I [J [A C]]]]]. fold cx in Slot. rewrite Slot in I. injection I as <-.
      split; [exists (PmSlot off); auto|exists j; auto].
    + unfold get_reg. now rewrite G.
    + unfold get_reg. now rewrite G.
    + exact B.
    + now rewrite G.
    + exact M.
    + intros. now rewrite G.
Qed.

(** ## Other live values

    The destination may take the home of a dead temporary. A live
    integer needs a different home. For another live pointer we
    check its root against both writes as well. *)

Lemma allocated_load_result_kept rc s u t d l root addr lower :
  bytes u = bytes s -> mapped u = mapped s -> regs u RBP = regs s RBP ->
  (forall r, regs u (home_register r) = regs s (home_register r)) ->
  allocated_load_result rc u t d l root addr lower ->
  allocated_load_result rc s t d l root addr lower.
Proof.
  intros B M BP G [D V A C Bytes R Map Reg]. constructor; try assumption.
  - rewrite Bytes. destruct l; unfold allocated_flight_bytes, home_bytes, slot_address;
      now rewrite B, BP.
  - congruence.
  - congruence.
  - intros r Other. now rewrite Reg, G by assumption.
Qed.

Lemma slot_after_allocated_load rc s t d l root addr lower k off :
  slots_laid_out (rc_cx rc) ->
  allocated_load_result rc s t d l root addr lower ->
  slot (rc_cx rc) k = Some off -> PmSlot off <> l -> off <> root ->
  read_at S64 (bytes t) (slot_address off t) = read_at S64 (bytes s) (slot_address off s).
Proof.
  intros L [[D [Root _]] _ _ _ B BP _ _] Slot Away N.
  assert (A : slot_address off t = slot_address off s).
  { unfold slot_address. now rewrite BP. }
  rewrite A, B. unfold allocated_flight_bytes.
  rewrite (read_other_slot _ s _ _ _ _ _ _ L Root Slot) by congruence.
  pose proof (home_cases _ _ _ D) as Home. destruct l; try reflexivity.
  apply (read_other_slot _ s _ _ _ _ _ _ L (proj2 Home) Slot). congruence.
Qed.

Definition away_from_result rc k l root :=
  key_pm_loc rc k <> Some l /\ key_pm_loc rc k <> Some (PmSlot root).

Lemma word_after_allocated_load rc s t d l root addr lower n old :
  slots_laid_out (rc_cx rc) ->
  allocated_load_result rc s t d l root addr lower ->
  away_from_result rc (KTmp n) l root -> allocated_word rc s n old ->
  allocated_word rc t n old.
Proof.
  intros L Result [Away N] [here [K <-]]. rewrite K in Away, N.
  exists here. split; [exact K|]. pose proof (home_cases _ _ _ K) as H.
  destruct here as [r|off|]; [| |contradiction].
  - cbn [read_home]. unfold get_reg.
    now rewrite (saved_homes _ _ _ _ _ _ _ _ Result) by congruence.
  - exact (slot_after_allocated_load _ _ _ _ _ _ _ _ _ _ L Result
             (proj2 H) ltac:(congruence) ltac:(congruence)).
Qed.

Lemma pointer_after_allocated_load rc s t d l root addr lower p a base :
  slots_laid_out (rc_cx rc) ->
  allocated_load_result rc s t d l root addr lower ->
  away_from_result rc (KTmp p) l root -> away_from_result rc (KLower (KTmp p)) l root ->
  allocated_pointer rc s p a base -> allocated_pointer rc t p a base.
Proof.
  intros L Result Home [Away N] [Word [off [Slot V]]].
  split; [eapply word_after_allocated_load; eassumption|].
  exists off. split; [exact Slot|]. cbn [key_pm_loc] in Away, N.
  rewrite Slot in Away, N. cbn [option_map] in Away, N.
  rewrite (slot_after_allocated_load _ _ _ _ _ _ _ _ _ _ L Result Slot) by congruence.
  exact V.
Qed.

Lemma allocated_load_represents rc s t d l root addr lower live e x :
  slots_laid_out (rc_cx rc) ->
  allocated_load_result rc s t d l root addr lower ->
  allocated_represents rc live e s ->
  allocated_represents rc (fun n => n = d \/ (live n /\ away_from_result rc (KTmp n) l root))
    (put d (WPtr x) e) t.
Proof.
  intros L Result Rep n v Live V. rewrite lookup_put_name in V.
  destruct (name_eqb n d) eqn:Eq; [discriminate|].
  destruct Live as [->|[H Away]].
  - unfold name_eqb in Eq. now rewrite term_eqb_refl in Eq.
  - eapply word_after_allocated_load; [exact L|exact Result|exact Away|now apply Rep].
Qed.

(** ## Executing the checked load

    A failed check skips every effect and every destination
    write. A successful check leaves the address and lower bound
    in the registers used by the ordinary shadow lookup. *)

(** The allocated and stack instructions use the same labels
    inside the pointer protocol. Only their final moves differ. *)
Lemma avoids_allocated_pointer_load rc b i p d es n rights al :
  supported_check n al ->
  let dst := failure_label_aligned (rc_cx rc) n rights al in
  avoids dst (rraw_access rc b i (ALoadPointer d 0 es (AtValue (Tmp p)))) = true.
Proof.
  intros N dst.
  assert (Skip : avoids dst (raw_access (rc_cx rc) b i
      (ALoadPointer d 0 es (AtValue (Tmp p)))) = true).
  { apply avoids_raw_access; assumption. }
  cbn [raw_access] in Skip. cbn [rraw_access]. unfold avoids in Skip |- *.
  rewrite forallb_app in Skip |- *. apply andb_true_iff in Skip as [Effects _].
  rewrite Effects. unfold rflight_store, rstore_key, slot_store, with_slot.
  destruct (nm_find d (rc_reg rc)), (slot (rc_cx rc) (KTmp d)),
           (slot (rc_cx rc) (KLower (KTmp d))); reflexivity.
Qed.

(** The same shadow lookup serves a freshly checked pointer and
    a later access at an offset. In both cases the address register
    already contains the address of the field. *)
Theorem allocated_raw_pointer_load rt hs rc b index s u m p a base d l root symbols :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_destination rc d l root -> 16 <= base < 2 ^ 48 ->
  shadow_at s base a (native_lower symbols (aux_at m a)) ->
  scratch_only s u -> bytes u = bytes s ->
  get_reg S64 RAX u = a -> get_reg S64 RCX u = base -> ready cx u m a S64 ->
  exists t, run_flow rt hs (rraw_access rc b index
      (ALoadPointer d 0 load_effects (AtValue (Tmp p)))) u = Some (None,t,[]) /\
    allocated_load_result rc s t d l root (load_bytes m a 8) (native_lower symbols (aux_at m a)).
Proof.
  intros cx L E F Dest Range Shadow [M G] B A C Ready.
  set (effects := flat_map (pointer_load_effect cx b index) load_effects).
  destruct (load_effects_correct rt hs cx b index u m a base _
    A C Range Ready (shadow_kept _ _ _ _ _ B M Shadow))
    as [v [Load [X [Y [Bytes [Map Reg]]]]]].
  assert (BP : regs v RBP = regs s RBP) by (rewrite Reg, G by discriminate; reflexivity).
  pose proof (frame_placed_preserved cx s v F BP (eq_trans Map M)) as Placed.
  destruct (allocated_flight_store rc v d l root (advance hs effects) L E Placed Dest)
    as [t [Save Result]].
  exists t. split.
  - exact (flow_continue rt hs effects (rflight_store rc d) u v t [] [] None
            Load (checked_flow _ _ _ _ _ Save)).
  - rewrite X, Y in Result.
    refine (allocated_load_result_kept _ _ v _ _ _ _ _ _
      (eq_trans Bytes B) (eq_trans Map M) BP _ Result).
    intro r. rewrite Reg, G by (destruct r; discriminate). reflexivity.
Qed.

(** The next IR environment binds the destination to the primary
    word and its shadow capability. In the native machine, the
    address goes to its allocated home and the lower to its root. *)
Theorem allocated_pointer_load_pair ge cfg b rest j e m p q earlier side d rt hs rc i s
    a base c l root symbols n rights al :
  let cx := rc_cx rc in
  supported_check n al -> covers_operand Validate.XPtr Read n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  (access_res m a c n rights al = Some ok ->
    pointer_destination rc d l root /\
    shadow_at s base a (native_lower symbols (aux_at m a))) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (Let d P (RawLoadPointer 0 load_effects) [Tmp q]) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    (put d (WPtr (loaded_ptr m a)) e') m
    (fun t trace => trace = [] /\
      allocated_load_result rc s t d l root (load_bytes m a 8) (native_lower symbols (aux_at m a))).
Proof.
  intros cx N Cover Env L E F Ptr Heap Valid e'.
  refine (allocated_pair ge cfg b rest j e m p q earlier side _
    (ALoadPointer d 0 load_effects (AtValue (Tmp p))) rt hs rc i s a base c S64 n rights al
    _ _ _ N (proj1 Cover) Env L E F Ptr Heap _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - now apply avoids_allocated_pointer_load.
  - intro Access. destruct (Valid Access) as [Dest Shadow].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ _ Cover Heap Access)
      as [Pass [_ Range]]. split.
    + exact (load_pointer_step ge cfg b rest j e m q a c d load_effects (loaded_ptr m a)
               (allocated_address_exact _ _ _ _ _ Ptr) Pass eq_refl).
    + intros u Keep B A C Ready.
      destruct (allocated_raw_pointer_load rt (advance hs (allocated_prefix rc p side n rights al))
        rc b (decimal i) s u m p a base d l root symbols L E F Dest Range Shadow Keep B A C Ready)
        as [t [Run Result]].
      exists t, []. exact (conj Run (conj eq_refl Result)).
Qed.

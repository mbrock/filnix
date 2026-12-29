(** The register allocator can compute an address with a single
    instruction when an earlier [[check]] covers the access. A
    spilled pointer needs a reload first. We follow both paths
    and compare the emitted instructions with the IR step. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Runtime Ops Validate Semantics.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Flight
  Amd64RawLoad Amd64RawStore Amd64Access Amd64Fused Amd64Flow
  Amd64Shadow Amd64PointerLoad Amd64ReusedEvidence Amd64Reused
  Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedPointerLoad
  Amd64AllocatedLoad Amd64AllocatedStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Computing the address

    The signed displacement in a memory operand has the same
    range as the immediate in the addition after a reload. A
    pointer load also reads the [[lower]] bound from its root. *)

Definition allocated_reused_prefix rc p (both : bool) delta :=
  if both then rflight_load rc (Tmp p) ++ offset_lines delta
  else match nm_find p (rc_reg rc) with
       | Some r => [ins "lea" "q" [mem delta (hreg64 r); reg "rax"]]
       | None => rload rc (Tmp p) L "a" ++ offset_lines delta
       end.

Local Lemma home_lea rt hs s r delta :
  -2147483648 <= delta <= 2147483647 ->
  let a := raw_address (get_reg S64 (home_register r) s) delta in
  run_flow rt hs [ins "lea" "q" [mem delta (hreg64 r); reg "rax"]] s =
    Some (None,set_reg S64 RAX a s,[]).
Proof.
  intros Bound a.
  assert (Fits : fits_signed S32 delta = true).
  { rewrite fits_signed_iff. change (-2147483648 <= delta < 2147483648). lia. }
  assert (Mem : memory_operand (mem delta (hreg64 r)) =
                Some (mkAddress (home_register r) delta)).
  { unfold memory_operand, mem. destruct r; rewrite Fits; reflexivity. }
  assert (Step : flow_step rt (hs O) (ins "lea" "q" [mem delta (hreg64 r); reg "rax"]) s =
                 Some (None,set_reg S64 RAX a s,[])).
  { change (match memory_operand (mem delta (hreg64 r)) with
            | Some loc => Some (@None string,set_reg S64 RAX (effective_address loc s) s,([] : calls))
            | None => None end = Some (None,set_reg S64 RAX a s,[])).
    rewrite Mem. reflexivity. }
  unfold run_flow. cbn [forward]. rewrite Step. reflexivity.
Qed.

Lemma allocated_reused_address rt hs rc s p a base (both : bool) delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  (if both then allocated_pointer rc s p a base else allocated_word rc s p a) ->
  -2147483648 <= delta <= 2147483647 ->
  exists t, run_flow rt hs (allocated_reused_prefix rc p both delta) s = Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a delta /\ (both = true -> get_reg S64 RCX t = base) /\
    bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr Bound. unfold allocated_reused_prefix. destruct both.
  - destruct (allocated_flight_load rc s p a base hs L E F Ptr)
      as [u [Load [A [B [Bytes [Map Reg]]]]]].
    destruct (offset_correct (advance hs (rflight_load rc (Tmp p))) u a delta A Bound)
      as [t [Add [Addr [Same [M G]]]]].
    exists t. split.
    + apply checked_flow. rewrite run_check_app, Load. exact Add.
    + split; [exact Addr|]. split.
      * intros _. unfold get_reg. rewrite G by discriminate. exact B.
      * split; [congruence|]. split; [congruence|]. intros g X C D.
        now rewrite G, Reg by assumption.
  - destruct Ptr as [l [Loc <-]]. pose proof (home_cases _ _ _ Loc) as Home.
    destruct l as [r|off|]; [| |contradiction].
    + rewrite Home. eexists. split; [apply home_lea; exact Bound|].
      split.
      * rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
      * split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
        intros. now apply regs_set_reg_other.
    + destruct Home as [Spill Slot].
      assert (Address : address_slot cx s p (read_home s (PmSlot off))) by (exists off; auto).
      destruct (reused_address hs cx s p _ base false delta L E F Address Bound)
        as [t [Run Post]].
      exists t. split; [|exact Post]. unfold rload. rewrite Spill.
      now apply checked_flow.
Qed.

(** ## Reused integer accesses

    The live IR proof gives permission at the adjusted address.
    The integer instructions only need the address in the
    allocated home. They leave the root alone. *)

Theorem allocated_reused_load_correct rt hs rc b i single pr rest ge fr live s m p pp base
    q d k t delta z l :
  let cx := rc_cx rc in
  let src := Let d k (RawLoad t delta) [Tmp q] in
  let op := FReused (ALoad d k t delta (AtValue (Tmp p))) in
  let a := raw_address (ptr_addr pp) delta in
  let v := loaded_integer t k (load_bytes m a (Z.of_nat (size_bytes z))) in
  let e := Semantics.fr_env fr in
  Fuse.fused_step single pr src rest = Some (op,false) ->
  integer_load t k = Some z ->
  lookup q e = Some (WPtr pp) -> reuse_evidence m pp src q ->
  Runtime.objects_fit (m_regions m) -> reused_object cx s m pp base ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_represents rc live e s -> key_pm_loc rc (KTmp d) = Some l ->
  allocated_word rc s p (ptr_addr pp) ->
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue (put d (WInt v) e) (Semantics.fr_locals fr) m) /\
  exists u, run_flow rt hs (reinst_lines rc b (EPlain i (PInst op))) s = Some (None,u,[]) /\
    home_written rc s u d l v /\ mapped u = mapped s /\
    allocated_represents rc (allocated_after rc live d) (put d (WInt v) e) u /\
    forall g, g <> RAX -> g <> RCX -> g <> RDX -> outside_register g l -> regs u g = regs s g.
Proof.
  intros cx src op a v e Fuse W Q Evidence Fit Object L E F Rep Dest Ptr.
  apply fuse_reused_load in Fuse as [_ Bound].
  destruct (reused_load_step ge fr m pp q d k t delta z W Q Evidence Fit) as [Pass IR].
  fold a in Pass. split; [exact IR|].
  destruct (allocated_reused_address rt hs rc s p (ptr_addr pp) (addr base) false delta L E F Ptr Bound)
    as [mid [Run [A [_ [B Keep]]]]]. fold a in A.
  destruct (reused_ready cx s mid m pp base a z Read 1 Object Keep B Pass)
    as [Acc [_ Data]]. rewrite <- A in Acc.
  assert (Frame : frame_placed cx mid).
  { eapply frame_placed_preserved; [exact F| |exact (proj1 Keep)].
    apply (proj2 Keep); discriminate. }
  set (xs := allocated_reused_prefix rc p false delta).
  destruct (allocated_raw_load rc (advance hs xs) d t k z l mid W L E Frame Dest Acc)
    as [u [Load [Home [Map Reg]]]].
  rewrite A, Data in Home.
  pose proof (home_written_after_prefix _ _ _ _ _ _ _ Keep B Home) as Write.
  exists u. split.
  - exact (flow_continue rt hs xs (rraw_load rc t k d) s mid u [] [] None
      Run (checked_flow _ _ _ _ _ Load)).
  - split; [exact Write|]. split; [now rewrite Map, (proj1 Keep)|]. split.
    + exact (home_written_represents _ _ _ _ _ _ _ _ L Write Rep).
    + intros. now rewrite Reg, (proj2 Keep) by assumption.
Qed.

(** The store writes the low bytes of the integer. Memory still
    agrees at every address where it agreed before the store. *)
Theorem allocated_reused_store_correct rt hs rc b i single pr rest ge fr live s m p pp base
    q w delta v val k z :
  let cx := rc_cx rc in
  let src := RawStore w delta v (Tmp q) in
  let op := FReused (AStore w delta v (AtValue (Tmp p))) in
  let a := raw_address (ptr_addr pp) delta in
  let m' := store_bytes m a (Z.of_nat (size_bytes z)) val in
  let e := Semantics.fr_env fr in
  Fuse.fused_step single pr src rest = Some (op,false) ->
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  lookup q e = Some (WPtr pp) -> reuse_evidence m pp src q ->
  Runtime.objects_fit (m_regions m) -> reused_object cx s m pp base ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_represents rc live e s -> operand_live live v ->
  Semantics.value_x ge e k v = Some (WInt val) ->
  allocated_word rc s p (ptr_addr pp) ->
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue e (Semantics.fr_locals fr) m') /\
  exists u, run_flow rt hs (reinst_lines rc b (EPlain i (PInst op))) s = Some (None,u,[]) /\
    scratch_only s u /\ allocated_represents rc live e u /\
    (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x) /\
    (forall x, bytes u x = write_at z (bytes s) a val x).
Proof.
  intros cx src op a m' e Fuse W K Q Evidence Fit Object L E F Rep Live Value Ptr.
  apply fuse_reused_store in Fuse as [_ Bound].
  destruct (reused_store_step ge fr m pp q w delta v val k z W K Value Q Evidence Fit)
    as [Pass IR].
  fold a in Pass. split; [exact IR|].
  destruct (allocated_reused_address rt hs rc s p (ptr_addr pp) (addr base) false delta L E F Ptr Bound)
    as [mid [Run [A [_ [B Keep]]]]]. fold a in A.
  destruct (reused_ready cx s mid m pp base a z Write 1 Object Keep B Pass)
    as [Acc [Apart _]]. rewrite <- A in Acc, Apart.
  assert (Frame : frame_placed cx mid).
  { eapply frame_placed_preserved; [exact F| |exact (proj1 Keep)].
    apply (proj2 Keep); discriminate. }
  pose proof (allocated_prefix_preserves _ _ _ _ _ L Keep B Rep) as R.
  set (xs := allocated_reused_prefix rc p false delta).
  destruct (allocated_raw_store rt (advance hs xs) rc ge live e w z k v val mid
    W K L E Frame R Live Value Acc Apart) as [u [Store [Bytes [Map [Others Result]]]]].
  exists u. split.
  - exact (flow_continue rt hs xs (rraw_store rc w v) s mid u [] [] None Run Store).
  - split.
    + eapply scratch_after; [exact Keep|exact Map|]. intros. now apply Others.
    + rewrite A, B in Bytes. split; [exact Result|]. split; [|exact Bytes].
      exact (store_agreement _ _ _ _ _ _ Bytes).
Qed.

(** ## Reused pointer loads

    The machine reads the primary word at the adjusted address.
    It also finds the corresponding [[capability]] in [[aux]].
    The destination consists of an address home and a root. *)

Theorem allocated_reused_pointer_load_correct rt hs rc b i single pr rest ge fr s m p pp base
    q d delta l root symbols :
  let cx := rc_cx rc in
  let src := Let d P (RawLoadPointer delta load_effects) [Tmp q] in
  let op := FReused (ALoadPointer d delta load_effects (AtValue (Tmp p))) in
  let a := raw_address (ptr_addr pp) delta in
  let x := loaded_ptr m a in
  let e := Semantics.fr_env fr in
  Fuse.fused_step single pr src rest = Some (op,false) ->
  lookup q e = Some (WPtr pp) -> reuse_evidence m pp src q ->
  Runtime.objects_fit (m_regions m) -> reused_object cx s m pp base ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_destination rc d l root ->
  allocated_pointer rc s p (ptr_addr pp) (addr base) -> 16 <= addr base < 2 ^ 48 ->
  shadow_at s (addr base) a (native_lower symbols (aux_at m a)) ->
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue (put d (WPtr x) e) (Semantics.fr_locals fr) m) /\
  exists u, run_flow rt hs (reinst_lines rc b (EPlain i (PInst op))) s = Some (None,u,[]) /\
    allocated_load_result rc s u d l root (load_bytes m a 8) (native_lower symbols (aux_at m a)).
Proof.
  intros cx src op a x e Fuse Q Evidence Fit Object L E F Dest Ptr Range Shadow.
  apply fuse_reused_pointer_load in Fuse as [_ Bound].
  destruct (reused_pointer_load_step ge fr m pp q d delta Q Evidence Fit) as [Pass IR].
  fold a in Pass. split; [exact IR|].
  destruct (allocated_reused_address rt hs rc s p (ptr_addr pp) (addr base) true delta L E F Ptr Bound)
    as [mid [Run [A [C [B Keep]]]]]. fold a in A.
  pose proof (reused_ready cx s mid m pp base a S64 Read 8 Object Keep B Pass) as Ready.
  set (xs := allocated_reused_prefix rc p true delta).
  set (ys := rraw_access rc b (decimal i)
    (ALoadPointer d 0 load_effects (AtValue (Tmp p)))).
  destruct (allocated_raw_pointer_load rt (advance hs xs) rc b (decimal i) s mid m p a
    (addr base) d l root symbols L E F Dest Range Shadow Keep B A (C eq_refl) Ready)
    as [u [Load Result]].
  exists u. split; [|exact Result].
  exact (flow_continue rt hs xs ys s mid u [] [] None Run Load).
Qed.

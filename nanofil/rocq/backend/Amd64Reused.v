(** The compiler can omit a [[check]] when an earlier proof already
    covers the memory access. It reloads the checked pointer and
    adds the offset of this access. A pointer load also needs the
    original [[lower]] bound to find the right shadow entry.

    We start from the proof recorded in the IR environment and the
    pointer stored in the native frame. We follow the instructions
    that fusion emits and compare their result with the IR step. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Runtime Ops Validate Semantics Machine.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Flight
  Amd64RawLoad Amd64RawStore Amd64Access Amd64Fused Amd64Flow
  Amd64Shadow Amd64PointerLoad Amd64ReusedEvidence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Adding the byte offset

    Fusion accepts only signed 32-bit offsets. The processor
    extends the immediate to 64 bits before adding it. A zero
    offset costs no instruction. *)

Definition offset_lines off :=
  if off =? 0 then [] else [ins "add" "q" [imm off; reg "rax"]].

Lemma offset_correct hs s a off :
  get_reg S64 RAX s = a -> -2147483648 <= off <= 2147483647 ->
  exists t, run_check hs (offset_lines off) s = Some (None,t) /\
    get_reg S64 RAX t = raw_address a off /\
    bytes t = bytes s /\ mapped t = mapped s /\
    forall g, g <> RAX -> regs t g = regs s g.
Proof.
  intros <- Bound. unfold offset_lines. destruct (off =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst off. exists s. split; [reflexivity|].
    unfold raw_address. rewrite Z.add_0_r.
    rewrite Z.mod_small by exact (get_reg_range S64 RAX s). auto.
  - assert (Fits : immediate_fits S64 off = true).
    { change (fits_signed S32 off = true). rewrite fits_signed_iff.
      change (-2147483648 <= off < 2147483648). lia. }
    assert (Decode : decode_line (ins "add" "q" [imm off; reg "rax"]) =
                     Some (IBinary BAdd S64 (SImm off) RAX)).
    { change (match (if immediate_fits S64 off then Some (SImm off) else None) with
              | Some x => Some (IBinary BAdd S64 x RAX) | None => None end =
              Some (IBinary BAdd S64 (SImm off) RAX)).
      now rewrite Fits. }
    cbn [run_check check_step ins]. rewrite Decode. eexists. split; [reflexivity|].
    cbn [step source_value binary_value binary_writes].
    rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    rewrite wrap_wrap, wrap_add_r. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. intros g N.
    now rewrite regs_set_flags, regs_set_reg_other.
Qed.

(** ## Reloading the checked operand

    Integer accesses need only the address slot. The pointer load
    also reads the root. Both paths adjust the address without
    changing the frame, the object or any shadow entries. *)

Definition address_slot cx s p a :=
  exists off, slot cx (KTmp p) = Some off /\
    read_at S64 (bytes s) (slot_address off s) = a.

Definition reload_lines cx p (both : bool) :=
  if both then flight_load cx (Tmp p) else load cx (Tmp p) L "a".

Local Lemma reload_correct hs cx s p a base (both : bool) :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  (if both then pointer_slot cx s p a base else address_slot cx s p a) ->
  exists u, run_check hs (reload_lines cx p both) s = Some (None,u) /\
    get_reg S64 RAX u = a /\ (both = true -> get_reg S64 RCX u = base) /\
    bytes u = bytes s /\ scratch_only s u.
Proof.
  intros L E F Ptr. destruct both.
  - destruct (flight_load_correct _ _ _ _ _ hs L E F Ptr)
      as [u [Run [A [B [Bytes [Map Reg]]]]]].
    exists u. split; [exact Run|]. split; [exact A|]. split; [auto|].
    split; [exact Bytes|]. split; [exact Map|]. intros. now apply Reg.
  - destruct Ptr as [off [Slot <-]].
    exists (set_reg S64 RAX (read_at S64 (bytes s) (slot_address off s)) s).
    split.
    + unfold reload_lines, load, with_slot. rewrite Slot.
      cbn [class_half class_suffix reg_name run_check].
      rewrite (load_pointer_word _ _ _ _ (reg64 "a") RAX _ L E F Slot eq_refl).
      reflexivity.
    + split.
      * rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
      * split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
        intros. now apply regs_set_reg_other.
Qed.

Definition reused_prefix cx p both off := reload_lines cx p both ++ offset_lines off.

Lemma reused_address hs cx s p a base (both : bool) off :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  (if both then pointer_slot cx s p a base else address_slot cx s p a) ->
  -2147483648 <= off <= 2147483647 ->
  exists t, run_check hs (reused_prefix cx p both off) s = Some (None,t) /\
    get_reg S64 RAX t = raw_address a off /\ (both = true -> get_reg S64 RCX t = base) /\
    bytes t = bytes s /\ scratch_only s t.
Proof.
  intros L E F Ptr Bound.
  destruct (reload_correct hs cx s p a base both L E F Ptr)
    as [u [Run [A [B [Bytes [Map Reg]]]]]].
  destruct (offset_correct (advance hs (reload_lines cx p both)) u a off A Bound)
    as [t [Add [Addr [Same [M G]]]]].
  exists t. split.
  - unfold reused_prefix. rewrite run_check_app, Run. exact Add.
  - split; [exact Addr|]. split.
    + unfold get_reg. rewrite G by discriminate. exact B.
    + split; [congruence|]. split; [congruence|]. intros g X C D.
      now rewrite G, Reg by assumption.
Qed.

(** The object data must match the IR. The reused access never
    reads either word of the header to check the bounds again. *)
Definition reused_object cx s m pp base :=
  exists ro r, ptr_cap pp = object_cap base ro /\
    object_region base (m_regions m) = Some r /\ payload cx s m (addr base) r.

Lemma reused_ready cx s u m pp base a z rights al :
  reused_object cx s m pp base -> scratch_only s u -> bytes u = bytes s ->
  access_res m a (ptr_cap pp) (Z.of_nat (size_bytes z)) rights al = Some ok ->
  ready cx u m a z.
Proof.
  intros [ro [r [C [Region Data]]]] [M G] B Pass. rewrite C in Pass.
  pose proof (access_bounds _ _ _ _ _ _ _ _ Region Pass) as Bounds.
  unfold ready, accessible. rewrite M, B, (G RBP) by discriminate.
  exact (payload_ready _ _ _ _ _ _ _ Data Bounds).
Qed.

(** ## Reused integer accesses

    The live proof in the IR environment supplies the pointer
    consumed by the raw instruction. The frame slot supplies
    the same address to the processor. We use the data at the
    adjusted address for both executions. *)

Local Lemma load_span t k z :
  integer_load t k = Some z ->
  Validate.access_size_align (Validate.XLoad t) = (Z.of_nat (size_bytes z),1).
Proof. destruct t as [| | | |[]], k; intro H; inversion H; reflexivity. Qed.

Lemma reused_load_step ge fr m pp q d k t delta z :
  let src := Let d k (RawLoad t delta) [Tmp q] in
  let a := raw_address (ptr_addr pp) delta in
  let v := loaded_integer t k (load_bytes m a (Z.of_nat (size_bytes z))) in
  let e := Semantics.fr_env fr in
  integer_load t k = Some z ->
  lookup q e = Some (WPtr pp) -> reuse_evidence m pp src q ->
  Runtime.objects_fit (m_regions m) ->
  access_res m a (ptr_cap pp) (Z.of_nat (size_bytes z)) Read 1 = Some ok /\
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue (put d (WInt v) e) (Semantics.fr_locals fr) m).
Proof.
  intros src a v e W Q Evidence Fit.
  pose proof (reused_access_ok m pp src q (Validate.XLoad t) delta Read
    Fit eq_refl Evidence) as Pass.
  rewrite (load_span _ _ _ W) in Pass. cbn [fst snd] in Pass. fold a in Pass.
  split; [exact Pass|].
  pose proof (integer_load_ok _ _ _ _ _ _ W Pass) as Load.
  unfold src. rewrite Machine.inst_step_let by reflexivity.
  cbn -[Ops.int_load_res raw_address]. unfold e in Q. rewrite Q.
  cbn -[Ops.int_load_res raw_address]. fold a. rewrite Load. reflexivity.
Qed.

(** The destination holds the integer after sign extension or
    zero extension to the requested class. *)
Theorem reused_load_correct rt hs cx b i single pr rest ge fr live s m p pp base
    q d k t delta z off :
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
  represents cx live e s -> slot cx (KTmp d) = Some off ->
  address_slot cx s p (ptr_addr pp) ->
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue (put d (WInt v) e) (Semantics.fr_locals fr) m) /\
  exists u, run_flow rt hs (inst_lines cx b i (PInst op)) s = Some (None,u,[]) /\
    scratch_only s u /\ represents cx (live_after cx live d) (put d (WInt v) e) u /\
    regs u RAX = v /\ bytes u = write_at S64 (bytes s) (slot_address off s) v.
Proof.
  intros src op a v e Fuse W Q Evidence Fit Object L E F Rep Dest Ptr.
  apply fuse_reused_load in Fuse as [_ Bound].
  destruct (reused_load_step ge fr m pp q d k t delta z W Q Evidence Fit) as [Pass IR].
  fold a in Pass. split; [exact IR|].
  destruct (reused_address hs cx s p (ptr_addr pp) (addr base) false delta L E F Ptr Bound)
    as [mid [Run [A [_ [B Keep]]]]]. fold a in A.
  destruct (prefix_frame cx live e s mid L F Rep Keep B) as [Frame R].
  destruct (reused_ready cx s mid m pp base a z Read 1 Object Keep B Pass)
    as [Acc [_ Data]]. rewrite <- A in Acc.
  set (xs := reused_prefix cx p false delta). fold xs in Run.
  destruct (raw_load_correct cx live e d off t k z mid (advance hs xs)
    W L E Dest Frame R Acc) as [u [Load [Result [Bytes [Map [Reg Others]]]]]].
  exists u. split.
  - assert (Code : inst_lines cx b i (PInst op) = xs ++ raw_load cx t k d).
    { unfold xs, reused_prefix. rewrite <- app_assoc. reflexivity. }
    rewrite Code. apply checked_flow. rewrite run_check_app, Run. exact Load.
  - split.
    + eapply scratch_after; [exact Keep|exact Map|]. intros. now apply Others.
    + rewrite A, Data in Result, Reg, Bytes. rewrite B in Bytes.
      unfold slot_address in Bytes. rewrite (proj2 Keep RBP) in Bytes by discriminate.
      exact (conj Result (conj Reg Bytes)).
Qed.

Local Lemma store_span w z :
  integer_store_size w = Some z ->
  Validate.access_size_align (Validate.XWidth w) = (Z.of_nat (size_bytes z),1).
Proof. destruct w; intro H; inversion H; reflexivity. Qed.

Lemma reused_store_step ge fr m pp q w delta v val k z :
  let src := RawStore w delta v (Tmp q) in
  let a := raw_address (ptr_addr pp) delta in
  let m' := store_bytes m a (Z.of_nat (size_bytes z)) val in
  let e := Semantics.fr_env fr in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  Semantics.value_x ge e k v = Some (WInt val) ->
  lookup q e = Some (WPtr pp) -> reuse_evidence m pp src q ->
  Runtime.objects_fit (m_regions m) ->
  access_res m a (ptr_cap pp) (Z.of_nat (size_bytes z)) Write 1 = Some ok /\
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue e (Semantics.fr_locals fr) m').
Proof.
  intros src a m' e W K Value Q Evidence Fit.
  pose proof (reused_access_ok m pp src q (Validate.XWidth w) delta Write
    Fit eq_refl Evidence) as Pass.
  rewrite (store_span _ _ W) in Pass. cbn [fst snd] in Pass. fold a in Pass.
  split; [exact Pass|].
  pose proof (integer_store_result _ _ _ _ _ val _ W Pass) as Store.
  unfold src. cbn [Semantics.inst_step]. rewrite K. fold e. rewrite Value.
  cbn [Semantics.value_x]. rewrite Q. cbn -[Ops.store_res raw_address].
  fold a. rewrite Store. reflexivity.
Qed.

(** The store has write permission at the adjusted address. It
    leaves the frame intact and preserves agreement on every
    byte where native memory and the IR agreed before the store. *)
Theorem reused_store_correct rt hs cx b i single pr rest ge fr live s m p pp base
    q w delta v val k z :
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
  represents cx live e s -> operand_placed cx v -> operand_live live v ->
  Semantics.value_x ge e k v = Some (WInt val) ->
  address_slot cx s p (ptr_addr pp) ->
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue e (Semantics.fr_locals fr) m') /\
  exists u, run_flow rt hs (inst_lines cx b i (PInst op)) s = Some (None,u,[]) /\
    scratch_only s u /\ represents cx live e u /\
    (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x) /\
    (forall x, bytes u x = write_at z (bytes s) a val x).
Proof.
  intros src op a m' e Fuse W K Q Evidence Fit Object L E F Rep Placed Live Value Ptr.
  apply fuse_reused_store in Fuse as [_ Bound].
  destruct (reused_store_step ge fr m pp q w delta v val k z W K Value Q Evidence Fit) as [Pass IR].
  fold a in Pass. split; [exact IR|].
  destruct (reused_address hs cx s p (ptr_addr pp) (addr base) false delta L E F Ptr Bound)
    as [mid [Run [A [_ [B Keep]]]]]. fold a in A.
  destruct (prefix_frame cx live e s mid L F Rep Keep B) as [Frame R].
  destruct (reused_ready cx s mid m pp base a z Write 1 Object Keep B Pass)
    as [Acc [Apart _]]. rewrite <- A in Acc, Apart.
  rewrite (integer_store_bytes _ _ W) in Apart.
  set (xs := reused_prefix cx p false delta). fold xs in Run.
  destruct (raw_store_correct cx ge live e w z k v val mid (advance hs xs)
    W K L E Placed Live Value Frame R Acc Apart)
    as [u [Store [Bytes [Map [Others Result]]]]].
  exists u. split.
  - assert (Code : inst_lines cx b i (PInst op) = xs ++ raw_store cx w v).
    { unfold xs, reused_prefix. rewrite <- app_assoc. reflexivity. }
    rewrite Code. apply checked_flow. rewrite run_check_app, Run. exact Store.
  - split.
    + eapply scratch_after; [exact Keep|exact Map|]. intros. now apply Others.
    + rewrite A, B in Bytes. split; [exact Result|]. split; [|exact Bytes].
      exact (store_agreement _ _ _ _ _ _ Bytes).
Qed.

(** ## Reused pointer loads

    The shadow lookup uses the distance from the lower bound to
    the adjusted address. The result includes the address in the
    primary word and the [[capability]] at that same offset in
    [[aux]]. The protocol makes no call. *)

Lemma reused_pointer_load_step ge fr m pp q d delta :
  let src := Let d P (RawLoadPointer delta load_effects) [Tmp q] in
  let a := raw_address (ptr_addr pp) delta in
  let x := loaded_ptr m a in
  let e := Semantics.fr_env fr in
  lookup q e = Some (WPtr pp) -> reuse_evidence m pp src q ->
  Runtime.objects_fit (m_regions m) ->
  access_res m a (ptr_cap pp) 8 Read 8 = Some ok /\
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue (put d (WPtr x) e) (Semantics.fr_locals fr) m).
Proof.
  intros src a x e Q Evidence Fit.
  assert (Pass : access_res m a (ptr_cap pp) 8 Read 8 = Some ok).
  { exact (reused_access_ok m pp src q Validate.XPtr delta Read Fit eq_refl Evidence). }
  split; [exact Pass|].
  unfold src. rewrite Machine.inst_step_let by reflexivity.
  cbn -[access_res Ops.pointer_load_effects raw_address]. unfold e in Q. rewrite Q.
  cbn -[access_res Ops.pointer_load_effects raw_address]. fold a. rewrite Pass.
  reflexivity.
Qed.

Theorem reused_pointer_load_correct rt hs cx b i single pr rest ge fr s m p pp base
    q d delta off root symbols :
  let src := Let d P (RawLoadPointer delta load_effects) [Tmp q] in
  let op := FReused (ALoadPointer d delta load_effects (AtValue (Tmp p))) in
  let a := raw_address (ptr_addr pp) delta in
  let x := loaded_ptr m a in
  let e := Semantics.fr_env fr in
  Fuse.fused_step single pr src rest = Some (op,false) ->
  lookup q e = Some (WPtr pp) -> reuse_evidence m pp src q ->
  Runtime.objects_fit (m_regions m) -> reused_object cx s m pp base ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root -> off <> root ->
  pointer_slot cx s p (ptr_addr pp) (addr base) -> 16 <= addr base < 2 ^ 48 ->
  shadow_at s (addr base) a (native_lower symbols (aux_at m a)) ->
  Semantics.inst_step ge fr m src =
    Some (Semantics.IContinue (put d (WPtr x) e) (Semantics.fr_locals fr) m) /\
  exists u, run_flow rt hs (inst_lines cx b i (PInst op)) s = Some (None,u,[]) /\
    load_result cx s u d off root x symbols.
Proof.
  intros src op a x e Fuse Q Evidence Fit Object L E F D R N Ptr Range Shadow.
  apply fuse_reused_pointer_load in Fuse as [_ Bound].
  destruct (reused_pointer_load_step ge fr m pp q d delta Q Evidence Fit) as [Pass IR].
  fold a in Pass. split; [exact IR|].
  destruct (reused_address hs cx s p (ptr_addr pp) (addr base) true delta L E F Ptr Bound)
    as [mid [Run [A [C [B Keep]]]]]. fold a in A.
  pose proof (reused_ready cx s mid m pp base a S64 Read 8 Object Keep B Pass) as Ready.
  destruct Keep as [M G].
  assert (BP : regs mid RBP = regs s RBP) by (apply G; discriminate).
  pose proof (frame_placed_preserved _ _ _ F BP M) as Frame.
  pose proof (shadow_kept s mid _ _ _ B M Shadow) as Entry.
  set (xs := reused_prefix cx p true delta).
  set (ys := raw_access cx b (decimal i)
    (ALoadPointer d 0 load_effects (AtValue (Tmp p)))).
  destruct (raw_pointer_load_correct rt (advance hs xs) cx b (decimal i) mid m
    a (addr base) p d off root symbols L E Frame D R N A (C eq_refl) Range Ready Entry)
    as [u [Load [Pair X Y Bytes Map Reg]]].
  exists u. split.
  - assert (Code : inst_lines cx b i (PInst op) = xs ++ ys).
    { unfold xs, reused_prefix. rewrite <- app_assoc. reflexivity. }
    rewrite Code. exact (flow_continue rt hs xs ys s mid u [] [] None
      (checked_flow _ _ _ _ _ Run) Load).
  - unfold x. constructor; try assumption.
    + unfold flight_bytes, slot_address in Bytes. now rewrite B, BP in Bytes.
    + now rewrite Map.
    + intros g X' Y' D' I. now rewrite Reg, G by assumption.
Qed.

(** A register allocation changes where the machine finds a pointer
    before a [[check]]. Once the address and its [[lower]] bound
    reach the scratch registers, the same code checks the full
    span for both register and stack operands. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks
  Amd64Flight Amd64Access Amd64Flow Amd64PointerCheck Amd64AllocatedHome.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Loading the pointer

    The destination register depends on which operation needs the
    address. A check uses the accumulator, but a store can also
    reload a pointer value for the [[raw-access|raw access]]. *)

Lemma allocated_address_load rc s p a hs r g :
  sized_register S64 (reg (reg64 r)) = Some g ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_word rc s p a ->
  run_check hs (rload rc (Tmp p) L r) s = Some (None,set_reg S64 g a s).
Proof.
  intros R Layout E F [l [Loc <-]].
  pose proof (home_cases _ _ _ Loc) as H.
  unfold rload, with_slot. cbn [class_half class_suffix reg_name].
  destruct l as [hr|off|]; [| |contradiction].
  - rewrite H.
    assert (D : decode_line (ins "mov" "q" [reg (hreg64 hr); reg (reg64 r)]) =
                Some (IMov S64 (SReg (home_register hr)) g)).
    { change (decode_move S64 (reg (hreg64 hr)) (reg (reg64 r)) =
              Some (IMov S64 (SReg (home_register hr)) g)).
      unfold decode_move. rewrite R. destruct hr; reflexivity. }
    cbn [run_check check_step ins hreg_at]. rewrite D. reflexivity.
  - destruct H as [N Slot]. rewrite N, Slot. cbn [run_check].
    rewrite (load_pointer_word _ _ _ _ (reg64 r) g _ Layout E F Slot R). reflexivity.
Qed.

Lemma allocated_lower_load rc s p base hs r g :
  sized_register S64 (reg r) = Some g ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  (exists root, slot (rc_cx rc) (KLower (KTmp p)) = Some root /\
    read_at S64 (bytes s) (slot_address root s) = base) ->
  run_check hs (rlower_load rc (Tmp p) r) s = Some (None,set_reg S64 g base s).
Proof.
  intros R Layout E F [root [Slot <-]].
  unfold rlower_load, lower_load, slot_load, with_slot. rewrite Slot.
  cbn [run_check]. rewrite (load_pointer_word _ _ _ _ r g _ Layout E F Slot R). reflexivity.
Qed.

Theorem allocated_flight_load rc s p a base hs :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_pointer rc s p a base ->
  exists u, run_check hs (rflight_load rc (Tmp p)) s = Some (None,u) /\
    get_reg S64 RAX u = a /\ get_reg S64 RCX u = base /\ bytes u = bytes s /\
    mapped u = mapped s /\ (forall g, g <> RAX -> g <> RCX -> regs u g = regs s g).
Proof.
  intros L E F [P [root [Q <-]]].
  set (u := set_reg S64 RAX a s).
  pose proof (frame_placed_preserved _ s u F eq_refl eq_refl) as U.
  exists (set_reg S64 RCX (read_at S64 (bytes s) (slot_address root s)) u).
  split.
  - unfold rflight_load. rewrite run_check_app,
      (allocated_address_load rc s p a hs "a" RAX eq_refl L E F P).
    fold u. apply allocated_lower_load; try assumption; [reflexivity|].
    exists root. now split.
  - unfold u. repeat split.
    + rewrite get_set_reg_other by discriminate.
      rewrite get_set_reg_same by reflexivity. apply wrap_small.
      exact (allocated_word_range _ _ _ _ P).
    + rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
    + intros g N M. now rewrite !regs_set_reg_other by assumption.
Qed.

(** ## Running the check

    The check examines the object header and can change one more
    scratch register. A successful check makes every shorter access
    starting at the same address ready for the machine. *)

Definition allocated_prefix rc p side n rights al :=
  rflight_load rc (Tmp p) ++
  heap_check (rc_cx rc) (aligned_check side n rights al) (mkKind n (rights_write rights) al).

Theorem allocated_checked_span rc s m p a base c side n rights al hs :
  let cx := rc_cx rc in
  supported_check n al ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  span_run cx s m (allocated_prefix rc p side n rights al) a base c n rights al hs.
Proof.
  intros cx N L E F Ptr Obj.
  exact (checked_span_after_load cx s m (rflight_load rc (Tmp p)) a base c side n
           rights al hs N Obj (allocated_flight_load rc s p a base hs L E F Ptr)).
Qed.

(** The check contains branches but defines no labels. A jump to
    the failure block therefore leaves this sequence. *)
Lemma avoids_allocated_prefix dst rc p side n rights al :
  supported_check n al -> avoids dst (allocated_prefix rc p side n rights al) = true.
Proof.
  intros [_ Align]. unfold allocated_prefix, rflight_load, avoids. rewrite !forallb_app.
  apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + unfold rload, with_slot. destruct (nm_find p (rc_reg rc)); [reflexivity|].
      destruct (slot (rc_cx rc) (KTmp p)); reflexivity.
    + apply avoids_slot_load.
  - destruct Align as [-> | [-> | [-> | ->]]], side as [[]|], rights; reflexivity.
Qed.

Lemma allocated_access_lines rc b i p side n rights al ac :
  access_place ac = AtValue (Tmp p) ->
  reinst_lines rc b (EPlain i (PInst (FFused (aligned_check side n rights al) ac))) =
    allocated_prefix rc p side n rights al ++ rraw_access rc b (decimal i) ac.
Proof.
  intro Place. unfold allocated_prefix. rewrite <- app_assoc.
  destruct side; cbn [aligned_check reinst_lines rpinst_lines]; now rewrite Place.
Qed.

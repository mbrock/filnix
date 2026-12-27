(** A pointer store can call the runtime before it reloads the
    destination and the value. Each address that stays in a
    register must survive the call. A spilled address and each
    [[lower]] bound survive in the caller's frame. *)

From Stdlib Require Import ZArith.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Access Amd64Flight Amd64Reload Amd64StoreFrame
  Amd64AllocatedHome.
Local Open Scope Z_scope.

(** The calling convention preserves five of the registers that
    the allocator can choose. *)
Definition callee_preserved s t :=
  forall r, hreg_callee_saved r = true -> regs t (home_register r) = regs s (home_register r).

Definition survives_call rc p :=
  forall r, nm_find p (rc_reg rc) = Some r -> hreg_callee_saved r = true.

Definition source_survives_call rc (v : value) :=
  match v with Tmp p => survives_call rc p | _ => True end.

(** A constant supplies a raw address with a null lower bound.
    A temporary supplies both parts of the pointer from its homes. *)
Definition allocated_source rc s (v : value) addr lower :=
  match v with
  | Tmp p => allocated_pointer rc s p addr lower
  | Const n => addr = wrap S64 n /\ lower = 0
  | Global _ => False
  end.

Lemma callee_preserved_refl s : callee_preserved s s.
Proof. intros r H. reflexivity. Qed.

Lemma callee_preserved_trans s u t :
  callee_preserved s u -> callee_preserved u t -> callee_preserved s t.
Proof. intros U T r H. now rewrite T, U. Qed.

Lemma allocated_source_range rc s v addr lower :
  allocated_source rc s v addr lower ->
  0 <= addr < size_modulus S64 /\ 0 <= lower < size_modulus S64.
Proof.
  destruct v as [p|n|g]; cbn [allocated_source].
  - intros [Home [off [_ <-]]]. split; [exact (allocated_word_range _ _ _ _ Home)|].
    apply read_at_range.
  - intros [-> ->]. split; [apply wrap_range|]. split; [reflexivity|apply size_modulus_pos].
  - contradiction.
Qed.

(** ## Preserving the two parts

    The destination and the value can each use a register or a
    spill slot for the address. It suffices to preserve the chosen
    home and the slot containing the root. *)

Lemma pointer_transfer rc s t p a base :
  (forall r, nm_find p (rc_reg rc) = Some r ->
    regs t (home_register r) = regs s (home_register r)) ->
  (forall k i, (k = KTmp p \/ k = KLower (KTmp p)) -> slot (rc_cx rc) k = Some i ->
    read_at S64 (bytes t) (slot_address i t) = read_at S64 (bytes s) (slot_address i s)) ->
  allocated_pointer rc s p a base -> allocated_pointer rc t p a base.
Proof.
  intros Reg Slot [[l [Loc <-]] [root [R <-]]]. split.
  - exists l. split; [exact Loc|].
    pose proof (home_cases _ _ _ Loc) as H. destruct l as [r|off|]; [| |contradiction].
    + cbn [read_home]. unfold get_reg. now rewrite Reg.
    + exact (Slot _ _ (or_introl eq_refl) (proj2 H)).
  - exists root. split; [exact R|]. exact (Slot _ _ (or_intror eq_refl) R).
Qed.

(** The reload itself changes scratch registers. It never writes
    one of the registers the allocator assigns to a temporary. *)
Lemma allocated_source_kept rc s t v addr lower :
  regs t RBP = regs s RBP -> bytes t = bytes s ->
  (forall r, regs t (home_register r) = regs s (home_register r)) ->
  allocated_source rc s v addr lower -> allocated_source rc t v addr lower.
Proof.
  intros BP B G. destruct v; try exact (fun H => H).
  apply pointer_transfer; [intros; apply G|].
  intros k i _ _. unfold slot_address. now rewrite B, BP.
Qed.

Lemma allocated_pointer_preserved rc s t p a base :
  scratch_only s t -> bytes t = bytes s ->
  allocated_pointer rc s p a base -> allocated_pointer rc t p a base.
Proof.
  intros [_ G] B. apply pointer_transfer.
  - intros r _. apply G; destruct r; discriminate.
  - intros k i _ _. unfold slot_address. now rewrite B, G by discriminate.
Qed.

Lemma allocated_source_preserved rc s t v addr lower :
  scratch_only s t -> bytes t = bytes s ->
  allocated_source rc s v addr lower -> allocated_source rc t v addr lower.
Proof.
  intros G B. destruct v; try exact (fun H => H).
  now apply allocated_pointer_preserved.
Qed.

(** A helper can write elsewhere on the heap. The only change
    inside the frame is the saved [[aux]] pointer. *)
Lemma store_frame_allocated_pointer rc s t off aux p a base :
  slots_laid_out (rc_cx rc) -> slot (rc_cx rc) KAux = Some off ->
  store_frame (rc_cx rc) s t off aux -> callee_preserved s t ->
  survives_call rc p -> away_from_flight (rc_cx rc) p KAux ->
  allocated_pointer rc s p a base -> allocated_pointer rc t p a base.
Proof.
  intros L O Frame G Saved [Addr Root]. apply pointer_transfer.
  - intros r R. apply G. now apply Saved.
  - intros k i Which Slot. apply (store_frame_read _ _ _ _ _ _ _ L O Frame Slot).
    destruct Which as [-> | ->]; assumption.
Qed.

Lemma store_frame_allocated_source rc s t off aux v addr lower :
  slots_laid_out (rc_cx rc) -> slot (rc_cx rc) KAux = Some off ->
  store_frame (rc_cx rc) s t off aux -> callee_preserved s t ->
  source_survives_call rc v -> source_away_from_aux (rc_cx rc) v ->
  allocated_source rc s v addr lower -> allocated_source rc t v addr lower.
Proof.
  intros L O Frame G Saved Apart. destruct v; try exact (fun H => H).
  exact (store_frame_allocated_pointer rc s t off aux _ _ _ L O Frame G Saved Apart).
Qed.

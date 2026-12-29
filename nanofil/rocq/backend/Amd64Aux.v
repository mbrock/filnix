(** Fil-C keeps the address of the [[aux]] array in the same word as
    the object's flags. Before a pointer load or store can use this
    array, the processor must discard the flags and test the address
    for zero. We follow those instructions and show how the runtime
    can install an address without disturbing the flags. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Reading the address

    The second header word sits eight bytes below the [[lower]] bound.
    Its low six bytes hold the address, with zero meaning that the
    object has no auxiliary array. *)

Definition aux_address (b : byte_map) (base : Z) :=
  read_at S64 b (base - 8) mod 2 ^ 48.

(** The emitted mask has exactly the low 48 bits set. *)
Lemma aux_mask x :
  Z.land x aux_pointer_mask = x mod 2 ^ 48.
Proof.
  change (Z.land x (Z.ones 48) = x mod 2 ^ 48).
  now rewrite Z.land_ones by lia.
Qed.

(** The final `and` instruction sets the zero flag from the masked
    address. The subsequent branch can therefore test for a missing
    array even when the object has nonzero flags. *)
Theorem aux_of_lower_correct rt hs s base :
  get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  accessible S64 (base - 8) s = true ->
  let aux := read_at S64 (bytes s) (base - 8) mod 2 ^ 48 in
  exists t,
    run_flow rt hs aux_of_lower s = Some (None, t, []) /\
    get_reg S64 RDX t = aux /\ flags t ZF = (aux =? 0) /\
    bytes t = bytes s /\ mapped t = mapped s /\
    (forall g, g <> RDX -> g <> RSI -> regs t g = regs s g).
Proof.
  intros P Range M aux.
  assert (W : effective_address (mkAddress RCX (-8)) s = base - 8).
  { unfold effective_address. cbn [address_base address_displacement].
    rewrite P, wrap_small; [ring|]. change (0 <= base + -8 < 2 ^ 64). lia. }
  set (word := read_at S64 (bytes s) (base - 8)).
  set (u := set_reg S64 RDX word s).
  assert (Load : check_step (hs O) (ins "mov" "q" [mem (-8) "rcx"; reg "rdx"]) s =
                 Some (None, u)).
  { change (match step (hs O) (ILoad S64 (mkAddress RCX (-8)) RDX) s with
            | Next t => Some (@None string, t) | _ => None end = Some (None, u)).
    cbn [step]. rewrite W, M. reflexivity. }
  set (v := set_reg S64 RSI aux_pointer_mask u).
  set (x := get_reg S64 RDX v).
  set (y := get_reg S64 RSI v).
  assert (Mask : Z.land x y = aux).
  { unfold x, y, v, u. rewrite get_set_reg_other by discriminate.
    rewrite !get_set_reg_same by reflexivity.
    rewrite (wrap_small S64 word) by apply read_at_range.
    change (Z.land word aux_pointer_mask = word mod 2 ^ 48). apply aux_mask. }
  exists (set_flags (hs 2%nat) (binary_flags BAnd S64 x y)
            (set_reg S64 RDX (Z.land x y) v)).
  split.
  - apply checked_flow. unfold aux_of_lower. cbn [run_check]. rewrite Load.
    reflexivity.
  - split.
    + rewrite get_reg_set_flags, get_set_reg_same by reflexivity. rewrite Mask.
      apply wrap_small. unfold aux.
      pose proof (Z.mod_pos_bound word (2 ^ 48) ltac:(lia)).
      change (0 <= word mod 2 ^ 48 < 2 ^ 64). lia.
    + split.
      * change ((Z.land x y =? 0) = (aux =? 0)). now rewrite Mask.
      * split; [reflexivity|]. split; [reflexivity|].
        intros g D I. unfold v, u. rewrite regs_set_flags, !regs_set_reg_other by assumption.
        reflexivity.
Qed.

(** ## Installing an auxiliary array

    A helper that allocates the first array must leave the object's
    bounds and flags unchanged. We describe its update by the six
    bytes that can change, independently of how it writes the word. *)

(** The update includes only the low six bytes of the header word. *)
Definition install_aux (b : byte_map) (base aux : Z) :=
  write_bytes 6 b (base - 8) aux.

(** A subsequent masked read recovers any address that fits. *)
Lemma installed_address b base aux :
  0 <= aux < 2 ^ 48 ->
  aux_address (install_aux b base aux) base = aux.
Proof.
  intro Range. unfold aux_address, read_at.
  rewrite <- (read_bytes_prefix 6 8) by lia.
  unfold install_aux. rewrite (read_write_bytes_same 6).
  now apply Z.mod_small.
Qed.

(** The object data starts at the lower bound. The update also
    leaves the end address and both bytes of flags untouched. *)
Lemma install_aux_outside b base aux x :
  x < base - 8 \/ base - 2 <= x ->
  install_aux b base aux x = b x.
Proof. intro H. apply write_bytes_outside. lia. Qed.

(** Both flag bytes survive, including bits the check ignores. *)
Lemma install_aux_flags b base aux :
  read_at S16 (install_aux b base aux) (base - 2) = read_at S16 b (base - 2).
Proof.
  apply read_at_agree. intros i I. apply install_aux_outside. lia.
Qed.

(** The header still describes the same IR region. In particular
    the helper cannot turn a read-only object into a writable one. *)
Lemma install_aux_header s base r ro aux :
  header_at s base r ro ->
  header_at (set_bytes (install_aux (bytes s) base aux) s) base r ro.
Proof.
  intro H.
  assert (F : read_at S8 (install_aux (bytes s) base aux) (base - 2) =
              read_at S8 (bytes s) (base - 2)).
  { apply read_at_agree. intros i I. apply install_aux_outside. lia. }
  destruct H as [L R M End B Free RO Empty]. constructor; try assumption.
  - rewrite bytes_set_bytes, <- End.
    apply read_at_agree. intros i I. apply install_aux_outside. cbn in I. lia.
  - now rewrite bytes_set_bytes, F.
  - now rewrite bytes_set_bytes, F.
  - rewrite bytes_set_bytes. intro Tag. apply data_tag.
    unfold read_at in Tag |- *. change (size_bytes S64) with (6 + 2)%nat in Tag |- *.
    rewrite read_bytes_split in Tag |- *.
    change (8 * Z.of_nat 6) with 48 in Tag |- *.
    rewrite type_bits in Tag |- * by apply read_bytes_range.
    rewrite <- Tag. do 2 f_equal. apply read_bytes_agree.
    intros i I. symmetry. apply install_aux_outside. lia.
Qed.

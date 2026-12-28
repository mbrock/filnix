(** We compare every byte of object data in a machine state
    with the corresponding byte in the IR memory. A store can
    overlap any number of earlier stores. We reestablish the
    comparison after each write so the next load reads the
    current bytes on both sides. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld
  Amd64AuditArea Amd64ByteDenial Amd64WordMoves Amd64MovesIR Amd64PatchCode
  Amd64BufferCaller.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition payload_image w memory v :=
  forall x, payload_cell w x ->
    bytes v x = m_bytes memory x /\ 0 <= m_bytes memory x < 256.

Lemma image_bytes w memory v t :
  payload_image w memory v -> bytes t = bytes v -> payload_image w memory t.
Proof. intros Image Same x Cell. rewrite Same. now apply Image. Qed.

Lemma image_initial w t :
  payload_image w (objects w) (initial w) -> same_payload w t ->
  payload_image w (objects w) t.
Proof. intros Image Same x Cell. rewrite (Same _ Cell). now apply Image. Qed.

Lemma image_read w memory v z addr :
  payload_image w memory v ->
  (forall i, 0 <= i < Z.of_nat (size_bytes z) -> payload_cell w (addr + i)) ->
  read_at z (bytes v) addr = load_bytes memory addr (Z.of_nat (size_bytes z)).
Proof.
  intros Image Cells. transitivity (read_at z (m_bytes memory) addr).
  - apply read_at_agree. intros i Range. exact (proj1 (Image _ (Cells _ Range))).
  - apply read_at_load_bytes. intros i Range. exact (proj2 (Image _ (Cells _ Range))).
Qed.

Lemma image_write w memory v t z addr value :
  payload_image w memory v ->
  bytes t = write_at z (bytes v) addr value ->
  payload_image w (store_bytes memory addr (Z.of_nat (size_bytes z)) value) t.
Proof.
  intros Image Write x Cell. rewrite Write.
  unfold write_at, write_bytes, store_bytes. cbn [m_bytes].
  destruct ((addr <=? x) && (x <? addr + Z.of_nat (size_bytes z))).
  - split; [reflexivity|]. unfold byte_of. apply Z.mod_pos_bound. lia.
  - now apply Image.
Qed.

Definition move_address w m := buffer_base w + displacement m.

Lemma move_cells n w m :
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  fits_move n m ->
  forall i, 0 <= i < 8 -> payload_cell w (move_address w m + i).
Proof.
  intros Layout Grant (Lo & Hi) i Range.
  apply (buffer_data n _ _ Layout Grant). unfold move_address, in_buffer. lia.
Qed.

Lemma move_address_range n w m :
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  fits_move n m ->
  0 <= move_address w m /\ move_address w m + 8 <= size_modulus S64.
Proof.
  intros Layout Grant (Lo & Hi).
  pose proof (allowed_bounds _ _ _ (buffer_allowed _ _ Layout Grant)) as Bounds.
  change (0 <= buffer_base w /\ buffer_base w + n <= 2 ^ 48) in Bounds.
  unfold move_address. change (size_modulus S64) with 18446744073709551616. lia.
Qed.

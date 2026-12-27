(** Fil-C can fuse a [[check]] with the [[raw-access|raw access]]
    that consumes it. We follow the lines that [inst_lines] emits for
    one such instruction, starting with the pointer in the stack frame.
    A successful load writes its result back to a slot. A successful
    store changes the same bytes as the IR store.

    Both proofs cover full checks and [[half_check|half checks]] on
    integer accesses at offset zero. On an IR [[trap]], we follow the
    jump to the failure block and prove that every byte is unchanged.
    We stop before the block diagnoses the failure. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Ops Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Access
  Amd64RawLoad Amd64RawStore.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The state after the check

    The check leaves the live slots intact. We can therefore read
    the store's source or write the load's destination in the same
    frame that held the pointer. *)

Lemma prefix_frame cx live e s u :
  slots_laid_out cx -> frame_placed cx s -> represents cx live e s ->
  scratch_only s u -> bytes u = bytes s ->
  frame_placed cx u /\ represents cx live e u.
Proof.
  intros L F R [M G] B.
  assert (P : regs u RBP = regs s RBP) by (apply G; discriminate).
  split.
  - eapply frame_placed_preserved; eassumption.
  - eapply represents_same_frame; [exact L|exact P| |exact R]. now rewrite B.
Qed.

(** The load can overwrite the accumulator, and the store can
    overwrite the data register. Both belong to the scratch set. *)
Lemma scratch_after s u t :
  scratch_only s u -> mapped t = mapped u ->
  (forall g, g <> RAX -> g <> RDX -> regs t g = regs u g) ->
  scratch_only s t.
Proof.
  intros [M G] N H. split; [now rewrite N|].
  intros g X Y Z. now rewrite H, G by assumption.
Qed.

(** ## Loading an integer

    The type and result class determine how many bytes to check and
    how the processor extends the result. The destination slot holds
    exactly the integer returned by [Ops.int_load_res]. *)

Definition fused_load cx block i p side n d k t :=
  inst_lines cx block i
    (PInst (FFused (scalar_check side n Read) (ALoad d k t 0 (AtValue (Tmp p))))).

Lemma fused_load_lines cx block i p side n d k t :
  fused_load cx block i p side n d k t =
  prefix_lines cx p side n Read ++ raw_load cx t k d.
Proof.
  unfold prefix_lines. rewrite <- app_assoc. destruct side; reflexivity.
Qed.

(** The machine writes only the destination slot on success.
    On failure it leaves even that slot alone. *)
Theorem fused_load_correct cx block i live e s m p a base c side d off t k z hs :
  let n := Z.of_nat (size_bytes z) in
  let code := fused_load cx block i p side n d k t in
  integer_load t k = Some z ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  represents cx live e s -> slot cx (KTmp d) = Some off ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  exists result u,
    Ops.int_load_res t k m a c = Some result /\ scratch_only s u /\
    match result with
    | RVal (WInt v) =>
        run_check hs code s = Some (None, u) /\
        represents cx (live_after cx live d) (put d (WInt v) e) u /\
        regs u RAX = v /\
        bytes u = write_at S64 (bytes s) (slot_address off s) v
    | RTrap _ =>
        run_check hs code s = Some (Some (failure_label cx n Read), u) /\
        bytes u = bytes s
    | _ => False
    end.
Proof.
  intros n code W L E F R D P O.
  destruct (checked_prefix cx s m p a base c side z Read hs L E F P O)
    as [mid [S [B [A H]]]].
  fold n in H. unfold code. rewrite fused_load_lines, run_check_app.
  destruct (access_res m a c n Read 1) as [[[]|why|why]|] eqn:C; try contradiction.
  - destruct H as [Run [Acc [Apart V]]]. rewrite Run.
    destruct (prefix_frame cx live e s mid L F R S B) as [Frame Rep].
    assert (Range : 0 <= load_bytes m a n < size_modulus z).
    { unfold n. rewrite <- V. apply read_at_range. }
    rewrite <- A in Acc.
    destruct (raw_load_correct cx live e d off t k z mid
      (fun j => hs (List.length (prefix_lines cx p side n Read) + j)%nat)
      W L E D Frame Rep Acc) as [u [J [T [U [M [X G]]]]]].
    exists (RVal (WInt (load_bytes m a n))), u. split.
    + exact (integer_load_ok _ _ _ _ _ _ W C Range).
    + split.
      * eapply scratch_after; [exact S|exact M|]. intros. apply G. assumption.
      * rewrite A, V in T, U, X. rewrite B in U.
        unfold slot_address in U. rewrite (proj2 S RBP) in U by discriminate.
        exact (conj J (conj T (conj X U))).
  - exists (RTrap why), mid. split.
    + exact (integer_load_trap _ _ _ _ _ _ _ W C).
    + split; [exact S|]. rewrite H. now split.
Qed.

(** ## Storing an integer

    The store reads its source only after the check succeeds.
    An immediate or a live temporary supplies the integer, and
    the store width selects the low bytes to write. *)

Definition fused_store cx block i p side n w v :=
  inst_lines cx block i
    (PInst (FFused (scalar_check side n Write) (AStore w 0 v (AtValue (Tmp p))))).

Lemma fused_store_lines cx block i p side n w v :
  fused_store cx block i p side n w v =
  prefix_lines cx p side n Write ++ raw_store cx w v.
Proof.
  unfold prefix_lines. rewrite <- app_assoc. destruct side; reflexivity.
Qed.

(** The two memories need not agree on the stack or on headers.
    Wherever they did agree, writing the same operand preserves that
    agreement. The machine also leaves every byte outside the write
    untouched, even if it had no counterpart in the IR. *)
Lemma store_agreement z s u m a val :
  (forall x, bytes u x = write_at z (bytes s) a val x) ->
  forall x, bytes s x = m_bytes m x ->
    bytes u x = m_bytes (store_bytes m a (Z.of_nat (size_bytes z)) val) x.
Proof.
  intros W x Same. rewrite W, <- write_at_store_bytes.
  unfold write_at, write_bytes. now rewrite Same.
Qed.

(** A successful store preserves the live frame and changes exactly
    the bytes specified by the IR. A rejected store changes neither
    memory, even if its address is unmapped. *)
Theorem fused_store_correct cx block i ge live e s m p a base c side w z k v val hs :
  let n := Z.of_nat (size_bytes z) in
  let code := fused_store cx block i p side n w v in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  represents cx live e s -> operand_placed cx v -> operand_live live v ->
  Semantics.value_x ge e k v = Some (WInt val) ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  exists result m' u,
    Ops.store_res w m a c (WInt val) = Some (result, m') /\
    scratch_only s u /\ represents cx live e u /\
    (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x) /\
    match result with
    | RVal _ =>
        run_check hs code s = Some (None, u) /\
        (forall x, bytes u x = write_at z (bytes s) a val x)
    | RTrap _ =>
        run_check hs code s = Some (Some (failure_label cx n Write), u) /\
        bytes u = bytes s /\ m' = m
    | _ => False
    end.
Proof.
  intros n code W K L E F R Pl Live X P O.
  destruct (checked_prefix cx s m p a base c side z Write hs L E F P O)
    as [mid [S [B [A H]]]].
  destruct (prefix_frame cx live e s mid L F R S B) as [Frame Rep].
  fold n in H. unfold code. rewrite fused_store_lines, run_check_app.
  destruct (access_res m a c n Write 1) as [[[]|why|why]|] eqn:C; try contradiction.
  - destruct H as [Run [Acc [Apart V]]]. rewrite Run.
    rewrite <- A in Acc, Apart. rewrite (integer_store_bytes _ _ W) in Apart.
    destruct (raw_store_correct cx ge live e w z k v val mid
      (fun j => hs (List.length (prefix_lines cx p side n Write) + j)%nat)
      W K L E Pl Live X Frame Rep Acc Apart) as [u [J [T [M [G Q]]]]].
    rewrite A, B in T.
    exists ok, (store_bytes m a n val), u. split.
    + exact (integer_store_result _ _ _ _ _ _ _ W C).
    + split.
      * eapply scratch_after; [exact S|exact M|]. intros. apply G. assumption.
      * split; [exact Q|]. split; [now apply store_agreement|]. exact (conj J T).
  - exists (RTrap why), m, mid. split.
    + exact (integer_store_result _ _ _ _ _ _ _ W C).
    + split; [exact S|]. split; [exact Rep|]. split.
      * now rewrite B.
      * rewrite H. now repeat split.
Qed.

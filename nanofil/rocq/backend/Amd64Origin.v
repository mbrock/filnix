(** Before a call the backend records the source [[origin]] in the
    [[frame]] that the runtime can walk. This write must leave the
    thread pointer and any pointer arguments intact. Their reloads
    take place after the write.

    The frame record begins with the parent and the origin. Every
    regular slot and every [[root]] lies above these two words. We
    use the layout of a plan to justify that separation. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Asm Plan PlanTerm Layout Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Layout Amd64Checks
  Amd64Flow Amd64Flight Amd64Reload.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Writing the origin

    The linker gives the origin label its address. The emitted
    instructions put this address in `%rax` and then copy it to
    the second word of the frame record. *)

Definition call_origin rt cx origin :=
  symbol_address rt (origin_label (cx_name cx) "c") = Some origin /\
  0 <= origin < size_modulus S64.

Definition origin_address cx s := regs s RBP + (eight - cx_base cx).

Definition with_origin cx s origin :=
  set_bytes (write_at S64 (bytes s) (origin_address cx s) origin)
    (set_reg S64 RAX origin s).

(** The origin displacement fits the store instruction, and the
    entire destination word lies inside the mapped frame. *)
Lemma origin_operand cx s :
  frame_encodable cx -> frame_placed cx s -> origin_layout cx ->
  let d := eight - cx_base cx in
  memory_operand (mem d "rbp") = Some (mkAddress RBP d) /\
  effective_address (mkAddress RBP d) s = origin_address cx s /\
  accessible S64 (origin_address cx s) s = true.
Proof.
  intros Enc [Frame Map] [Base _] d.
  unfold frame_encodable in Enc. unfold origin_address, d, eight.
  split.
  - assert (Fit : fits_signed S32 (8 - cx_base cx) = true).
    { apply fits_signed_iff. change (-2147483648 <= 8 - cx_base cx < 2147483648). lia. }
    unfold memory_operand, mem. change (register "rbp") with (Some (S64,RBP)).
    now rewrite Fit.
  - split.
    + unfold effective_address, get_reg. cbn [address_base address_displacement].
      rewrite (wrap_small S64 (regs s RBP)) by lia. apply wrap_small. lia.
    + apply all_mapped_spec. intros i I. apply Map. cbn in I. lia.
Qed.

(** The store writes the resolved address without changing any
    argument register or the mapping of the stack. *)
Theorem origin_store_correct rt hs cx s origin :
  frame_encodable cx -> frame_placed cx s -> origin_layout cx ->
  call_origin rt cx origin ->
  run_flow rt hs (origin_store cx "c") s = Some (None, with_origin cx s origin, []).
Proof.
  intros Enc Frame Layout [Resolved Range].
  set (u := set_reg S64 RAX origin s).
  assert (Placed : frame_placed cx u).
  { eapply frame_placed_preserved; [exact Frame|reflexivity|reflexivity]. }
  destruct (origin_operand cx u Enc Placed Layout) as [Mem [Addr Access]].
  set (d := eight - cx_base cx) in *.
  assert (D : decode_line (ins "mov" "q" [reg "rax"; mem d "rbp"]) =
              Some (IStore S64 RAX (mkAddress RBP d))).
  { change (decode_move S64 (reg "rax") (mem d "rbp") =
            Some (IStore S64 RAX (mkAddress RBP d))).
    unfold decode_move. rewrite Mem. reflexivity. }
  assert (Load : flow_step rt (hs O)
    (ins "lea" "q" [rip (origin_label (cx_name cx) "c"); reg "rax"]) s =
    Some (None,u,[])).
  { change (symbolic_address rt (origin_label (cx_name cx) "c") "rax" s =
            Some (None,u,[])).
    unfold symbolic_address. now rewrite Resolved. }
  assert (Store : flow_step rt (hs 1%nat)
    (ins "mov" "q" [reg "rax"; mem d "rbp"]) u =
    Some (None,with_origin cx s origin,[])).
  { unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step].
    rewrite Addr, Access. unfold u.
    rewrite get_set_reg_same by reflexivity. rewrite wrap_small by exact Range.
    reflexivity. }
  unfold run_flow, origin_store. fold d. cbn [forward].
  rewrite Load, Store. reflexivity.
Qed.

(** ## Preparing the call arguments

    The code can still read every ordinary slot and every root
    after recording the origin. In particular the thread pointer
    and both words of the value for an atomic store survive. *)

(** The helper sees the origin at its designated address. The
    argument moves leave the rest of the caller's memory intact. *)
Definition origin_saved cx s origin t :=
  regs t RBP = regs s RBP /\ mapped t = mapped s /\
  bytes t = write_at S64 (bytes s) (origin_address cx s) origin /\
  read_at S64 (bytes t) (origin_address cx t) = origin.

Lemma with_origin_saved rt cx s origin :
  call_origin rt cx origin -> origin_saved cx s origin (with_origin cx s origin).
Proof.
  intros [_ Range]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  change (read_at S64 (write_at S64 (bytes s) (origin_address cx s) origin)
            (origin_address cx s) = origin).
  rewrite read_write_at_same. now apply wrap_small.
Qed.

(** The address of each slot lies at least one word above the origin. *)
Lemma slot_after_origin cx s origin k off :
  origin_layout cx -> slot cx k = Some off ->
  read_at S64 (bytes (with_origin cx s origin)) (slot_address off (with_origin cx s origin)) =
    read_at S64 (bytes s) (slot_address off s).
Proof.
  intros [_ Above] K. specialize (Above _ _ K).
  change (read_at S64 (write_at S64 (bytes s) (origin_address cx s) origin)
    (slot_address off s) = read_at S64 (bytes s) (slot_address off s)).
  apply read_write_at_apart. cbn. unfold slot_address, origin_address, eight. lia.
Qed.

Lemma thread_after_origin cx s origin thread :
  origin_layout cx -> thread_slot cx s thread ->
  thread_slot cx (with_origin cx s origin) thread.
Proof.
  intros Layout [off [Slot Value]]. exists off. split; [exact Slot|].
  now rewrite (slot_after_origin _ _ _ _ _ Layout Slot).
Qed.

Lemma stored_after_origin cx s origin v addr lower :
  origin_layout cx -> stored_pointer cx s v addr lower ->
  stored_pointer cx (with_origin cx s origin) v addr lower.
Proof.
  intros Layout. destruct v; try exact (fun H => H).
  intros [off [root [P [Q [A B]]]]].
  exists off, root. split; [exact P|]. split; [exact Q|].
  rewrite (slot_after_origin _ _ _ _ _ Layout P),
          (slot_after_origin _ _ _ _ _ Layout Q). now split.
Qed.

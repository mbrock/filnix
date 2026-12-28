(** We locate the relay's guards, payload
    instructions and branches in the emitted
    listing. A folded addition changes the
    length of the address calculation. The
    choice of upper or lower bound changes
    the length of the write check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Labels Amd64LoopAttempt Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditCheck Amd64AuditTable Amd64AuditABIRun Amd64AuditDecodedRange Amd64LocationEntry
  Amd64EmitLinear Amd64EmitPair Amd64EmitLinks Amd64LoopGuard Amd64EmitPrepared Amd64EmitWalkABI
  Amd64PatchBody Amd64PatchCode Amd64BufferGuard
  Amd64WordMoves Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyGuard Amd64CopyGraph Amd64CopyPositions
  Amd64CountedNative Amd64EmitReuse Amd64EmitWords Amd64Overlay Amd64TwinWords Amd64Relay Amd64RelayFuse
  Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard Amd64RelayGraph.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition write_guard_pc (inline : bool) := if inline then 40 else 41.
Definition send_pc inline side :=
  write_guard_pc inline + List.length (relay_guard inline side).

Definition relay_turn_pc inline side ws :=
  S (send_pc inline side) + List.length (flat_map relay_lines ws).

Definition relay_before inline d side :=
  let cx := relay_cx inline in
  relay_header inline ++ [label (block_label cx (TAtom "entry"));
                           label (block_label cx (TAtom "loop"))] ++
    relay_first inline ++ relay_second inline d side.

Definition relay_suffix inline :=
  relay_back inline ++ [label (block_label (relay_cx inline) (TAtom "exit"))] ++
    relay_exit inline ++ relay_exception inline ++ relay_handler inline read_kind ++
    relay_handler inline (patch_kind 8) ++ relay_info inline.

Lemma relay_parts inline d side ws :
  relay_listing inline d side ws =
    relay_before inline d side ++ flat_map relay_lines ws ++ relay_suffix inline.
Proof.
  unfold relay_listing, relay_body_lines, relay_before, relay_suffix.
  now rewrite <- !app_assoc.
Qed.

Lemma relay_sizes inline d :
  List.length (relay_header inline) = 24 /\
  List.length (relay_read inline) = 9 /\
  38 + List.length (relay_next inline d) = write_guard_pc inline.
Proof. destruct inline; vm_compute; repeat split. Qed.

Lemma relay_prefix_length inline d side :
  List.length (relay_before inline d side) = S (send_pc inline side).
Proof.
  destruct (relay_sizes inline d) as (Head & Read & Next).
  unfold relay_before, relay_first, relay_second, send_pc. rewrite !length_app, Head, Read.
  change (24 + (2 + (2 + (9 + 1) + (List.length (relay_next inline d) +
    (List.length (relay_guard inline side) + 1)))) = S (write_guard_pc inline +
    List.length (relay_guard inline side))). lia.
Qed.

Lemma relay_guard_positions inline d side ws :
  let code := relay_listing inline d side ws in
  placed code 28 (relay_read inline) /\
  nth_error code 37 = Some (data_line Read HR10) /\
  placed code (write_guard_pc inline) (relay_guard inline side) /\
  nth_error code (send_pc inline side) = Some (data_line Write HR10).
Proof.
  intro code. destruct (relay_sizes inline d) as (Head & Read & Next).
  assert (Before : placed code 0 (relay_before inline d side)).
  { unfold code. rewrite relay_parts. exact (placed_slice [] (relay_before inline d side)
      (flat_map relay_lines ws ++ relay_suffix inline)). }
  unfold relay_before, relay_first, relay_second in Before.
  rewrite !placed_append, !length_app, Head, Read in Before.
  destruct Before as (_ & _ & (_ & First & Load) & _ & Second & Store).
  change (placed code (38 + List.length (relay_next inline d)) (relay_guard inline side)) in Second.
  change (placed code (38 + List.length (relay_next inline d) + List.length (relay_guard inline side))
    [data_line Write HR10]) in Store.
  rewrite Next in Second, Store.
  exact (conj First (conj (proj1 Load) (conj Second (proj1 Store)))).
Qed.

Lemma relay_extra_position inline d side ws :
  placed (relay_listing inline d side ws) (S (send_pc inline side)) (flat_map relay_lines ws).
Proof.
  rewrite relay_parts, <- (relay_prefix_length inline d side). apply placed_slice.
Qed.

Lemma relay_skip inline d side ws :
  skipn (relay_turn_pc inline side ws) (relay_listing inline d side ws) = relay_suffix inline.
Proof.
  rewrite relay_parts. unfold relay_turn_pc. rewrite <- (relay_prefix_length inline d side).
  rewrite <- length_app, app_assoc, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Lemma relay_line_at inline d side ws pc :
  nth_error (relay_listing inline d side ws) (relay_turn_pc inline side ws + pc) =
    nth_error (relay_suffix inline) pc.
Proof. now rewrite <- nth_error_skipn, relay_skip. Qed.

Lemma relay_decoded_at inline d side ws pc ops :
  decoded_range (relay_suffix inline) pc ops ->
  decoded_at (relay_listing inline d side ws) (relay_turn_pc inline side ws + pc) ops.
Proof.
  intro Decode. apply decoded_range_at. unfold decoded_range.
  rewrite Nat.add_comm, <- skipn_skipn, relay_skip. exact Decode.
Qed.


(** ## Branch targets

    The stores introduce no labels. We can
    therefore find all the targets in the
    suffix even when the store list is long. *)

Lemma relay_plain ws : symbolic_labels (flat_map relay_lines ws) = [].
Proof. induction ws as [|[] ws IH]; [reflexivity|exact IH|exact IH]. Qed.

Lemma relay_labels inline d side :
  symbolic_labels (relay_before inline d side) =
    [copy_entry;".Lcopy_loop.entry";copy_loop_target].
Proof.
  unfold relay_before, relay_second, relay_next, relay_sum.
  destruct inline, side as [[]|]; destruct (d =? 0)%Z; vm_compute; reflexivity.
Qed.

Theorem relay_unique inline d side ws :
  unique_labels (relay_listing inline d side ws) = true.
Proof.
  apply unique_labels_spec. rewrite relay_parts, !symbolic_labels_app, relay_plain, relay_labels.
  destruct inline; vm_compute; match goal with
  | |- NoDup ?xs => exact (NoDup_nodup string_dec xs)
  end.
Qed.

Lemma relay_at_front inline d side ws :
  label_pc (relay_listing inline d side ws) copy_entry = Some 5 /\
  label_pc (relay_listing inline d side ws) copy_loop_target = Some 26.
Proof.
  destruct inline; vm_compute; now split.
Qed.

Definition relay_site (inline : bool) d side ws :=
  CountedSite (relay_listing inline d side ws) relay_bounds 26 (relay_turn_pc inline side ws)
    (if inline then -24 else -16)%Z (if inline then -72 else -64)%Z.

Theorem relay_offsets inline d side ws :
  countdown_code (relay_site inline d side ws).
Proof.
  destruct (relay_at_front inline d side ws) as [Entry Loop].
  refine (positions_from_suffix (relay_site inline d side ws) (relay_suffix inline)
    (relay_unique inline d side ws) Entry Loop (relay_skip inline d side ws) _).
  destruct inline; vm_compute; repeat split.
Qed.

Lemma relay_handler_at inline d side ws :
  let pc := relay_turn_pc inline side ws in
  let code := relay_listing inline d side ws in
  label_pc code (relay_failure inline read_kind) = Some (pc + 32) /\
  label_pc code (relay_failure inline (patch_kind 8)) = Some (pc + 38).
Proof.
  intros pc code. split; refine (unique_offset _ _ _ _ _
    (relay_unique inline d side ws) (relay_skip inline d side ws) _);
    destruct inline; vm_compute; reflexivity.
Qed.

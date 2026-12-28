(** We read the certificate at both checks.
    It tells us what the address and lower
    registers contain on every visit to these
    instructions. The value in the counter
    register can change between visits. *)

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
  Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard Amd64RelayGraph
  Amd64RelayStores Amd64RelayCertificate Amd64RelayPositions Amd64RelayEvidence Amd64TwinValid.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition relay_rows inline d side ws := relay_table inline d side (extra_rows d ws).

Record checked_relay inline d side ws w rt : Prop := {
  checked_offset : (-2147483648 <= d <= 2147483647)%Z;
  checked_fold : inline = true -> d = 0%Z /\ ws = [];
  checked_prior : justified_second d side;
  relay_objects : well_placed relay_bounds w;
  relay_frame_ready : frame_ready 104 w;
  relay_poll : poll_contract relay_bounds w rt;
  relay_valid_table :
    abi_table relay_bounds (relay_listing inline d side ws) copy_entry (relay_cx inline)
      (relay_rows inline d side ws) = true
}.

Theorem prepare_relay d ws w rt :
  valid (relay_module d ws) = Some true -> relay_shape d ws ->
  well_placed relay_bounds w -> frame_ready 104 w -> poll_contract relay_bounds w rt ->
  checked_relay (relay_inline d ws) d (relay_side d) ws w rt.
Proof.
  intros Valid Shape Layout Frame Poll.
  constructor; try assumption.
  - exact (proj1 Shape).
  - exact (proj2 Shape).
  - exact (relay_justified _ _ (proj1 Shape) Valid).
  - exact (relay_table_checked _ _ Valid Shape).
Qed.

Lemma relay_prepared inline d side ws w rt :
  checked_relay inline d side ws w rt ->
  prepared_call relay_bounds (relay_listing inline d side ws) copy_entry w rt.
Proof.
  intros [_ _ _ Layout Ready Poll Table].
  constructor; try assumption. now exists (relay_cx inline),(relay_rows inline d side ws).
Qed.

Lemma counted_relay inline d side ws w rt :
  checked_relay inline d side ws w rt ->
  counted_call (relay_site inline d side ws) w rt.
Proof.
  intro Checked. constructor; [apply relay_offsets|exact (relay_prepared _ _ _ _ _ _ Checked)].
Qed.

Definition relay_seen inline d side ws w rt hs :=
  arrives rt hs copy_entry (relay_listing inline d side ws) (initial w).

Lemma relay_begin inline d side ws w rt hs :
  relay_seen inline d side ws w rt hs 0 5 (initial w).
Proof. apply ArriveEntry. exact (proj1 (relay_at_front _ _ _ _)). Qed.

(** ## The guard inputs

    The second row describes the new address
    and records that the read succeeded. We
    use the checker's soundness theorem to
    recover those facts on the running machine. *)

Lemma relay_read_row inline d side ws :
  nth_error (relay_rows inline d side ws) 28 = Some (Some (relay_ready inline)).
Proof. destruct inline; vm_compute; reflexivity. Qed.

Lemma relay_write_row inline d side ws :
  (-2147483648 <= d <= 2147483647)%Z -> (inline = true -> d = 0%Z) ->
  nth_error (relay_rows inline d side ws) (write_guard_pc inline) =
    Some (Some (relay_pending inline d)).
Proof.
  intros Fits Fold.
  pose proof (proj1 (second_setup_checked inline d [] [] 0 Fits Fold)) as Len.
  unfold relay_rows, relay_table, graph_table, relay_fragments.
  cbn [flat_map]. unfold fragment_rows.
  cbn [relay_open relay_trip_fragment frag_start frag_rows frag_gap].
  unfold relay_second_rows. rewrite <- !app_assoc.
  revert Len. generalize (relay_next_rows inline d). intros next Length.
  destruct inline.
  - destruct next as [|a [|b [|c rest]]]; try discriminate.
    destruct side as [[]|]; vm_compute; reflexivity.
  - destruct next as [|a [|b [|c [|f rest]]]]; try discriminate.
    destruct side as [[]|]; vm_compute; reflexivity.
Qed.

Lemma relay_read_known inline d side ws w rt hs tick u :
  checked_relay inline d side ws w rt ->
  relay_seen inline d side ws w rt hs tick 28 u ->
  holds_all relay_bounds w (relay_ready inline) u.
Proof.
  intros [_ _ _ Layout Ready Poll Table] Seen.
  exact (known_at _ _ _ _ _ _ _ _ _ _ _ _ Table Layout Poll Seen (relay_read_row _ _ _ _)).
Qed.

Lemma relay_write_known inline d side ws w rt hs tick u :
  checked_relay inline d side ws w rt ->
  relay_seen inline d side ws w rt hs tick (write_guard_pc inline) u ->
  holds_all relay_bounds w (relay_pending inline d) u.
Proof.
  intros [Fits Fold _ Layout Ready Poll Table] Seen.
  exact (known_at _ _ _ _ _ _ _ _ _ _ _ _ Table Layout Poll Seen
    (relay_write_row _ _ _ _ Fits (fun H => proj1 (Fold H)))).
Qed.

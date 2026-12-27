(** We inspect the result that the machine leaves on
    the stack. The compiler spills a full word and later
    loads its low four bytes into the result register.

    We recover the slot contents immediately before the
    reload. This covers an attempted load even if the
    machine cannot read the slot. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditCheck Amd64AuditControl Amd64LoopAttempt
  Amd64Readback Amd64ReadbackCheck Amd64ReadbackRun
  Amd64ByteFamily Amd64LocationSpills Amd64PressureFamily Amd64PressureCertificate
  Amd64PressureLocations Amd64PressureReadback.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Projecting a checked row

    The second table contains a phase for each covered
    position. We recover what that phase means about
    the actual registers and bytes. *)

Lemma readback_at_phase a code entry cx q value table phases w rt hs tick pc v stage :
  check_readback a code entry cx q value table phases = true ->
  nth_error phases pc = Some (Some stage) ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  phase_holds a q w value stage v.
Proof.
  unfold check_readback. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt.
  destruct (readback_word _ _) as [actual|] eqn:Word; [|intros [_ Bad]; discriminate].
  rewrite andb_true_iff, Z.eqb_eq. intros [[ABI Range] [-> History]] Slot Layout Poll Seen.
  pose proof (readback_edges a code entry w rt hs q value table
    (readback_abi _ _ _ _ _ ABI) Layout Poll Range Word) as Edges.
  destruct (control_sound rt hs entry code (initial w) Waiting phase_eqb
    (readback_transfer q table) phases (phase_holds a q w value)
    History I (phase_weaker a q w value) Edges tick pc v Seen) as (found & At & Known & _).
  rewrite Slot in At. now injection At as <-.
Qed.

(** ## The slot at the reload

    A spill and eight arithmetic instructions separate
    the byte load and the reload. At the reload, the
    table must still identify the same frame slot. *)

Definition spilled_saved_pc form d := (spilled_load_pc form d + 2)%nat.

Definition spilled_reload_pc form d := (spilled_saved_pc form d + 8)%nat.

Lemma spilled_slot_at form d :
  0 <= d < 8 ->
  firstn 9 (skipn (spilled_saved_pc form d) (spilled_phases form d)) =
    repeat (Some (Spilled (-8))) 9 /\
  nth_error (spilled_phases form d) (S (spilled_reload_pc form d)) = Some (Some (Selected RDX)).
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; now split.
Qed.

Lemma repeated_row {A} (table : list A) start count x pc :
  firstn count (skipn start table) = repeat x count ->
  (start <= pc < start + count)%nat -> nth_error table pc = Some x.
Proof.
  intros Rows Range.
  set (i := (pc - start)%nat).
  assert (Index : (i < count)%nat) by (unfold i; lia).
  replace pc with (start + i)%nat by (unfold i; lia).
  rewrite <- nth_error_skipn, <- (nth_error_repeat x Index), <- Rows.
  rewrite nth_error_firstn, (proj2 (Nat.ltb_lt i count) Index). reflexivity.
Qed.

Theorem spilled_while_saved n d w rt hs tick pc v :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  (spilled_saved_pc (choose_store n) d <= pc <= spilled_reload_pc (choose_store n) d)%nat ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick pc v ->
  read_at S32 (bytes v) (effective_address (mkAddress RBP (-8)) v) =
    byte_of (wrap S64 n) d.
Proof.
  intros Range Layout Poll Position Seen.
  pose proof (proj1 (spilled_slot_at (choose_store n) d Range)) as Rows.
  unfold spilled_reload_pc in Position.
  pose proof (repeated_row _ _ _ _ pc Rows ltac:(lia)) as Row.
  exact (proj2 (readback_at_phase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (spilled_result_checked n d Range) Row Layout Poll Seen)).
Qed.

Theorem spilled_at_reload n d w rt hs tick v :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick
    (spilled_reload_pc (choose_store n) d) v ->
  read_at S32 (bytes v) (effective_address (mkAddress RBP (-8)) v) =
    byte_of (wrap S64 n) d.
Proof.
  intros Range Layout Poll Seen.
  refine (spilled_while_saved _ _ _ _ _ _ _ _ Range Layout Poll _ Seen).
  unfold spilled_reload_pc. lia.
Qed.

Theorem spilled_after_reload n d w rt hs tick v :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick
    (S (spilled_reload_pc (choose_store n) d)) v ->
  get_reg S32 RDX v = byte_of (wrap S64 n) d.
Proof.
  intros Range Layout Poll Seen.
  exact (proj2 (readback_at_phase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (spilled_result_checked n d Range) (proj2 (spilled_slot_at _ d Range)) Layout Poll Seen)).
Qed.

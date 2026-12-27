(** We compare the compiler's assembly and the version
    with a different register allocation. We identify
    both pointer words at the load in the changed code.

    If both runs return, they agree on the byte result,
    status, return address and every object byte. The
    two runs can make different choices for undefined
    flags. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditState Amd64AuditWorld Amd64AuditClaims Amd64AuditFacts Amd64AuditSpans
  Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun Amd64AuditArea
  Amd64Location Amd64LocationByte Amd64ByteFamily Amd64ByteCertificate Amd64ByteSource
  Amd64Readback Amd64ReadbackRun Amd64ReadbackTrace Amd64ReadbackByte Amd64ReadbackExamples
  Amd64ByteAgreement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The new homes

    The second block uses R11 for the address and
    R10 for the displaced pointer. The load copies
    this second address into RAX. Both pointers still
    use the lower word supplied by the caller. *)

Definition alternate_pointer := PointerClaim (PmReg HR11) 24 RDX 0 RCX.
Definition alternate_displaced d := PointerClaim (PmReg HR10) 24 RDX d RCX.

Definition alternate_load form d :=
  let table := alternate_table form d in
  let pc := S (byte_reuse_pc form) in
  locations_at table pc alternate_pointer &&
  locations_at table pc (alternate_displaced d) &&
  match nth_error table pc with
  | Some (Some k) => has_origin (Origin RDX d) (known_reg (words k) RAX)
  | _ => false
  end.

Lemma alternate_homes form d :
  0 <= d < 8 -> alternate_load form d = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.


Theorem alternate_address n d w rt hs tick v :
  let form := choose_store n in
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (reallocated_code form d) (initial w)
    tick (S (byte_reuse_pc form)) v ->
  get_reg S64 RBP v = sp w - 8 /\
  read_at S64 (bytes v) (get_reg S64 RBP v - 24) = get_reg S64 RCX (initial w) /\
  get_reg S64 R11 v = byte_base w /\
  get_reg S64 R10 v = raw_address (byte_base w) d /\
  get_reg S64 RAX v = get_reg S64 R10 v.
Proof.
  intros form Range Layout Poll Seen.
  pose proof (alternate_checked n d Range) as Check.
  unfold check_readback in Check. rewrite !andb_true_iff in Check.
  pose proof (abi_location_table _ _ _ _ _ (proj1 (proj1 Check))) as Table.
  destruct (Table _ _ _ Layout Poll _ _ _ Seen) as (k & At & Valid).
  pose proof (alternate_homes form d Range) as Hints.
  unfold alternate_load in Hints. rewrite !andb_true_iff in Hints.
  destruct Hints as [[Base Displaced] Operand].
  pose proof (locations_at_sound _ _ _ _ _ _ Table Base _ _ _ Layout Poll _ _ Seen) as Original.
  pose proof (locations_at_sound _ _ _ _ _ _ Table Displaced _ _ _ Layout Poll _ _ Seen) as Moved.
  split; [exact (location_base _ _ _ _ Original)|].
  split; [exact (location_lower _ _ _ _ Original)|].
  split; [exact (eq_trans (location_address _ _ _ _ Original) (input_word w RDX))|].
  assert (Delta : get_reg S64 R10 v = raw_address (byte_base w) d).
  { exact (location_address _ _ _ _ Moved). }
  split; [exact Delta|].
  fold form in At. rewrite At in Operand. apply has_origin_eq in Operand.
  rewrite Delta. exact (holds_reg _ _ _ (proj1 (proj2 Valid)) _ _ Operand).
Qed.

(** ## Agreement on return

    We compare each successful run with the same IR
    execution. The ordinary code and the reallocated
    code must therefore write the same bytes and
    perform the same payload accesses. *)

Theorem alternate_return n d w rt hs fuel target t trace :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  run_loop fuel rt hs byte_entry (reallocated_code (choose_store n) d) (initial w) =
    Some (Returned target,t,trace) ->
  byte_agreement n d (reallocated_code (choose_store n) d) w target t trace.
Proof.
  intro Range.
  exact (validated_byte_return _ _ _ _ _ _ _ _ _ _ _ _ _ (alternate_checked n d Range)).
Qed.

Lemma agreeing_payload n d code w target t trace code' target' t' trace' :
  byte_agreement n d code w target t trace ->
  byte_agreement n d code' w target' t' trace' ->
  forall x, payload_cell w x -> bytes t x = bytes t' x.
Proof.
  intros First Second x Cell.
  destruct (Z_lt_ge_dec x (byte_base w)) as [Lo|Lo].
  - rewrite (byte_unchanged _ _ _ _ _ _ _ First _ Cell (or_introl Lo)).
    symmetry. exact (byte_unchanged _ _ _ _ _ _ _ Second _ Cell (or_introl Lo)).
  - destruct (Z_lt_ge_dec x (byte_base w + 8)) as [Hi|Hi].
    + set (i := x - byte_base w). assert (Index : 0 <= i < 8) by (unfold i; lia).
      replace x with (byte_base w + i) by (unfold i; lia).
      now rewrite (byte_contents _ _ _ _ _ _ _ First _ Index),
        (byte_contents _ _ _ _ _ _ _ Second _ Index).
    + assert (After : byte_base w + 8 <= x) by lia.
      rewrite (byte_unchanged _ _ _ _ _ _ _ First _ Cell (or_intror After)).
      symmetry. exact (byte_unchanged _ _ _ _ _ _ _ Second _ Cell (or_intror After)).
Qed.

Theorem reallocation_preserves n d w rt hs fuel target t trace hs' fuel' target' t' trace' :
  let other := reallocated_code (choose_store n) d in
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  run_loop fuel rt hs byte_entry (byte_code n d) (initial w) = Some (Returned target,t,trace) ->
  run_loop fuel' rt hs' byte_entry other (initial w) = Some (Returned target',t',trace') ->
  target = target' /\
  get_reg S64 RSP t = get_reg S64 RSP t' /\
  get_reg S32 RDX t = get_reg S32 RDX t' /\
  get_reg S8 RAX t = get_reg S8 RAX t' /\
  payload_trace (byte_code n d) (initial w) trace = payload_trace other (initial w) trace' /\
  forall x, payload_cell w x -> bytes t x = bytes t' x.
Proof.
  intros other Range Layout Poll Run Rerun.
  pose proof (compiled_byte_return _ _ _ _ _ _ _ _ _ Range Layout Poll Run) as First.
  pose proof (alternate_return _ _ _ _ _ _ _ _ _ Range Layout Poll Rerun) as Second.
  pose proof (agreeing_payload _ _ _ _ _ _ _ _ _ _ _ First Second) as Payload.
  destruct First as [[_ Return Stack _] Status Answer _ _ _ Traffic].
  destruct Second as [[_ Return' Stack' _] Status' Answer' _ _ _ Traffic'].
  subst other. rewrite Return, Return', Stack, Stack', Answer, Answer', Status, Status',
    Traffic, Traffic'. repeat split. exact Payload.
Qed.

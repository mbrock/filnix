(** A counted loop can have a variable number of
    instructions in its body. Its frame can also
    grow as the allocator reserves more slots.
    The code that decrements the counter, polls
    and returns uses the same instruction sequence
    across these changes.

    We locate the instructions by their offsets
    from the decrement. Each application checks
    the locations against the emitted listing. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64EmitBranchWalk Amd64CopyIRCount Amd64CopyStart Amd64FipStoreExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Record counted_site := CountedSite {
  counted_code : list line;
  counted_bounds : call_bounds;
  counted_head : nat;
  counted_turn : nat;
  thread_slot : Z;
  origin_slot : Z
}.

Definition copy_location := ".Lcopy_loop..origin_n".

Definition flag_ops x :=
  [Ordinary (ILoad S64 (mkAddress RBP (thread_slot x)) RDI);
   TestByte 14 (mkAddress RDI 8)].

Definition restore_ops x :=
  [Rip copy_origin RAX; Ordinary (IStore S64 RAX (mkAddress RBP (origin_slot x)))].

Definition unlink_ops x :=
  [Ordinary (ILoad S64 (mkAddress RBP (thread_slot x)) RSI);
   Ordinary (ILoad S64 (mkAddress RBP (origin_slot x - 8)) RDI);
   Ordinary (IStore S64 RDI (mkAddress RSI 16))].

Definition pop_ops x :=
  [Ordinary (ILoad S64 (mkAddress RBP (thread_slot x - 16)) RBX);
   Ordinary (ILoad S64 (mkAddress RBP (thread_slot x - 24)) R12);
   Leave].

(** ## Locations in the emitted code

    The branch to the exit skips the poll.
    The branch on the poll flag skips only the
    slow path. Both jumps refer to labels, so
    the certificate checks their destinations
    as well as the intervening instructions. *)

Section Positions.
Local Open Scope nat_scope.
Variable x : counted_site.
Let code := counted_code x.
Let pc := counted_turn x.

Record countdown_code : Prop := {
  count_unique : unique_labels code = true;
  count_entry : label_pc code copy_entry = Some 5;
  count_head : label_pc code copy_loop_target = Some (counted_head x);
  count_poll : label_pc code copy_poll_target = Some (pc + 12);
  count_exit : label_pc code copy_exit_target = Some (pc + 14);
  count_sub : decoded_at code pc (offset_ops R12 R10 (-1));
  count_branch : decoded_at code (pc + 2) [Jump (Some CondE) copy_exit_target];
  count_move : decoded_at code (pc + 3) [Ordinary (IMov S64 (SReg R10) R12)];
  count_flag : decoded_at code (pc + 4) (flag_ops x);
  count_skip : decoded_at code (pc + 6) [Jump (Some CondE) copy_poll_target];
  count_argument : decoded_at code (pc + 7) [Rip copy_location RSI];
  count_call : nth_error code (pc + 8) = Some (ins0 "call" [plt poll_helper]);
  count_reset : decoded_at code (pc + 9) (restore_ops x);
  count_join : nth_error code (pc + 11) = Some (Label (LSym copy_poll_target));
  count_jump : decoded_at code (pc + 12) [Jump None copy_loop_target];
  count_unlink : decoded_at code (pc + 14) (unlink_ops x);
  count_clear : decoded_at code (pc + 17) [clear_status];
  count_pop : decoded_at code (pc + 18) (pop_ops x);
  count_ret : nth_error code (pc + 21) = Some (ins0 "ret" [])
}.
End Positions.

Record counted_call x w rt : Prop := {
  counted_offsets : countdown_code x;
  counted_prepared : prepared_call (counted_bounds x) (counted_code x) copy_entry w rt
}.

Definition counted_seen x w rt hs := arrives rt hs copy_entry (counted_code x) (initial w).

Lemma counted_begin x w rt hs :
  countdown_code x -> counted_seen x w rt hs 0 5 (initial w).
Proof. intro Code. apply ArriveEntry. exact (count_entry _ Code). Qed.

Definition copy_site n ms := CountedSite (copy_listing n ms) copy_bounds 24 (turn_pc ms) (-16) (-56).

Theorem copy_offsets n ms : countdown_code (copy_site n ms).
Proof.
  destruct (copy_at_front n ms) as [Entry Loop].
  destruct (copy_targets n ms) as [Poll [Exit _]].
  constructor.
  { exact (copy_unique n ms). }
  { exact Entry. }
  { exact Loop. }
  { exact Poll. }
  { exact Exit. }
  { cbn [counted_code counted_turn copy_site].
    rewrite <- (Nat.add_0_r (turn_pc ms)). apply decoded_suffix. reflexivity. }
  all: cbn [counted_code counted_turn copy_site].
  all: first [apply decoded_suffix; reflexivity | rewrite line_suffix; reflexivity].
Qed.

Lemma counted_copy n ms w rt :
  checked_copy n ms w rt -> counted_call (copy_site n ms) w rt.
Proof. intro Checked. exact (Build_counted_call _ _ _ (copy_offsets n ms)
  (copy_prepared _ _ _ _ Checked)). Qed.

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
  Amd64EmitBranchWalk Amd64CopyIRCount Amd64CopyStart Amd64FipStoreExit Amd64EmitPair.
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

Local Open Scope nat_scope.

(** ## Positions relative to the decrement

    Only the body length and frame layout vary.
    We can check a short suffix in isolation and
    then move the results to the full listing.
    Unique labels rule out an earlier definition
    of a branch target. *)

Lemma resolved_name code target pc :
  label_pc code target = Some pc -> In target (symbolic_labels code).
Proof.
  revert pc. induction code as [|l code IH]; intros pc Found; [discriminate|].
  cbn [label_pc] in Found. destruct (seek target l) eqn:Miss.
  - destruct (label_pc code target) as [i|] eqn:Here; [|discriminate].
    specialize (IH i eq_refl).
    destruct l as [[]| | |]; try exact IH. now right.
  - destruct l as [[|name]| | |]; try discriminate.
    cbn [seek] in Miss. destruct (String.eqb name target) eqn:Same; [|discriminate].
    left. now apply String.eqb_eq.
Qed.

Lemma no_earlier_label target pre :
  avoids target pre = true -> skips_label target pre = true.
Proof.
  unfold skips_label, avoids. induction pre as [|l pre IH]; [auto|].
  cbn [forallb]. rewrite !andb_true_iff. intros [Miss Tail]. split; [|now apply IH].
  destruct l as [[|name]| | |]; try reflexivity.
  cbn in Miss. rewrite negb_true_iff in Miss. cbn [seek]. now rewrite Miss.
Qed.

Lemma unique_offset code offset suffix target pc :
  unique_labels code = true -> skipn offset code = suffix ->
  label_pc suffix target = Some pc -> label_pc code target = Some (offset + pc).
Proof.
  intros Unique <- Found.
  assert (Len : List.length (firstn offset code) = offset).
  { rewrite length_firstn. apply Nat.min_l.
    destruct (le_dec offset (List.length code)); [assumption|].
    rewrite skipn_all2 in Found by lia. discriminate. }
  set (pre := firstn offset code).
  pose proof (firstn_skipn offset code) as Parts. fold pre in Parts.
  rewrite <- Parts in Unique. rewrite <- Parts at 1.
  rewrite <- Len at 2. apply pc_beyond; [|exact Found].
  exact (no_earlier_label _ _ (unique_target target pre _ Unique (resolved_name _ _ _ Found))).
Qed.

Definition countdown_suffix x tail :=
  label_pc tail copy_poll_target = Some 12 /\
  label_pc tail copy_exit_target = Some 14 /\
  decoded_range tail 0 (offset_ops R12 R10 (-1)) /\
  decoded_range tail 2 [Jump (Some CondE) copy_exit_target] /\
  decoded_range tail 3 [Ordinary (IMov S64 (SReg R10) R12)] /\
  decoded_range tail 4 (flag_ops x) /\
  decoded_range tail 6 [Jump (Some CondE) copy_poll_target] /\
  decoded_range tail 7 [Rip copy_location RSI] /\
  nth_error tail 8 = Some (ins0 "call" [plt poll_helper]) /\
  decoded_range tail 9 (restore_ops x) /\
  nth_error tail 11 = Some (Label (LSym copy_poll_target)) /\
  decoded_range tail 12 [Jump None copy_loop_target] /\
  decoded_range tail 14 (unlink_ops x) /\
  decoded_range tail 17 [clear_status] /\
  decoded_range tail 18 (pop_ops x) /\
  nth_error tail 21 = Some (ins0 "ret" []).

Lemma positions_from_suffix x tail :
  unique_labels (counted_code x) = true ->
  label_pc (counted_code x) copy_entry = Some 5 ->
  label_pc (counted_code x) copy_loop_target = Some (counted_head x) ->
  skipn (counted_turn x) (counted_code x) = tail ->
  countdown_suffix x tail -> countdown_code x.
Proof.
  intros Unique Entry Loop Suffix
    (Poll & Exit & Sub & Branch & Move & Flag & Skip & Arg & Call & Reset & Join &
      JumpTo & Unlink & Clear & Pop & Ret).
  constructor.
  { exact Unique. }
  { exact Entry. }
  { exact Loop. }
  { exact (unique_offset _ _ _ _ _ Unique Suffix Poll). }
  { exact (unique_offset _ _ _ _ _ Unique Suffix Exit). }
  { rewrite <- (Nat.add_0_r (counted_turn x)). apply decoded_range_at.
    unfold decoded_range. rewrite Nat.add_0_r, Suffix. exact Sub. }
  all: first [apply decoded_range_at; unfold decoded_range;
      rewrite Nat.add_comm, <- skipn_skipn, Suffix; assumption
    | rewrite <- nth_error_skipn, Suffix; assumption].
Qed.

Definition copy_site n ms := CountedSite (copy_listing n ms) copy_bounds 24 (turn_pc ms) (-16)%Z (-56)%Z.

Theorem copy_offsets n ms : countdown_code (copy_site n ms).
Proof.
  destruct (copy_at_front n ms) as [Entry Loop].
  refine (positions_from_suffix (copy_site n ms) (copy_suffix n) (copy_unique n ms) Entry Loop
    (skip_to_suffix n ms) _). vm_compute. repeat split.
Qed.

Lemma counted_copy n ms w rt :
  checked_copy n ms w rt -> counted_call (copy_site n ms) w rt.
Proof. intro Checked. exact (Build_counted_call _ _ _ (copy_offsets n ms)
  (copy_prepared _ _ _ _ Checked)). Qed.

(** We prove the same guarantees in a file with
    arbitrary preceding and following procedures.
    Both calls in the history and each intervening
    instruction use their actual file positions and
    the same choices of undefined flags. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory Amd64ReleaseTransfer Amd64ReleaseAfter
  Amd64AuditControl Amd64AuditEffect Amd64ReleaseRun Amd64AuditEffectProof Amd64AuditPermit
  Amd64AuditInterface Amd64AuditSafety Amd64AuditAllocCompiler Amd64ReleaseSafety
  Amd64Labels Amd64AuditPiece Amd64AuditX87 Amd64AuditModule Amd64AuditSelected.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma release_append before code after :
  release_code (before ++ code ++ after) =
    release_code before ++ release_code code ++ release_code after.
Proof. unfold release_code. now rewrite !map_app. Qed.

Lemma release_length code : List.length (release_code code) = List.length code.
Proof. apply length_map. Qed.

Definition release_unique before code after :=
  unique_labels (release_code before ++ release_code code ++ release_code after) = true.

Lemma release_at_file before code after rt hs entry s tick pc v :
  release_unique before code after ->
  release_arrives rt (piece_choices (release_code before) hs) entry code s tick pc v ->
  release_arrives rt hs entry (before ++ code ++ after) s tick (List.length before + pc) v.
Proof.
  intros Unique Seen. apply release_from_view.
  rewrite release_append, <- (release_length before).
  exact (allocation_visit _ _ _ _ _ _ _ _ _ _ Unique (release_seen _ _ _ _ _ _ _ _ Seen)).
Qed.

Lemma release_inside before code after rt hs entry s tick pc v :
  piece_confined (release_code before) (release_code code) (release_code after) entry ->
  release_arrives rt hs entry (before ++ code ++ after) s tick pc v ->
  exists off, pc = List.length before + off /\ off < List.length code /\
    release_arrives rt (piece_choices (release_code before) hs) entry code s tick off v.
Proof.
  intros Confined Seen. apply release_seen in Seen. rewrite release_append in Seen.
  destruct (Confined _ _ _ _ _ _ Seen) as (off & At & Inside & Here).
  rewrite release_length in At, Inside. exists off.
  split; [exact At|]. split; [exact Inside|]. now apply release_from_view.
Qed.

(** ## The two earlier calls

    An allocation that we use as evidence in the
    procedure must also have occurred in the whole
    file. For a released object we repeat this
    argument up to the call to [free]. *)

Lemma allocation_at_file before code after rt hs entry a w tick e :
  release_unique before code after ->
  allocation_occurred rt (piece_choices (release_code before) hs) entry
    (release_code code) a w tick e ->
  allocation_occurred rt hs entry (release_code (before ++ code ++ after)) a w tick e.
Proof.
  intros Unique (Event & Done & earlier & pc & l & Time & Seen & At & Decode & Step).
  rewrite release_append. split; [exact Event|]. split; [exact Done|].
  exists earlier,(List.length (release_code before) + pc),l. split; [exact Time|].
  split; [exact (allocation_visit _ _ _ _ _ _ _ _ _ _ Unique Seen)|].
  rewrite piece_line by (apply nth_error_Some; congruence). now repeat split.
Qed.

Lemma history_at_file before code after rt hs entry a w tick life :
  release_unique before code after ->
  lifetime_history rt (piece_choices (release_code before) hs) entry code a w tick life ->
  lifetime_history rt hs entry (before ++ code ++ after) a w tick life.
Proof.
  intros Unique. destruct life as [|e|e t]; [exact (fun H => H)|now apply allocation_at_file|].
  intros (Safe & earlier & pc & v & Earlier & Allocation & Seen & Here & Args & Step).
  split; [exact Safe|]. exists earlier,(List.length before + pc),v. split; [exact Earlier|].
  split; [exact (allocation_at_file _ _ _ _ _ _ _ _ _ _ Unique Allocation)|].
  split; [exact (release_at_file _ _ _ _ _ _ _ _ _ _ Unique Seen)|].
  rewrite piece_line by (apply nth_error_Some; congruence). exact (conj Here (conj Args Step)).
Qed.

Theorem release_safe_file before code after sy f spec :
  release_unique before code after ->
  piece_confined (release_code before) (release_code code) (release_code after) (symbol spec) ->
  release_safe_entry sy f spec code ->
  release_safe_entry sy f spec (before ++ code ++ after).
Proof.
  intros Unique Confined Safe w rt hs Layout Poll Alloc Release tick pc v Seen.
  destruct (release_inside _ _ _ _ _ _ _ _ _ _ Confined Seen) as (off & -> & Inside & Here).
  destruct (Safe _ _ _ Layout Poll Alloc Release _ _ _ Here) as (Kept & life & Past & Line).
  split; [exact Kept|]. exists life.
  split; [exact (history_at_file _ _ _ _ _ _ _ _ _ _ Unique Past)|].
  intros name suffix args At. rewrite piece_line in At by exact Inside.
  specialize (Line _ _ _ At). unfold piece_choices in Line. rewrite release_length in Line. exact Line.
Qed.

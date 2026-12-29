(** We follow the same object from its allocation to
    its release and then to any later instruction of
    the checked function. Every later memory operand
    misses the entire former payload. The proof uses
    the runtime contracts for allocation and release
    and the space that the caller reserves. *)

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
  Amd64Labels Amd64AuditPiece Amd64AuditX87 Amd64AuditModule Amd64AuditSelected Amd64ReleaseFile Amd64ReleaseCompiler
  Amd64ReleaseSuffix Amd64ReleaseContinuation Amd64ReleaseSuffixFile.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition disjoint_after a entry code :=
  forall w rt hs, release_caller a w rt ->
  forall tick site before result n pc v,
  release_suffix rt hs entry code (initial w) tick site before result n pc v ->
  exists e, allocation_occurred rt hs entry (release_code code) a w tick e /\
    release_arguments a w e before /\ release_result w e before result /\
    read_at S64 (bytes before) (allocation_base e - 16) = allocation_limit e /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
    exists op, audit_decode (release_view (Ins name suffix args)) = Some op /\
      allocation_direct op /\
      forall addr width need, touches op = Operand addr width need ->
        let p := effective_address addr v in
        p + width <= allocation_base e \/ allocation_limit e <= p.

Lemma disjoint_file before code after entry a cx table :
  release_unique before code after ->
  release_table a code entry cx table = true ->
  disjoint_after a entry (before ++ code ++ after).
Proof.
  intros Unique Checked w rt hs Caller tick site prev result n pc v Path.
  destruct (release_suffix_inside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Unique Caller Checked Path) as (call & off & -> & -> & Part).
  destruct (no_released_access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Checked Part)
    as (e & Alloc & Args & End & Bound & Later).
  exists e. split; [now apply allocation_at_file|]. split; [exact Args|].
  split; [exact End|]. split; [exact Bound|].
  pose proof (suffix_arrives _ _ _ _ _ _ _ _ _ _ _ _ Part) as Reached.
  intros name suffix args At.
  rewrite piece_line in At by exact (suffix_bounded _ _ _ _ _ _ _ _ _ _ _ Caller Checked Reached).
  exact (Later _ _ _ At).
Qed.

(** ## The compiler result

    The procedure can appear anywhere in a file.
    We use the label and control checks to place
    both the release and the later instruction in
    that procedure. *)

Theorem compiled_disjoint rounds mode source item p :
  compile_release rounds mode source item = Some p ->
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  disjoint_after a entry (entry_code p) /\
  disjoint_after a entry (entry_file p).
Proof.
  intro Build.
  destruct (compile_release_sound _ _ _ _ _ Build)
    as (md & outputs & _ & _ & _ & _ & (_ & Piece & _ & Whole) & Checked & _).
  unfold check_release_entry in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as (((Unique & _) & _) & Good).
  pose proof (proj2 (release_checked _ _ _ _ _ Good)) as Table.
  split.
  - intros w rt hs Caller tick site before result n pc v Path.
    exact (no_released_access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Table Path).
  - rewrite (output_slice _ _ _ Piece) in Whole.
    rewrite Whole in Unique |- *. rewrite release_append in Unique.
    exact (disjoint_file _ _ _ _ _ _ _ Unique Table).
Qed.

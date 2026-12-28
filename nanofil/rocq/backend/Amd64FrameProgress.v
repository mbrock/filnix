(** We prove that a machine can traverse a sequence
    of ordinary instructions when the caller has mapped
    its stack and thread record. The control proof tells
    us which bytes each operand can touch. The test here
    uses those facts without simulating the register file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit Amd64AuditCheck
  Amd64AuditRun Amd64AuditABI Amd64AuditABIRun Amd64AuditArea
  Amd64LocationEntry Amd64CursorProgress.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A test for one line

    We accept labels, register operations and ordinary
    accesses to stack or thread bytes. A guard or payload
    instruction needs its own progress argument. *)

Definition frame_operand footprint :=
  match footprint with
  | Registers => true
  | Operand addr _ _ =>
      match area_of addr with Frame | Thread => true | _ => false end
  | _ => false
  end.

Definition frame_line code pc :=
  match nth_error code pc with
  | Some (Label (LSym _)) => true
  | _ => match progress_at code pc with
         | Some footprint => frame_operand footprint
         | None => false
         end
  end.

Lemma frame_available a w rt hs entry code tick pc v footprint :
  area_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  frame_ready (stack_depth a) w ->
  arrives rt hs entry code (initial w) tick pc v ->
  progress_at code pc = Some footprint -> frame_operand footprint = true ->
  bytes_available (mapped (initial w)) v footprint.
Proof.
  intros Areas Layout Poll Ready Seen At Test.
  destruct footprint as [|addr n need| | |]; try discriminate; [exact I|].
  destruct (progress_line _ _ _ At) as (name & suffix & args & op & Here & Dec & _ & Touch).
  pose proof (Areas _ _ _ Layout Poll _ _ _ _ _ _ _ _ _ _ Seen Here Dec Touch) as Area.
  cbn [bytes_available]. apply all_mapped_spec. intros i Range.
  cbn [frame_operand] in Test. destruct (area_of addr); try discriminate.
  - destruct Area as (Lo & Hi & _). apply (stack_present _ _ Ready). lia.
  - destruct Area as (Lo & Hi & _). apply (thread_present _ _ Ready). lia.
Qed.

Lemma frame_step a w rt hs entry code tick pc v :
  procedure_abi a code entry -> area_safe a code entry ->
  well_placed a w -> poll_contract a w rt -> frame_ready (stack_depth a) w ->
  arrives rt hs entry code (initial w) tick pc v ->
  frame_line code pc = true ->
  exists k t, arrives rt hs entry code (initial w) k (S pc) t.
Proof.
  intros ABI Areas Layout Poll Ready Seen Test.
  unfold frame_line in Test.
  destruct (progress_at code pc) as [footprint|] eqn:At.
  - destruct (progress_line _ _ _ At) as (name & suffix & args & op & Here & _).
    rewrite Here in Test.
    destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Seen At
      (frame_available _ _ _ _ _ _ _ _ _ _ Areas Layout Poll Ready Seen At Test)) as (t & Next).
    now exists (S tick),t.
  - destruct (nth_error code pc) as [[[|name]| | |]|] eqn:Here; try discriminate.
    exists tick,v. exact (ArriveLabel _ _ _ _ _ _ _ _ _ Seen Here).
Qed.

(** ## Traversing a range of lines

    The ending position is the next line to execute.
    Labels advance the program counter while leaving the
    count of executed instructions unchanged. *)

Definition frame_lines code first stop :=
  Nat.leb first stop && forallb (frame_line code) (seq first (stop - first)).

Theorem frame_progress a w rt hs entry code tick first stop v :
  procedure_abi a code entry -> area_safe a code entry ->
  well_placed a w -> poll_contract a w rt -> frame_ready (stack_depth a) w ->
  arrives rt hs entry code (initial w) tick first v ->
  frame_lines code first stop = true ->
  exists k t, arrives rt hs entry code (initial w) k stop t.
Proof.
  intros ABI Areas Layout Poll Ready Seen Test.
  unfold frame_lines in Test. rewrite andb_true_iff, Nat.leb_le in Test.
  destruct Test as [Le Rows].
  remember (stop - first)%nat as len. revert first tick v Seen Le Rows Heqlen.
  induction len as [|len IH]; intros first tick v Seen Le Rows Eq.
  - replace stop with first by lia. now exists tick,v.
  - cbn [seq forallb] in Rows. apply andb_true_iff in Rows as [Head Tail].
    destruct (frame_step _ _ _ _ _ _ _ _ _ ABI Areas Layout Poll Ready Seen Head)
      as (k & t & Next).
    exact (IH _ _ _ Next ltac:(lia) Tail ltac:(lia)).
Qed.

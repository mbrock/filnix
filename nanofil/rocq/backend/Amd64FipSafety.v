(** We discharge the direct call contract by checking the
    whole file. For a finite execution, induction on the
    nesting depth supplies the contract for every callee,
    including a recursive invocation of the caller itself.

    The visit theorem also covers an unfinished execution.
    For example a faulting instruction in a recursive call
    still needs permission for its entire operand. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditRun Amd64AuditABI
  Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck Amd64FipModel
  Amd64FipVisits.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Returning across procedure boundaries

    The budget decreases when the call pushes a new frame.
    A return restores the caller's full budget for later calls.
    No successful return is possible at depth zero. *)

Theorem execution_contract rounds area n file rt link :
  checked_file rounds (stride area) file = true ->
  forall w, honours area n file rt w (execution file rt link n).
Proof.
  intro Checked. induction n as [|n IH].
  - intros w name proc s target t _ _ _ [].
  - intros w name proc s target t Found Layout Poll Done.
    destruct (resolved _ _ _ Found) as [Present ->].
    exact (verified_return _ _ _ _ _ _ _ _ _ _ _ Checked Present Layout Poll
      (IH (enter w s)) Done).
Qed.

Theorem execution_safe rounds area height file proc rt link w target t :
  checked_file rounds (stride area) file = true -> resolve file (entry proc) = Some proc ->
  reserved area (depth proc) height w -> stack_poll area w rt ->
  execution file rt link height (entry proc) (initial w) target t ->
  restored (scalar_bounds (depth proc)) w target t /\ older area w t.
Proof.
  intros Checked Found Layout Poll Done.
  assert (Base : enter w (initial w) = w) by (destruct w; reflexivity).
  rewrite <- Base in Layout, Poll |- *.
  exact (execution_contract _ _ _ _ _ _ Checked w _ _ (initial w) _ _ Found Layout Poll Done).
Qed.

(** ## Reaching a nested activation

    We track the initial machine of the innermost active
    procedure. Its heap, thread and stack interval come from
    the original caller. Its stack pointer comes from the
    push that entered this activation. *)

Theorem reached_position rounds area file rt link height start s inside u pc v :
  checked_file rounds (stride area) file = true ->
  reached file rt link height start s inside u pc v ->
  forall proc w, resolve file start = Some proc ->
  reserved area (depth proc) height (enter w s) -> stack_poll area (enter w s) rt ->
  exists active n, resolve file inside = Some active /\
    reserved area (depth active) (S n) (enter w u) /\
    stack_poll area (enter w u) rt /\
    positioned rounds file active area (enter w u) pc v.
Proof.
  intros Checked Visit.
  induction Visit as [n start s pc v Seen|
    n start s pc v l name inside u next t Seen At Direct Mapped Inner IH].
  - intros proc w Found Layout Poll.
    destruct (resolved _ _ _ Found) as [Present Eq].
    exists proc,n. split; [exact Found|]. split; [exact Layout|]. split; [exact Poll|].
    rewrite Eq in Seen.
    exact (visited_position _ _ _ _ _ _ _ _ _ Checked Present Layout Poll
      (execution_contract _ _ _ _ _ _ Checked _) _ _ Seen).
  - intros proc w Found Layout Poll.
    destruct (resolved _ _ _ Found) as [Present Eq]. rewrite Eq in Seen.
    destruct (visited_position _ _ _ _ _ _ _ _ _ Checked Present Layout Poll
      (execution_contract _ _ _ _ _ _ Checked _) _ _ Seen)
      as (k & Line & Facts).
    destruct (check_call _ _ _ _ _ _ _ _ _ _ _ (link pc) _ Checked Present Layout Poll Facts Line At Direct)
      as [[callee [Target [_ [_ [_ [Space Valid]]]]]] _].
    exact (IH callee w Target Space Valid).
Qed.

(** ## Permission before execution

    At an ordinary instruction the existing safety theorem
    checks its actual memory operand. At a direct call we
    check the push, the target and the callee's entry
    assumptions. A returning callee can resume only at the
    supplied continuation. *)

Definition safe_line area file rt link proc w pc v n l :=
  match direct_target l with
  | None => forall h, safe_attempt rt h (scalar_bounds (depth proc)) w l v
  | Some name =>
      exists callee, can_enter area n file rt proc w v name (link pc) callee /\
        forall target t, execution file rt link n name (pushed v (link pc)) target t ->
          target = wrap S64 (link pc) /\ resumed area (depth proc) w v t
  end.

Theorem reached_safe rounds area file rt link height proc w inside u pc v :
  checked_file rounds (stride area) file = true ->
  resolve file (entry proc) = Some proc ->
  reserved area (depth proc) height w -> stack_poll area w rt ->
  reached file rt link height (entry proc) (initial w) inside u pc v ->
  exists active n, resolve file inside = Some active /\
    reserved area (depth active) (S n) (enter w u) /\
    intact (scalar_bounds (depth active)) (enter w u) v /\ older area (enter w u) v /\
    forall name suffix args, nth_error (code file) pc = Some (Ins name suffix args) ->
      safe_line area file rt link active (enter w u) pc v n (Ins name suffix args).
Proof.
  intros Checked Found Layout Poll Seen.
  assert (Base : enter w (initial w) = w) by (destruct w; reflexivity).
  rewrite <- Base in Layout, Poll.
  destruct (reached_position _ _ _ _ _ _ _ _ _ _ _ _ Checked Seen proc w Found Layout Poll)
    as (active & n & Selected & Space & Valid & k & Line & Facts).
  pose proof (proj1 (resolved _ _ _ Selected)) as Present.
  exists active,n. split; [exact Selected|]. split; [exact Space|].
  split; [exact (proj1 (proj1 Facts))|]. split; [exact (proj2 Facts)|].
  intros name suffix args At. unfold safe_line.
  destruct (direct_target _) as [callee|] eqn:Direct.
  - destruct (check_call _ _ _ _ _ _ _ _ _ _ _ (link pc) _ Checked Present Space Valid Facts Line At Direct)
      as [[body Granted] _].
    exists body. split; [exact Granted|]. intros target t Done.
    destruct Granted as (Resolves & Ready & _ & _ & Child & CanPoll).
    pose proof (execution_contract _ _ _ _ _ _ Checked w _ _ _ _ _ Resolves Child CanPoll Done)
      as Returned.
    exact (resume_summary _ _ _ _ _ _ _ _ _ Space Ready Returned).
  - intro h. destruct (verified_ordinary _ _ _ _ _ _ _ _ _ Checked Present Line At Direct)
      as (op & post & Decode & Accept & _).
    exact (proj1 (scalar_approved rt h _ _ _ _ _ _ _ _ _ _ Space Valid Facts Decode Accept)).
Qed.

(** We prove that every successful return from a
    cold [[getter]] supplies the linked address in
    both result registers. The code constructs
    these values after the last helper call.

    No assumption about publication in the cache
    enters this result. The memory and ABI effects
    of calling the runtime need their own contract. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64FipPush
  Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCold Amd64GetterColdPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(** ## The active instruction

    The two runtime calls go through the external
    helper interface. A direct call to another
    procedure would contradict the emitted getter
    at this line. *)

Section Activation.
Context {file : assembly} {d : local_data} {start : nat} {rt : linkage} {gp base : Z}
        {s : machine} {link : continuation} {summaries : returns}.
Hypothesis Found : local_entry file d start.
Hypothesis Cold : cold_cache d rt gp base s.

Lemma cold_line i v l :
  cold_point rt gp base s i v ->
  nth_error (code file) (start+i) = Some l ->
  nth_error (all_getter_lines d) i = Some l /\ direct_target l = None.
Proof.
  intros Point At. assert (Bound : i < List.length (all_getter_lines d)).
  { change (i < 22). destruct Point; lia. }
  destruct (nth_error (all_getter_lines d) i) as [line|] eqn:Here.
  - rewrite (local_placed _ _ _ Found _ _ Here) in At. injection At as ->.
    split; [reflexivity|]. destruct Point; injection Here as <-; reflexivity.
  - apply nth_error_None in Here. lia.
Qed.

Lemma cold_label i v name :
  cold_point rt gp base s i v ->
  nth_error (all_getter_lines d) i = Some (Label (LSym name)) ->
  cold_point rt gp base s (S i) v.
Proof. intros Point At. destruct Point; try discriminate. constructor. now constructor. Qed.

Theorem cold_visits pc v :
  visits file rt link summaries (local_getter d) s pc v ->
  exists i, pc = start+i /\ cold_point rt gp base s i v.
Proof.
  intro Seen. induction Seen as [pc Entry|pc v name Seen IH At|
    pc v op suffix args h dst t next Seen IH At Direct Step Next|
    pc v l name target t next Seen IH At Direct Map Returned Next].
  - rewrite (local_start_pc _ _ _ Found) in Entry. injection Entry as <-.
    exists 0. rewrite Nat.add_0_r. split; [reflexivity|constructor].
  - destruct IH as (i & -> & Point). exists (S i).
    rewrite Nat.add_succ_r. split; [reflexivity|].
    exact (cold_label _ _ _ Point (proj1 (cold_line _ _ _ Point At))).
  - destruct IH as (i & -> & Point).
    pose proof (proj1 (cold_line _ _ _ Point At)) as Line.
    destruct (cold_step Found Cold _ _ _ _ _ h _ _ Point Line Step) as (j & Goes & After).
    rewrite Next in Goes. injection Goes as ->. exists j. now split.
  - destruct IH as (i & -> & Point).
    rewrite (proj2 (cold_line _ _ _ Point At)) in Direct. discriminate.
Qed.

Theorem cold_finishes target t :
  finishes file rt link summaries (local_getter d) s target t ->
  cold_exit rt gp base s (Returned target) t.
Proof.
  intros (pc & v & op & suffix & args & h & Seen & At & Direct & Step).
  destruct (cold_visits _ _ Seen) as (i & -> & Point).
  pose proof (proj1 (cold_line _ _ _ Point At)) as Line.
  exact (cold_step Found Cold _ _ _ _ _ h _ _ Point Line Step).
Qed.
End Activation.

Theorem cold_reached file d start rt gp base s link n inside u pc v :
  local_entry file d start -> cold_cache d rt gp base s ->
  reached file rt link n (local_getter d) s inside u pc v ->
  inside = local_getter d /\ u = s /\
  exists i, pc = start+i /\ cold_point rt gp base s i v.
Proof.
  intros Found Cold Seen. inversion Seen as [m f t j x Visit
    |m f t j x l callee sub y k z Visit At Direct Map Child]; subst.
  - split; [reflexivity|]. split; [reflexivity|]. exact (cold_visits Found Cold _ _ Visit).
  - destruct (cold_visits Found Cold _ _ Visit) as (i & -> & Point).
    rewrite (proj2 (cold_line Found _ _ _ Point At)) in Direct. discriminate.
Qed.

(** ## Values passed into and out of the runtime

    The getter supplies the address of the header
    to initialization. It adds sixteen to that same
    symbol to return the payload address. *)

Local Open Scope Z_scope.

Lemma init_registers d rt gp base s h :
  cold_cache d rt gp base s ->
  let v := init_arguments gp base s h in
  get_reg S64 RDI v = get_reg S64 RDI s /\
  get_reg S64 RSI v = get_reg S64 RSI s /\
  get_reg S64 RDX v = gp /\ get_reg S64 RCX v = base-16 /\
  get_reg S64 RBX v = get_reg S64 RDI s /\
  get_reg S64 RSP v = push_at s.
Proof.
  intros Cold v. pose proof (cold_cache_range _ _ _ _ _ Cold) as GP.
  pose proof (cold_object_range _ _ _ _ _ Cold) as Obj.
  unfold v, init_arguments, cache_argument, saved_thread, saved_rbx, pushed.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    apply wrap_small. lia.
  - split.
    + rewrite get_set_reg_same by reflexivity. apply wrap_small.
      change (size_modulus S64) with (2^64). lia.
    + split.
      * rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
        apply wrap_small, get_reg_range.
      * rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
        unfold push_at. apply wrap_wrap.
Qed.

Lemma slow_pair base t :
  16 <= base < 2 ^ 48 ->
  get_reg S64 RAX (slow_return base t) = base /\
  get_reg S64 RDX (slow_return base t) = base.
Proof.
  intro Range. unfold slow_return, result_pair, result_address.
  split; rewrite !get_set_reg_other by discriminate;
    rewrite get_set_reg_same by reflexivity;
    apply wrap_small; change (size_modulus S64) with (2^64); lia.
Qed.

Theorem cold_pointer file d start rt gp base s link height target t :
  local_entry file d start -> cold_cache d rt gp base s ->
  execution file rt link height (local_getter d) s target t ->
  get_reg S64 RAX t = base /\ get_reg S64 RDX t = base.
Proof.
  intros Found Cold Done. destruct height; [contradiction|].
  destruct (cold_finishes Found Cold _ _ Done) as (u & _ & _ & _ & _ & ->).
  exact (slow_pair _ _ (cold_object_range _ _ _ _ _ Cold)).
Qed.

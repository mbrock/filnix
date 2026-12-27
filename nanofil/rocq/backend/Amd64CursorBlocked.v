(** A native fault leaves the runner with no completed
    trace. We can still ask which instructions the machine
    reached. The first fault bounds the instruction count
    of every visit and identifies the last attempt.

    We keep the entry state and the choices of undefined
    flags fixed. Different visits to a loop instruction
    can then be distinguished by their instruction counts. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Labels Amd64Procedure
  Amd64ProcedureLoop Amd64LoopTrace Amd64LoopAttempt Amd64TraceDeterminism Amd64AuditBlocked.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Resuming detection

    A label can move the program counter without
    changing the instruction count. We therefore
    retain the whole fault report as we cross a label
    or execute an instruction. *)

Lemma blocked_suffix fuel rt hs entry code s n last tick pc v :
  first_blocked fuel rt hs entry code s = Some (n,last) ->
  arrives rt hs entry code s tick pc v ->
  exists k, blocked_at (S k) rt hs code tick pc v = Some (n,last).
Proof.
  intros Fault Seen.
  assert (Later : exists k, blocked_at k rt hs code tick pc v = Some (n,last)).
  { induction Seen as [pc Entry|j pc u name Prev IH LabelAt
      |j pc u op suffix args dst v next Prev IH Line Step Next].
    - exists fuel. unfold first_blocked in Fault. rewrite Entry in Fault.
      destruct (unique_labels code); [exact Fault|discriminate].
    - destruct IH as [[|k] Later]; [discriminate|].
      exists k. cbn [blocked_at] in Later. now rewrite LabelAt in Later.
    - destruct IH as [[|k] Later]; [discriminate|].
      exists k. cbn [blocked_at] in Later. now rewrite Line, Step, Next in Later. }
  destruct Later as [[|k] Found]; [discriminate|now exists k].
Qed.

Lemma blocked_count fuel rt hs code tick pc v n last :
  blocked_at fuel rt hs code tick pc v = Some (n,last) -> tick <= n.
Proof.
  revert tick pc v. induction fuel as [|fuel IH]; intros tick pc v; [discriminate|].
  cbn [blocked_at]. destruct (nth_error code pc) as [[[|name]| |op suffix args|]|];
    try discriminate.
  - apply IH.
  - destruct (procedure_step rt _ _ _) as [[[dst|why] t]|]; [|discriminate|].
    + destruct (next_pc _ _ _) as [next|]; [|discriminate].
      intro More. specialize (IH _ _ _ More). lia.
    + intro Found. injection Found as -> _. lia.
Qed.

Theorem blocked_arrival_bound fuel rt hs entry code s n last tick pc v :
  first_blocked fuel rt hs entry code s = Some (n,last) ->
  arrives rt hs entry code s tick pc v ->
  tick <= n.
Proof.
  intros Fault Seen. destruct (blocked_suffix _ _ _ _ _ _ _ _ _ _ _ Fault Seen) as [k Later].
  exact (blocked_count _ _ _ _ _ _ _ _ _ Later).
Qed.

(** ## The last attempt

    Every earlier instruction has a successor.
    The final instruction has none. This identifies
    both the line and its dynamic visit, even when
    that line also ran on an earlier iteration. *)

Theorem blocked_attempts fuel rt hs entry code s n last tick pc v op suffix args :
  first_blocked fuel rt hs entry code s = Some (n,last) ->
  arrives rt hs entry code s tick pc v ->
  nth_error code pc = Some (Ins op suffix args) ->
  (tick < n /\ exists dst t next,
     procedure_step rt (hs tick pc) (Ins op suffix args) v = Some (Continue dst,t) /\
     next_pc code pc dst = Some next) \/
  (tick = n /\ pc = last /\
     procedure_step rt (hs tick pc) (Ins op suffix args) v = None).
Proof.
  intros Fault Seen At.
  destruct (blocked_suffix _ _ _ _ _ _ _ _ _ _ _ Fault Seen) as [k Later].
  cbn [blocked_at] in Later. rewrite At in Later.
  destruct (procedure_step rt _ _ _) as [[[dst|why] t]|] eqn:Step; [|discriminate|].
  - destruct (next_pc _ _ _) as [next|] eqn:Next; [|discriminate].
    left. split; [exact (blocked_count _ _ _ _ _ _ _ _ _ Later)|].
    exists dst,t,next. now split.
  - right. injection Later as -> ->. now repeat split.
Qed.

Theorem blocked_instruction_iff fuel rt hs entry code s n last tick pc :
  first_blocked fuel rt hs entry code s = Some (n,last) ->
  (blocked_instruction rt hs entry code s tick pc <-> tick = n /\ pc = last).
Proof.
  intro Fault. split.
  - intros (v & op & suffix & args & Seen & At & Stop).
    destruct (blocked_attempts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fault Seen At)
      as [(_ & dst & t & next & Step & _) | (Count & Line & _)].
    + congruence.
    + now split.
  - intros [-> ->]. exact (proj1 (first_blocked_sound _ _ _ _ _ _ _ _ Fault)).
Qed.

(** ## The observable prefix

    The observer records successful instructions only.
    After the fault, giving the observer more fuel cannot
    change the trace. Every finite observation is a prefix
    of this one. *)

Local Lemma blocked_full fuel rt hs code tick pc v n last :
  blocked_at fuel rt hs code tick pc v = Some (n,last) ->
  let full := observe_at fuel rt hs code tick pc v in
  tick + List.length full = n /\
  forall more, fuel <= more -> observe_at more rt hs code tick pc v = full.
Proof.
  cbv zeta. revert tick pc v. induction fuel as [|fuel IH]; intros tick pc v; [discriminate|].
  cbn [blocked_at observe_at].
  destruct (nth_error code pc) as [[[|name]| |op suffix args|]|] eqn:At; try discriminate.
  - intro Fault. destruct (IH _ _ _ Fault) as [Count Exact]. split; [exact Count|].
    intros [|more] Bound; [lia|]. cbn [observe_at]. rewrite At. apply Exact. lia.
  - destruct (procedure_step rt _ _ _) as [[[dst|why] t]|] eqn:Step; [|discriminate|].
    + destruct (next_pc _ _ _) as [next|] eqn:Next; [|discriminate].
      intro Fault. destruct (IH _ _ _ Fault) as [Count Exact]. split.
      * cbn [List.length]. lia.
      * intros [|more] Bound; [lia|]. cbn [observe_at].
        now rewrite At, Step, Next, (Exact more ltac:(lia)).
    + intro Fault. injection Fault as -> _. split; [now rewrite Nat.add_0_r|].
      intros [|more] Bound; [lia|]. cbn [observe_at]. now rewrite At, Step.
Qed.

Theorem first_blocked_trace fuel rt hs entry code s n last :
  first_blocked fuel rt hs entry code s = Some (n,last) ->
  exists full, observe_loop fuel rt hs entry code s = Some full /\
    List.length full = n /\
    forall tr, loop_trace rt hs entry code s tr <-> exists tail, full = tr ++ tail.
Proof.
  unfold first_blocked. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [pc|] eqn:Entry; [|discriminate].
  intro Fault. destruct (blocked_full _ _ _ _ _ _ _ _ _ Fault) as [Count Exact].
  exists (observe_at fuel rt hs code 0 pc s). split; [unfold observe_loop; now rewrite Entry|].
  split; [exact Count|]. intro tr. split.
  - intros (start & At & Path). rewrite Entry in At. injection At as <-.
    destruct (path_observe_at _ _ _ _ _ _ _ Path) as [k Run].
    destruct (observe_more k (Nat.max k fuel) rt hs code 0 pc s (Nat.le_max_l _ _))
      as [tail Prefix].
    exists tail. now rewrite (Exact _ (Nat.le_max_r _ _)), Run in Prefix.
  - intros [tail Prefix].
    pose proof (observations_shorten _ _ _ _ _ _ _ (List.length tr)
      (observe_at_path fuel rt hs code 0 pc s)) as Short.
    rewrite Prefix, firstn_app, firstn_all, Nat.sub_diag in Short.
    cbn [firstn] in Short. rewrite app_nil_r in Short.
    exists pc. now split.
Qed.

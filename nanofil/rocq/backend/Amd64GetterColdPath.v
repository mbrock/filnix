(** We follow each visit inside the slow branch of
    a local [[getter]]. The first helper receives
    the thread pointer, the caller's origin and the
    two linked symbols. The second helper runs only
    when the first reports a new initialization.

    We first allow arbitrary helper effects. This
    separates control flow and the returned pointer
    from the runtime obligations for memory and
    saved registers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Plan Abi Layout EmitObject Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64FipPush Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(** ## The helper calls

    The getter saves RBX below its return address.
    It keeps the thread pointer in RBX across the
    first call so it can pass it to the second. *)

Definition saved_rbx s h :=
  pushed (cold_branch s h) (get_reg S64 RBX s).

Definition saved_thread s h :=
  set_reg S64 RBX (get_reg S64 RDI s) (saved_rbx s h).

Definition cache_argument gp s h := set_reg S64 RDX gp (saved_thread s h).

Definition init_arguments gp base s h :=
  set_reg S64 RCX (base-16) (cache_argument gp s h).

Definition finish_arguments t h :=
  set_reg S64 RDI (get_reg S64 RBX t) (init_test h t).

Definition began rt gp base s t :=
  accessible S64 (push_at s) s = true /\
  exists h, call_helper rt begin_name (init_arguments gp base s h) = Some t.

Definition finished rt gp base s u :=
  exists t h, began rt gp base s t /\ init_completed t = false /\
    call_helper rt end_name (finish_arguments t h) = Some u.

Inductive initialized rt gp base s : machine -> Prop :=
| InitKnown t h : began rt gp base s t -> init_completed t = true ->
    initialized rt gp base s (init_test h t)
| InitDone u : finished rt gp base s u -> initialized rt gp base s u.

Definition stack_word t := read_at S64 (bytes t) (get_reg S64 RSP t).

Definition restore_rbx t :=
  set_reg S64 RSP (get_reg S64 RSP t + 8) (set_reg S64 RBX (stack_word t) t).

Definition result_address base t := set_reg S64 RAX base (restore_rbx t).
Definition result_pair base t := set_reg S64 RDX base (result_address base t).
Definition slow_return base t :=
  set_reg S64 RSP (get_reg S64 RSP (restore_rbx t) + 8) (result_pair base t).

(** ## The visited states

    The two labels have different roles. The first
    jump skips the slow label. The second jump can
    skip the final helper, or the execution can fall
    through its label. *)

Inductive cold_point rt gp base s : nat -> machine -> Prop :=
| FirstWord : cold_point rt gp base s 0 s
| SecondWord : cold_point rt gp base s 1 (cold_load s)
| EmptyTest : cold_point rt gp base s 2 (cold_pair s)
| EmptyJump h : cold_point rt gp base s 3 (cold_branch s h)
| SaveRBX h : cold_point rt gp base s 8 (cold_branch s h)
| SaveThread h : accessible S64 (push_at s) s = true ->
    cold_point rt gp base s 9 (saved_rbx s h)
| ResolveCache h : accessible S64 (push_at s) s = true ->
    cold_point rt gp base s 10 (saved_thread s h)
| ResolveObject h : accessible S64 (push_at s) s = true ->
    cold_point rt gp base s 11 (cache_argument gp s h)
| BeginCall h : accessible S64 (push_at s) s = true ->
    cold_point rt gp base s 12 (init_arguments gp base s h)
| ResultTest t : began rt gp base s t -> cold_point rt gp base s 13 t
| ResultJump t h : began rt gp base s t -> cold_point rt gp base s 14 (init_test h t)
| PassThread t h : began rt gp base s t -> init_completed t = false ->
    cold_point rt gp base s 15 (init_test h t)
| EndCall t h : began rt gp base s t -> init_completed t = false ->
    cold_point rt gp base s 16 (finish_arguments t h)
| EndLabel t : finished rt gp base s t -> cold_point rt gp base s 17 t
| LoadRBX t : initialized rt gp base s t -> cold_point rt gp base s 18 t
| LoadResult t : initialized rt gp base s t -> accessible S64 (get_reg S64 RSP t) t = true ->
    cold_point rt gp base s 19 (restore_rbx t)
| CopyResult t : initialized rt gp base s t -> accessible S64 (get_reg S64 RSP t) t = true ->
    cold_point rt gp base s 20 (result_address base t)
| SendResult t : initialized rt gp base s t -> accessible S64 (get_reg S64 RSP t) t = true ->
    cold_point rt gp base s 21 (result_pair base t).

Definition cold_exit rt gp base s why v :=
  exists t, initialized rt gp base s t /\
    accessible S64 (get_reg S64 RSP t) t = true /\
    accessible S64 (get_reg S64 RSP (restore_rbx t)) t = true /\
    why = Returned (stack_word (restore_rbx t)) /\ v = slow_return base t.

(** ## Execution of one instruction

    We state the successor by its line index. An
    instruction can proceed only if the corresponding
    machine step succeeds. We keep the mapping tests
    on both the push and the pop. *)

Section Step.
Context {file : assembly} {d : local_data} {start : nat} {rt : linkage} {gp base : Z}
        {s : machine}.
Hypothesis Found : local_entry file d start.
Hypothesis Cold : cold_cache d rt gp base s.

Definition cold_next pc act v :=
  match act with
  | Continue dst =>
      exists i, next_pc (code file) pc dst = Some (start+i) /\ cold_point rt gp base s i v
  | Stop why => cold_exit rt gp base s why v
  end.

Local Ltac forward_at index :=
  exists index; split; [cbn [next_pc resume_pc]; f_equal; lia|].

Lemma cold_step i v op suffix args h act t :
  cold_point rt gp base s i v ->
  nth_error (all_getter_lines d) i = Some (Ins op suffix args) ->
  procedure_step rt h (Ins op suffix args) v = Some (act,t) ->
  cold_next (start+i) act t.
Proof.
  intros Point At Step. destruct (initial_loads _ _ _ _ _ h Cold) as [First Second].
  unfold ins in First, Second. destruct Point;
    cbn [all_getter_lines warm_lines slow_lines app nth_error ins ins0 label] in At;
    try discriminate At; injection At as <- <- <-.
  - rewrite First in Step.
    injection Step as <- <-. forward_at 1. constructor.
  - rewrite Second in Step.
    injection Step as <- <-. forward_at 2. constructor.
  - change (Some (Continue None,cold_branch s h) = Some (act,t)) in Step.
    injection Step as <- <-. forward_at 3. constructor.
  - change (Some (Continue (Some (local_slow d)),cold_branch s h0) = Some (act,t)) in Step.
    injection Step as <- <-. exists 8. split; [exact (local_slow_pc _ _ _ Found)|constructor].
  - change ((if accessible S64 (push_at s) s
             then Some (Continue None,saved_rbx s h0) else None) = Some (act,t)) in Step.
    destruct (accessible _ _ _) eqn:Map; [|discriminate].
    injection Step as <- <-. forward_at 9. now constructor.
  - change (Some (Continue None,saved_thread s h0) = Some (act,t)) in Step.
    injection Step as <- <-. forward_at 10. now constructor.
  - change ((match symbolic_address rt (local_cache d) "rdx" (saved_thread s h0) with
      | Some (dst,v,[]) => Some (Continue dst,v)
      | _ => None end) = Some (act,t)) in Step.
    unfold symbolic_address in Step.
    rewrite (cold_cache_location _ _ _ _ _ Cold) in Step.
    injection Step as <- <-. forward_at 11. now constructor.
  - change ((match symbolic_address rt (local_object d) "rcx" (cache_argument gp s h0) with
      | Some (dst,v,[]) => Some (Continue dst,v)
      | _ => None end) = Some (act,t)) in Step.
    unfold symbolic_address in Step.
    rewrite (cold_object_location _ _ _ _ _ Cold) in Step.
    injection Step as <- <-. forward_at 12. now constructor.
  - change (option_map (fun v => (Continue None,v))
      (call_helper rt begin_name (init_arguments gp base s h0)) = Some (act,t)) in Step.
    destruct (call_helper _ _ _) as [u|] eqn:Call; [|discriminate].
    injection Step as <- <-. forward_at 13. constructor. split; [assumption|now exists h0].
  - change (Some (Continue None,init_test h t0) = Some (act,t)) in Step.
    injection Step as <- <-. forward_at 14. now constructor.
  - change (Some (Continue (if init_completed t0 then Some (local_done d) else None),
                  init_test h0 t0) = Some (act,t)) in Step.
    injection Step as <- <-. destruct (init_completed t0) eqn:Test.
    + exists 18. split; [exact (local_done_pc _ _ _ Found)|].
      constructor. now constructor.
    + forward_at 15. now constructor.
  - change (Some (Continue None,finish_arguments t0 h0) = Some (act,t)) in Step.
    injection Step as <- <-. forward_at 16. now constructor.
  - change (option_map (fun v => (Continue None,v))
      (call_helper rt end_name (finish_arguments t0 h0)) = Some (act,t)) in Step.
    destruct (call_helper _ _ _) as [u|] eqn:Call; [|discriminate].
    injection Step as <- <-. forward_at 17. constructor. exists t0,h0. auto.
  - change ((if accessible S64 (get_reg S64 RSP t0) t0
             then Some (Continue None,restore_rbx t0) else None) = Some (act,t)) in Step.
    destruct (accessible _ _ _) eqn:Map; [|discriminate].
    injection Step as <- <-. forward_at 19. now constructor.
  - change ((match symbol_address rt (local_object d) with
      | Some x => Some (Continue None, result_address (x+16) t0)
      | None => None end) = Some (act,t)) in Step.
    rewrite (cold_object_location _ _ _ _ _ Cold) in Step.
    replace (base-16+16)%Z with base in Step by lia.
    injection Step as <- <-. forward_at 20. now constructor.
  - change (Some (Continue None,
      set_reg S64 RDX (get_reg S64 RAX (result_address base t0)) (result_address base t0)) =
      Some (act,t)) in Step.
    unfold result_address in Step. rewrite get_set_reg_same in Step by reflexivity.
    rewrite wrap_small in Step by
      (pose proof (cold_object_range _ _ _ _ _ Cold); change (size_modulus S64) with (2^64)%Z; lia).
    injection Step as <- <-. forward_at 21. now constructor.
  - change ((if accessible S64 (get_reg S64 RSP (restore_rbx t0)) t0
      then Some (Stop (Returned (stack_word (restore_rbx t0))), slow_return base t0)
      else None) = Some (act,t)) in Step.
    destruct (accessible S64 (get_reg S64 RSP (restore_rbx t0)) t0) eqn:Map; [|discriminate].
    injection Step as <- <-. exists t0. auto.
Qed.
End Step.

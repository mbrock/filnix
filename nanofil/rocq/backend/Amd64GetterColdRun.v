(** We run the compiled range fixture with both
    cache words empty. We supply two small runtime
    models to exercise both outcomes of the first
    helper. One model publishes the cache and the
    other leaves initialization to an enclosing
    call.

    These are examples of helper behavior. They
    do not verify the runtime's implementation of
    initialization, its locking or its callbacks. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditLines Amd64AuditRegisters
  Amd64FipPush Amd64FipCheck Amd64FipModel Amd64FipRun Amd64GetterLayout
  Amd64GetterCache Amd64GetterCold Amd64GetterColdPath Amd64GetterColdVisit
  Amd64GetterColdABI Amd64GetterExamples Amd64GetterCaller.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## External helpers

    We test that the register arguments name the
    expected thread, origin, cache and object. The
    helper that publishes the pointer also checks
    that the cache lies above both saved words. *)

Definition begin_arguments_ok v :=
  (get_reg S64 RDI v =? 6144) && (get_reg S64 RSI v =? 16448) &&
  (get_reg S64 RDX v =? 12288) && (get_reg S64 RCX v =? 8176).

Definition publish_words v :=
  set_bytes (write_at S64 (write_at S64 (bytes v) 12288 8192) 12296 8192) v.

Definition cold_runtime (publish : bool) :=
  mkLinkage range_symbol
    (fun name v =>
       if String.eqb name begin_name && begin_arguments_ok v then
         Some (set_reg S64 RAX (if publish then 1 else 0) v)
       else if String.eqb name end_name && (get_reg S64 RDI v =? 6144) &&
               (get_reg S64 RSP v + 16 <=? 12288)
            then Some (publish_words v) else None) no_stops.

Lemma cold_model_frame publish name v t :
  call_helper (cold_runtime publish) name v = Some t -> helper_frame v t.
Proof.
  cbn [call_helper cold_runtime]. destruct (_ && _) eqn:First.
  - intro Done. injection Done as <-. constructor.
    + intros r Other. rewrite get_set_reg_other; [reflexivity|].
      intros ->. apply Other. now left.
    + intros. reflexivity.
  - clear First. destruct (_ && _) eqn:End; [|discriminate].
    apply andb_true_iff in End as [_ Bound]. apply Z.leb_le in Bound.
    intro Done. injection Done as <-. constructor.
    + intros r Saved. reflexivity.
    + intros x Span. unfold publish_words. cbn [bytes set_bytes]. unfold write_at.
      rewrite write_bytes_outside by (left; lia). apply write_bytes_outside. left. lia.
Qed.

Lemma cold_model_helpers publish gp base s :
  init_helpers (cold_runtime publish) gp base s.
Proof.
  split.
  - intros h t Step. exact (cold_model_frame _ _ _ _ Step).
  - intros t h u First Test Step. exact (cold_model_frame _ _ _ _ Step).
Qed.

(** ## The getter alone

    We place the return address at 4104 and
    enter the getter directly. The successful
    execution must restore the saved RBX word,
    leave the caller's stack at 4112 and return
    the two linked pointers. *)

Definition empty_caller :=
  set_reg S64 RSI 16448 (range_machine 0 37 0 0).

Lemma cold_entry : local_entry (range_file 2) range_global 16.
Proof.
  constructor; try (vm_compute; reflexivity).
  apply instructions_at_spec. vm_compute. reflexivity.
Qed.

Lemma initially_cold publish :
  cold_cache range_global (cold_runtime publish) 12288 8192 empty_caller.
Proof. constructor; try reflexivity; change (size_modulus S64) with (2^64); lia. Qed.

Definition enter_getter publish :=
  run_file 80 (range_file 2) (cold_runtime publish) range_link (fun _ => false) 1
    (local_getter range_global) empty_caller.

Definition cold_answer publish :=
  option_map (fun result =>
    let t := snd result in
    (fst result, get_reg S64 RAX t, get_reg S64 RDX t, get_reg S64 RBX t,
     get_reg S64 RSP t, read_at S64 (bytes t) 12288, read_at S64 (bytes t) 12296))
    (enter_getter publish).

Example both_exits :
  cold_answer false = Some (20480,8192,8192,17,4112,0,0) /\
  cold_answer true = Some (20480,8192,8192,17,4112,8192,8192).
Proof. vm_compute. now split. Qed.

(** ## The compiled caller

    The caller executes its original prologue and
    invokes the getter with the prescribed origin.
    At offset zero the load succeeds in both cases.
    Publication determines only how a later getter
    call will proceed. *)

Definition cold_run publish :=
  run_file 100 (range_file 2) (cold_runtime publish) range_link (fun _ => false) 2
    (entry narrow) (range_machine 0 37 0 0).

Definition cold_observed publish :=
  option_map (fun result =>
    (fst result, get_reg S64 RDX (snd result), get_reg S64 RBX (snd result),
     get_reg S64 RSP (snd result), range_warm (cold_runtime publish) (snd result)))
    (cold_run publish).

Example cold_observations publish :
  cold_observed publish = Some (20480,123,17,4112,publish).
Proof. destruct publish; vm_compute; reflexivity. Qed.

Local Opaque range_file.

Theorem cold_loads_payload publish :
  exists t, execution (range_file 2) (cold_runtime publish) range_link 2
                      (entry narrow) (range_machine 0 37 0 0) 20480 t /\
    get_reg S64 RDX t = 123 /\ get_reg S64 RBX t = 17 /\
    get_reg S64 RSP t = 4112 /\ range_warm (cold_runtime publish) t = publish.
Proof.
  pose proof (cold_observations publish) as Result.
  unfold cold_observed, cold_run in Result.
  destruct (run_file _ _ _ _ _ _ _ _) as [[target t]|] eqn:Run; [|discriminate].
  injection Result as -> Value Saved Stack Warm.
  exists t. split; [exact (run_file_sound _ _ _ _ _ _ _ _ _ _ Run)|]. auto.
Qed.

Theorem cold_invocation publish :
  exists t, execution (range_file 2) (cold_runtime publish) range_link 1
                      (local_getter range_global) empty_caller 20480 t /\
    Amd64AuditTransfer.kept_regs empty_caller t (RSP :: caller_saved) /\
    get_reg S64 RAX t = 8192 /\ get_reg S64 RDX t = 8192.
Proof.
  assert (SomeResult : option_map fst (enter_getter publish) = Some 20480).
  { destruct publish; vm_compute; reflexivity. }
  unfold enter_getter in SomeResult.
  destruct (run_file _ _ _ _ _ _ _ _) as [[target t]|] eqn:Run; [|discriminate].
  injection SomeResult as ->.
  pose proof (run_file_sound _ _ _ _ _ _ _ _ _ _ Run) as Done.
  destruct (cold_abi _ _ _ _ _ _ _ _ _ _ _ cold_entry (initially_cold publish)
    ltac:(vm_compute; discriminate) (cold_model_helpers _ _ _ _) Done)
    as (_ & _ & Saved & Pair).
  exists t. exact (conj Done (conj Saved Pair)).
Qed.

(** Which argument permits an access inside a nested
    procedure? We start at a typed entry in the emitted
    file and follow the actual calls and returns. Each
    payload operand must have permission from a pointer
    parameter of that original function.

    The theorem covers the verified model of direct calls.
    The input [[capability]] layout and the poll contract
    remain assumptions about the caller and the runtime.
    We make no assumption about the incoming addresses. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit
  Amd64AuditRun Amd64AuditInterface Amd64AuditSafety
  Amd64FipStack Amd64FipCheck Amd64FipModel Amd64FipProfiles
  Amd64FipPositions Amd64FipNested Amd64FipProtection Amd64FipChecked.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Returning to the original argument list

    A direct call has a separate rule for its push and
    continuation. Every other visited instruction has an
    opcode. For each operand we use the effective address
    and width of that opcode in the current machine. *)

Definition argument_attempt sy f p area rt h w l v :=
  exists op, audit_decode l = Some op /\
    (forall addr n need, touches op = Operand addr n need ->
      let x := effective_address addr v in
      0 < n /\ 0 <= x /\ x + n <= size_modulus S64 /\
      (area_of addr = Payload ->
        granted_by_argument sy f (profile_bounds p) w x n need (alignment_of op)) /\
      (all_mapped (Z.to_nat n) (mapped v) x = false -> procedure_step rt h l v = None)) /\
    forall act t, procedure_step rt h l v = Some (act,t) ->
      instruction_effect v t op /\ intact_frame area (profile_bounds p) w t.

Lemma profile_argument_attempt sy f area file rt link p w inside u pc v name suffix args h :
  function_interface sy f = Some (inputs p) ->
  protected_visit area file rt link p w inside u pc v ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  argument_attempt sy f p area rt h w (Ins name suffix args) v.
Proof.
  intros Spec Safe At Ordinary.
  destruct (active_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ h Safe At Ordinary)
    as (b & _ & Pass & op & stack & Decode & _ & OperandSafe & After).
  exists op. split; [exact Decode|]. split.
  - intros addr n need Touch x.
    destruct (OperandSafe _ _ _ Touch) as (_ & Positive & Low & High & Grant & Fault).
    split; [exact Positive|]. split; [exact Low|]. split; [exact High|]. split; [|exact Fault].
    intros Kind. exact (argument_permission _ _ _ _ _ _ _ _ Spec
      (forwarded_payload _ _ _ _ _ _ _ _ Pass (Grant Kind))).
  - intros act t Step. split; [exact (proj1 (After _ _ Step))|].
    exact (protected_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Safe At Ordinary Step).
Qed.

(** ## The compiler theorem

    We quantify over every function of the compiler's final
    IR. The checker proves the return contract for every
    completed execution. We can also stop at any reached
    instruction, even when execution never returns. *)

Definition safe_profile sy f limit file p :=
  forall area height rt link w,
  stride area = limit ->
  rooted_stack area (profile_bounds p) height w -> stack_poll area w rt ->
  (forall target t, execution (image file) rt link height (profile_name p) (initial w) target t ->
     profile_result area p w target t) /\
  forall inside u pc v,
    reached (image file) rt link height (profile_name p) (initial w) inside u pc v ->
    protected_visit area file rt link p w inside u pc v /\
    forall name suffix args h, nth_error (body_lines file) pc = Some (Ins name suffix args) ->
      direct_target (Ins name suffix args) = None ->
      argument_attempt sy f p area rt h w (Ins name suffix args) v.

Theorem rooted_memory_safety optimized rounds limit mode source md outputs file :
  rooted_compile optimized rounds limit mode source = Some (md,outputs,file) ->
  forall f, In (IFunc f) md ->
  exists p, function_interface (module_symbols md) f = Some (inputs p) /\
    select_profile file (profile_name p) = Some p /\
    safe_profile (module_symbols md) f limit file p.
Proof.
  intros Success f Member.
  destruct (rooted_compile_sound _ _ _ _ _ _ _ _ Success) as (_ & _ & _ & Program).
  destruct (profile_function _ _ _ _ Program _ Member) as (p & Spec & _ & _ & Found & Valid).
  exists p. split; [exact Spec|]. split; [exact Found|].
  intros area height rt link w Limit Layout Poll.
  destruct (Valid _ _ rt link _ Limit Layout Poll) as [Returns Visits].
  split; [exact Returns|]. intros inside u pc v Seen.
  pose proof (Visits _ _ _ _ Seen) as Position.
  split; [exact Position|]. intros name suffix args h At Ordinary.
  exact (profile_argument_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h Spec Position At Ordinary).
Qed.

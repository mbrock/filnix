(** We take an arbitrary machine state at function entry.
    If the machine executes a guarded memory instruction,
    we recover what it checked about the address on that
    visit. The function can still be running.

    The [[lower]] word and the header supply the bounds.
    This result describes the comparisons against those
    bytes. Identifying them with an authentic [[capability]]
    needs the separate relation to the IR heap. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Access Amd64ReusedCheck
  Amd64Guarded Amd64Procedure Amd64ProcedureFlow Amd64ProcedureLoop
  Amd64LoopTrace Amd64LoopGuard Amd64LoopOperand Amd64LoopOperandStep
  Amd64LoopAccess Amd64NativePolicy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Entry to the raw access

    We trace back from the first instruction to the start of
    the guard. We recover the tests for the precise operand
    even when the guard checked a wider range. *)

Definition operand_tests s side x need :=
  let size := Validate.access_size_align x in
  native_policy s side (fst size) need (snd size).

Theorem native_visit rt hs entry pre cx side size rights al rest s tr k out x need :
  let prefix := guard_lines cx side size rights al in
  let start := guard_start k prefix in
  let u := at_event s tr start in
  let v := at_event s tr k in
  supported_check size al -> covers_operand x need size rights al ->
  loop_trace rt hs entry (pre ++ prefix ++ rest) s tr ->
  nth_error tr k = Some (Z.of_nat (List.length pre + List.length prefix),out) ->
  List.length prefix <= k /\
  (exists first, nth_error tr start = Some (Z.of_nat (List.length pre),first)) /\
  check_keeps u v /\ native_policy u side size rights al /\ operand_tests v side x need.
Proof.
  intros prefix start u v Span Covers Run Seen.
  destruct (visit_guard rt hs entry pre prefix rest s tr k out
    (guard_instructions _ _ _ _ _) (shared_guard _ _ _ _ _) Run Seen)
    as (Length & First & Fall).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Fall)
    as (_ & Keep & Before & After).
  split; [exact Length|]. split; [exact First|]. split; [exact Keep|].
  split; [exact Before|]. eapply native_policy_covers; eassumption.
Qed.

(** ## The executed memory operand

    Integer instructions can move the address to another
    register while loading the values they need. The effective
    address of the decoded operation is the value in [%rax]
    when the guard passed. We also know that every byte
    transferred by the operation was mapped. *)

Definition native_transfer code pc rt h u out a z :=
  exists op suffix args addr action,
    nth_error code pc = Some (Ins op suffix args) /\
    decoded_payload (Ins op suffix args) = Some (z,addr) /\
    procedure_step rt h (Ins op suffix args) u = Some (action,out) /\
    accessible z (effective_address addr u) u = true /\
    effective_address addr u = a.

Theorem native_operand rt hs entry code s tr rc b index ac z pre post n out
    side size rights al x need :
  let prefix := guard_lines (rc_cx rc) side size rights al in
  let body := rraw_access rc b index ac in
  let first := List.length pre + List.length prefix in
  let pc := first + payload_offset rc ac in
  let k := operand_tick n rc ac in
  let start := guard_start k prefix in
  let u := at_event s tr start in
  let v := at_event s tr k in
  supported_check size al -> covers_operand x need size rights al ->
  integer_payload ac = Some z -> integer_kind ac = Some (x,need) ->
  code = pre ++ prefix ++ body ++ post ->
  loop_trace rt hs entry code s tr ->
  nth_error tr n = Some (Z.of_nat pc,out) ->
  n = start + List.length prefix + payload_offset rc ac /\
  check_keeps u v /\ native_policy u side size rights al /\
  native_policy v side (Z.of_nat (size_bytes z)) need (snd (Validate.access_size_align x)) /\
  native_transfer code pc rt (hs n pc) (at_event s tr n) out (get_reg S64 RAX v) z.
Proof.
  intros prefix body first pc k start u v Span Covers Width Kind Code Run Event.
  assert (Cut : code = (pre ++ prefix) ++ body ++ post) by now rewrite <- app_assoc.
  assert (At : nth_error tr n = Some
      (Z.of_nat (List.length (pre ++ prefix) + payload_offset rc ac),out))
    by (rewrite List.length_app; exact Event).
  destruct (payload_event rt hs entry code s tr rc b index ac z (pre ++ prefix) post n out
    Width Cut Run At)
    as (Count & (r & First) & Address & (op & suffix & args & action & Line & Decoded & Step)).
  rewrite List.length_app in First, Line, Step. rewrite Code in Run.
  destruct (native_visit rt hs entry pre (rc_cx rc) side size rights al (body ++ post)
    s tr k r x need Span Covers Run First) as (Length & _ & Keep & Before & After).
  split.
  - unfold start, guard_start, k, operand_tick in *. fold prefix in Length. lia.
  - split; [exact Keep|]. split; [exact Before|]. split.
    + rewrite <- (payload_width _ _ _ _ Kind Width). exact After.
    + exists op,suffix,args,(mkAddress (payload_register ac) 0),action.
      split; [exact Line|]. split; [exact Decoded|]. split; [exact Step|].
      split; [eapply decoded_payload_accessible; eassumption|exact Address].
Qed.

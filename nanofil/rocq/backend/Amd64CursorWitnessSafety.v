(** We prove what the reader may infer from one line of
    the cursor report. Its IR indices identify an actual
    scalar operation. Its input and lower registers form
    a pointer argument. On every visit to the reported
    assembly line the operand has the stated address,
    width, rights and alignment. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditState Amd64AuditCheck Amd64AuditInterface Amd64AuditCompiler Amd64AuditReport
  Amd64Location Amd64LocationChoice Amd64CursorLocation Amd64CursorEvidence
  Amd64CursorVisit Amd64CursorFileVisit Amd64CursorReport Amd64CursorWitnesses
  Amd64CursorWitnessOrigin.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The claim at the machine instruction

    The incoming address can have arbitrary bits. Even
    when the displacement wraps, the permission test
    concerns exactly the operand the machine attempts.
    A missing page can still cause the access to fault. *)

Definition witness_attempt a code row :=
  let entry := witness_entry row in
  let pc := witness_pc row in
  let addr := mkAddress (witness_operand row) 0 in
  let root := witness_lower row in
  let width := witness_width row in
  let need := witness_need row in
  let al := witness_alignment row in
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall tick v, arrives rt hs entry code (initial w) tick pc v ->
    let p := effective_address addr v in
    p = raw_address (get_reg S64 (witness_input row) (initial w)) (witness_displacement row) /\
    access_res (objects w) p (authority w root) width need al = Some ok /\
    exists l z, nth_error code pc = Some l /\ width = Z.of_nat (size_bytes z) /\
      cursor_payload a w rt (hs tick pc) l v root z addr need al.

Lemma describe_attempt f a entry code item ordinal k e :
  source_of_evidence f ordinal k e ->
  exact_attempt a entry code e ->
  witness_attempt a code (witness_of item ordinal k entry e).
Proof.
  intros [_ Width] Exact w rt hs Layout Poll tick v Seen.
  destruct (Exact w rt hs Layout Poll tick v Seen) as (Address & [Grant _] & l & Line & Permit).
  rewrite <- cursor_origin_address in Address.
  split; [exact Address|]. split; [exact Grant|].
  exists l,(evidence_size e). exact (conj Line (conj Width Permit)).
Qed.

Definition witness_certified md outputs row :=
  exists f spec e,
    nth_error md (witness_item row) = Some (IFunc f) /\
    function_interface (module_symbols md) f = Some spec /\
    symbol spec = witness_entry row /\
    row = witness_of (witness_item row) (witness_block row) (witness_instruction row)
      (witness_entry row) e /\
    source_of_evidence f (witness_block row) (witness_instruction row) e /\
    declared_input md f e /\
    witness_attempt (bounds spec) (output_lines outputs) row.

(** ## Every row of a successful report

    The list contains only entries that used the second
    checker. The second pass can omit sites. We prove
    the claim for every site that it prints. *)

Theorem reported_witness_sound rounds mode source result md outputs sites row :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  cursor_report_with_sites rounds mode source result = (AcceptedAssembly md outputs,sites) ->
  In row (report_witnesses rounds md outputs sites) ->
  In (witness_item row) sites /\ witness_certified md outputs row.
Proof.
  intros Build Report Member.
  destruct (report_witness_at _ _ _ _ _ Member) as (Used & a & e & At & Eq).
  destruct (file_visit_source _ _ _ _ _ _ _ _ _ At)
    as (f & spec & Fn & Interface & Bounds & Entry & Source & Input).
  pose proof (reported_visit _ _ _ _ _ _ _ _ _ _ _ _ _ Build Report At) as Attempt.
  split; [exact Used|]. exists f,spec,e.
  split; [exact Fn|]. split; [exact Interface|]. split; [exact Entry|].
  split; [exact Eq|]. split; [exact Source|]. split; [exact Input|].
  rewrite Bounds. rewrite Eq at 1.
  exact (describe_attempt _ _ _ _ _ _ _ _ Source Attempt).
Qed.

Corollary accepted_witnesses rounds mode source md outputs sites :
  (compile_cursor_report_with_sites rounds mode source = (AcceptedAssembly md outputs,sites) \/
   cc_cursor_report_with_sites rounds mode source = (AcceptedAssembly md outputs,sites)) ->
  Forall (witness_certified md outputs) (report_witnesses rounds md outputs sites).
Proof.
  intro Success. rewrite Forall_forall. intros row Member.
  destruct Success as [Ordinary|Optimized].
  - exact (proj2 (reported_witness_sound rounds mode source _ _ _ _ _
      (or_introl eq_refl) Ordinary Member)).
  - exact (proj2 (reported_witness_sound rounds mode source _ _ _ _ _
      (or_intror eq_refl) Optimized Member)).
Qed.

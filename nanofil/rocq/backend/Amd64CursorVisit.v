(** We prove the address of the exact operand that a
    cursor describes. A successful lookup fixes the
    incoming address and [[capability]] registers, the
    displacement and the position in the procedure.
    The theorem covers every visit, even a fault. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64NativeReuseSetup Amd64NativeReuse Amd64AuditWorld Amd64AuditCheck
  Amd64AuditInterface Amd64AuditSafety Amd64Location Amd64LocationChoice Amd64LocationAgreement
  Amd64CursorPermission Amd64CursorTransfer Amd64CursorLocation Amd64ReusePosition
  Amd64CursorRules Amd64CursorSuggest Amd64CursorAudit Amd64CursorEvidence.
From Backend Require Emit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address at each visit

    The incoming row must justify the proposed parameter
    and the ranges that the validator used. We apply
    the existing operand proof with that row and the
    actual allocation. *)

Definition exact_attempt a entry code e :=
  let h := evidence_hint e in
  let pc := evidence_pc e in
  let x := evidence_type e in
  let need := evidence_need e in
  let addr := mkAddress (evidence_register e) 0 in
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall tick v, arrives rt hs entry code (initial w) tick pc v ->
    let p := effective_address addr v in
    p = raw_address (proposed_address w h) (evidence_offset e) /\
    cursor_grant (objects w) (proposed_pointer w h) (root_id w (hint_root (hint_words h))) p x need /\
    exists l, nth_error code pc = Some l /\
      cursor_payload a w rt (hs tick pc) l v (hint_root (hint_words h))
        (evidence_size e) addr need (snd (access_size_align x)).

Lemma resolve_cursor_sound sy md f pl rc table ordinal k code e :
  let spec := from_plan pl (rc_cx rc) in
  valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> cursor_emitter sy f pl = Some (ReuseAllocated rc) ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  location_table (bounds spec) code (symbol spec) table ->
  resolve_cursor sy md f pl rc table ordinal k = Some e ->
  exact_attempt (bounds spec) (symbol spec) code e.
Proof.
  intros spec Valid Fn Lower Context Emit Rows. unfold resolve_cursor.
  destruct (nth_error (fn_blocks f) ordinal) as [b|] eqn:Block; [|discriminate].
  destruct (skipn _ _) as [|raw tail] eqn:Here; [discriminate|].
  destruct (pending_check _ _) eqn:Pending; [discriminate|].
  destruct (from_cursor _ _ _ _ _ _ _ _) as [r|] eqn:Rule; [|discriminate].
  destruct (nth_error table (rule_pc r)) as [[row|]|] eqn:Row; try discriminate.
  destruct (test_rule _ _ _ _ _) as [h|] eqn:Test; [|discriminate].
  intro Found. destruct (scalar_evidence_ok _ _ _ _ _ Found)
    as (q & x & off & need & ac & z & Raw & Access & Size & ->).
  destruct (rule_origin _ _ _ _ _ _ _ _ _ Rule) as (Witness & Pointer & Location).
  rewrite <- (checked_rule_name _ _ _ _ _ _ Test) in Pointer.
  destruct (test_at_position _ _ _ _ _ _ _ _ Row Test) as [Hint Claims].
  exact (checked_cursor_scalar sy md f pl code ordinal b k raw tail q x off need
    (rule_fact r) (rule_extra r) h rc ac (rule_pc r) z table
    Valid Fn Block Here Pending Raw Witness Lower Emit Pointer Context
    Location Access Size Rows Hint Claims).
Qed.

(** ## Inferring and inspecting a site

    We compute one table for the whole procedure. We
    use the very same table for both the control flow
    check and the lookup at the requested site. *)

Definition visit_at rounds md f code ordinal k :=
  let sy := module_symbols md in
  match lower_function sy f with
  | Some pl =>
      match pl_return pl, cursor_emitter sy f pl with
      | Plan.Registers,Some (ReuseAllocated rc) =>
          let spec := from_plan pl (rc_cx rc) in
          let a := bounds spec in
          let entry := symbol spec in
          let cx := context spec in
          let rules := cursor_rules sy md f pl rc in
          let table := cursor_rows rounds sy md f pl rc a code entry cx in
          if cursor_check f pl rc rules a code entry cx table
          then option_map (fun e => (a,entry,e)) (resolve_cursor sy md f pl rc table ordinal k)
          else None
      | _,_ => None
      end
  | None => None
  end.

Theorem visit_at_sound rounds md f code ordinal k a entry e :
  valid md = Some true -> In (IFunc f) md ->
  item_code_allocated (module_symbols md) (IFunc f) = Some code ->
  visit_at rounds md f code ordinal k = Some (a,entry,e) ->
  exact_attempt a entry code e /\
  exists spec, function_interface (module_symbols md) f = Some spec /\
    bounds spec = a /\ symbol spec = entry /\
    safe_entry (module_symbols md) f spec code.
Proof.
  intros Valid Fn Emit. unfold visit_at. cbv zeta.
  set (sy := module_symbols md) in *.
  destruct (lower_function sy f) as [pl|] eqn:Lower; [|discriminate].
  destruct (pl_return pl) eqn:Return; [|discriminate].
  destruct (cursor_emitter sy f pl) as [[rc|cx]|] eqn:Context; try discriminate.
  cbv zeta. set (spec := from_plan pl (rc_cx rc)).
  destruct (cursor_check _ _ _ _ _ _ _ _ _) eqn:Checked; [|discriminate].
  destruct (resolve_cursor _ _ _ _ _ _ _ _) as [found|] eqn:Found; [|discriminate].
  intro Hit. injection Hit as <- <- <-.
  destruct (cursor_check_sound _ _ _ _ _ _ _ _ _ (cursor_rules_ok _ _ _ _ _) Checked)
    as [Rows ABI].
  split.
  - unfold item_code_allocated in Emit. rewrite Lower in Emit.
    exact (resolve_cursor_sound _ _ _ _ _ _ _ _ _ _ Valid Fn Lower Context Emit Rows Found).
  - assert (Caller : function_interface sy f = Some spec).
    { unfold function_interface. rewrite Lower, Return.
      change (Amd64AuditOperand.selected_emitter sy f pl) with (cursor_emitter sy f pl).
      now rewrite Context. }
    exists spec. split; [exact Caller|]. split; [reflexivity|]. split; [reflexivity|].
    exact (entry_permissions _ _ _ _ Caller ABI).
Qed.

(** We connect a reported cursor to the raw instruction
    in the final IR. The source position uses zero-based
    indices for the function, block and instruction. The
    width of the machine operand agrees with the IR even
    when the destination register is wider than the read. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64NativeReuseSetup Amd64AuditInterface Amd64LocationChoice Amd64ReusePosition
  Amd64ScalarMove Amd64CursorTransfer Amd64CursorRules Amd64CursorSuggest
  Amd64CursorEvidence Amd64CursorVisit Amd64CursorFileVisit.
Import ListNotations.
Local Open Scope list_scope.

(** ## The type of the original operand

    We recover the instruction and its access type before
    fusing the access. The certificate checks the scalar
    operation that the emitter selected for that type. *)

Definition source_of_evidence f ordinal k e :=
  (exists b raw q,
    nth_error (fn_blocks f) ordinal = Some b /\
    nth_error (b_insts b) k = Some raw /\
    pending_check (b_insts b) k = None /\
    Validate.raw_access raw = Some (q,evidence_type e,evidence_offset e,evidence_need e)) /\
  fst (access_size_align (evidence_type e)) = Z.of_nat (size_bytes (evidence_size e)).

Lemma resolve_source sy md f pl rc table ordinal k e :
  resolve_cursor sy md f pl rc table ordinal k = Some e ->
  source_of_evidence f ordinal k e.
Proof.
  unfold resolve_cursor.
  destruct (nth_error (fn_blocks f) ordinal) as [b|] eqn:Block; [|discriminate].
  destruct (skipn _ _) as [|raw tail] eqn:Here; [discriminate|].
  destruct (pending_check _ _) eqn:Pending; [discriminate|].
  destruct (from_cursor _ _ _ _ _ _ _ _) as [r|]; [|discriminate].
  destruct (nth_error table (rule_pc r)) as [[row|]|]; try discriminate.
  destruct (test_rule _ _ _ _ _) as [h|]; [|discriminate].
  intro Found. destruct (scalar_evidence_ok _ _ _ _ _ Found)
    as (q & x & off & need & ac & z & Raw & Access & Size & ->).
  split.
  - exists b,raw,q. split; [exact Block|]. split; [|exact (conj Pending Raw)].
    rewrite <- Nat.add_0_r at 1. rewrite <- nth_error_skipn, Here. reflexivity.
  - exact (scalar_width _ _ _ _ (scalar_selected _ _ _ _ _ _ _ _ _ Access Raw Size) Size).
Qed.

(** ## Identifying the procedure interface

    The incoming registers and stack layout come from
    the compiler plan for this function in this module.
    Translating the line number to the whole file leaves
    the source instruction and its type unchanged. *)

Definition declared_input md f e :=
  exists pl, lower_function (module_symbols md) f = Some pl /\
    argument_pair f pl (evidence_hint e).

Lemma resolve_input md f pl rc table ordinal k e :
  let sy := module_symbols md in
  lower_function sy f = Some pl ->
  resolve_cursor sy md f pl rc table ordinal k = Some e ->
  declared_input md f e.
Proof.
  intros sy Lower. unfold resolve_cursor.
  destruct (nth_error (fn_blocks f) ordinal) as [b|]; [|discriminate].
  destruct (skipn _ _) as [|raw tail]; [discriminate|].
  destruct (pending_check _ _); [discriminate|].
  destruct (from_cursor _ _ _ _ _ _ _ _) as [r|]; [|discriminate].
  destruct (nth_error table (rule_pc r)) as [[row|]|]; try discriminate.
  destruct (test_rule _ _ _ _ _) as [h|] eqn:Test; [|discriminate].
  intro Found. destruct (scalar_evidence_ok _ _ _ _ _ Found)
    as (q & x & off & need & ac & z & _ & _ & _ & ->).
  pose proof (proj1 (test_rule_ok _ _ _ _ _ _ Test)) as Hint.
  exists pl. exact (conj Lower (proj1 (hint_checks _ _ _ _ _ _ _ Lower Hint))).
Qed.

Theorem visit_source rounds md f code ordinal k a entry e :
  visit_at rounds md f code ordinal k = Some (a,entry,e) ->
  source_of_evidence f ordinal k e /\ declared_input md f e /\
  exists spec, function_interface (module_symbols md) f = Some spec /\
    bounds spec = a /\ symbol spec = entry.
Proof.
  unfold visit_at. cbv zeta.
  set (sy := module_symbols md).
  destruct (lower_function sy f) as [pl|] eqn:Lower; [|discriminate].
  destruct (pl_return pl) eqn:Return; [|discriminate].
  destruct (cursor_emitter sy f pl) as [[rc|cx]|] eqn:Context; try discriminate.
  cbv zeta. destruct (Amd64CursorAudit.cursor_check _ _ _ _ _ _ _ _ _); [|discriminate].
  destruct (resolve_cursor _ _ _ _ _ _ _ _) as [found|] eqn:Found; [|discriminate].
  intro Hit. injection Hit as <- <- <-.
  split; [exact (resolve_source _ _ _ _ _ _ _ _ _ Found)|].
  split; [exact (resolve_input _ _ _ _ _ _ _ _ Lower Found)|].
  exists (from_plan pl (rc_cx rc)). split; [|now split].
  unfold function_interface. rewrite Lower, Return.
  change (Amd64AuditOperand.selected_emitter sy f pl) with (cursor_emitter sy f pl).
  now rewrite Context.
Qed.

Theorem file_visit_source rounds md outputs item ordinal k a entry e :
  file_visit rounds md outputs item ordinal k = Some (a,entry,e) ->
  exists f spec, nth_error md item = Some (IFunc f) /\
    function_interface (module_symbols md) f = Some spec /\
    bounds spec = a /\ symbol spec = entry /\
    source_of_evidence f ordinal k e /\ declared_input md f e.
Proof.
  unfold file_visit.
  destruct (nth_error md item) as [it|] eqn:Here; [|discriminate].
  destruct it as [f| | |]; try discriminate.
  destruct (nth_error outputs item) as [[|code [|extra rest]]|]; try discriminate.
  destruct (visit_at _ _ _ _ _ _) as [[[bound root] proof]|] eqn:Look; [|discriminate].
  intro Found. injection Found as <- <- <-.
  destruct (visit_source _ _ _ _ _ _ _ _ _ Look) as (Source & Input & spec & Caller & Bounds & Entry).
  exists f,spec. exact (conj eq_refl (conj Caller (conj Bounds (conj Entry (conj Source Input))))).
Qed.

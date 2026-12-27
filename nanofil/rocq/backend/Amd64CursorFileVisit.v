(** We look up an access by its final IR item, block and
    instruction indices. The result gives a line in the
    entire assembly output and an address derived from a
    particular pointer argument. The number of earlier
    functions has no effect on that address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  Amd64NativeGuarantee Amd64CompiledMemory Amd64Procedure Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditCheck Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditModule Amd64AuditPiece Amd64AuditReport Amd64CursorReport
  Amd64CursorEvidence Amd64CursorVisit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Translating the line number

    The procedure starts after all the lines of the
    earlier items. The control proof for the complete
    file supplies a visit to the same instruction in
    the isolated procedure. *)

Definition in_file (before : list line) e :=
  CursorEvidence (List.length before + evidence_pc e)
    (evidence_hint e) (evidence_register e) (evidence_type e)
    (evidence_offset e) (evidence_need e) (evidence_size e).

Lemma attempt_in_file before code after a entry e :
  piece_confined before code after entry ->
  exact_attempt a entry code e ->
  exact_attempt a entry (before ++ code ++ after) (in_file before e).
Proof.
  intros Confined Local w rt hs Layout Poll tick v Visit.
  destruct (Confined _ _ _ _ _ _ Visit) as (off & At & Inside & Seen).
  cbn [in_file evidence_pc] in At.
  apply Nat.add_cancel_l in At. subst off.
  destruct (Local w rt _ Layout Poll tick v Seen) as (Address & Grant & l & Line & Permit).
  split; [exact Address|]. split; [exact Grant|].
  exists l. split; [|exact Permit].
  cbn [in_file evidence_pc]. now rewrite piece_line by exact Inside.
Qed.

Definition file_visit rounds md outputs item ordinal k :=
  match nth_error md item, nth_error outputs item with
  | Some (IFunc f),Some [code] =>
      option_map (fun '(a,entry,e) => (a,entry,in_file (lines_before outputs item) e))
        (visit_at rounds md f code ordinal k)
  | _,_ => None
  end.

(** ## The compiler supplies the piece

    Acceptance supplies a validated module, an assembly
    piece at each function index and a control proof
    for that piece. The lookup can therefore use the
    actual emitted code without a separate assumption
    about the result of allocation. *)

Theorem file_visit_sound rounds md outputs item ordinal k a entry e :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some outputs ->
  module_entries md outputs ->
  file_visit rounds md outputs item ordinal k = Some (a,entry,e) ->
  exact_attempt a entry (output_lines outputs) e.
Proof.
  intros Valid Forced Entries. unfold file_visit.
  destruct (nth_error md item) as [it|] eqn:Here; [|discriminate].
  destruct it as [f| | |]; try discriminate.
  destruct (nth_error outputs item) as [[|code [|extra rest]]|] eqn:Part; try discriminate.
  destruct (visit_at _ _ _ _ _ _) as [[[bound root] proof]|] eqn:Look; [|discriminate].
  intro Found. injection Found as <- <- <-.
  destruct (Entries _ _ Here) as (spec & actual & Caller & Piece & Confined & _).
  rewrite Part in Piece. injection Piece as <-.
  destruct (emitted_function_piece _ _ _ _ Forced Here) as (pl & lines & Lower & Emit & At).
  rewrite Part in At. injection At as <-.
  assert (Built : item_code_allocated (module_symbols md) (IFunc f) = Some code).
  { unfold item_code_allocated. now rewrite Lower. }
  destruct (visit_at_sound _ _ _ _ _ _ _ _ _ Valid (nth_error_In _ _ Here) Built Look)
    as (Attempt & given & Spec & _ & Entry & _).
  rewrite Caller in Spec. injection Spec as <-. subst root.
  rewrite (output_slice _ _ _ Part). exact (attempt_in_file _ _ _ _ _ _ Confined Attempt).
Qed.

Theorem reported_visit rounds mode source result md outputs sites item ordinal k a entry e :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  cursor_report_with_sites rounds mode source result = (AcceptedAssembly md outputs,sites) ->
  file_visit rounds md outputs item ordinal k = Some (a,entry,e) ->
  exact_attempt a entry (output_lines outputs) e.
Proof.
  intros Build Report Found.
  destruct (accepted_cursor_report _ _ _ _ _ _ _ Build Report)
    as (_ & _ & Forced & Program & Entries & _).
  pose proof (validated_output _ _ (access_proofs _ _ (memory_proofs _ _ Program))) as Valid.
  exact (file_visit_sound _ _ _ _ _ _ _ _ _ Valid Forced Entries Found).
Qed.

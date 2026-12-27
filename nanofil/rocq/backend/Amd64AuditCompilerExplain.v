(** We explain a refusal by the compiler with native
    auditing enabled. The report names the first failing
    module item when possible. For a rejected instruction
    it gives the current assembly and the corresponding
    source position in the final IR.

    The explanation follows the compiler through emission,
    label checks, validation of the calling convention and
    memory accesses, and the x87 stack analysis. We prove
    that it reports no issue exactly when that compiler
    accepts the input. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Text Asm Plan Abi Layout Emit Regs Checks Compile Amd64Compiled
  Amd64Labels Amd64AuditInterface Amd64AuditCompiler Amd64AuditDiagnostic
  Amd64AuditExplain Amd64AuditProcedureExplain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The first rejected function

    The procedure checker can fail before it visits any
    instruction. Only a line diagnostic calls for a reverse
    lookup in the source map. *)

Inductive compiler_issue :=
| CompilerRefused (why : string)
| CompilerOutside (why : string)
| EmissionFailed
| MissingFinalModule
| RepeatedSymbol
| UnfinishedInstruction
| MissingPiece (item : nat)
| MissingInterface (item : nat) (function_name : string)
| UnexpectedPiece (item : nat) (function_name : string)
| RejectedProcedure (item : nat) (entry : string) (issue : procedure_issue)
    (source : option diagnostic_context).

Definition procedure_detail md item code issue :=
  match issue with
  | AbiFailure (RejectedLine pc _) _ | DepthFailure (RejectedLine pc _) _ =>
      Some (diagnostic_at md item code pc)
  | _ => None
  end.

Definition diagnose_piece rounds md sy item it piece :=
  match it with
  | IFunc f =>
      match function_interface sy f, piece with
      | Some spec,[code] =>
          match diagnose_procedure rounds spec code with
          | None => None
          | Some issue =>
              Some (RejectedProcedure item (symbol spec) issue
                (procedure_detail md item code issue))
          end
      | None,_ => Some (MissingInterface item (name_text (fn_name f)))
      | _,_ => Some (UnexpectedPiece item (name_text (fn_name f)))
      end
  | _ => None
  end.

Fixpoint diagnose_functions rounds md sy item items outputs :=
  match items,outputs with
  | [],_ => None
  | _::_,[] => Some (MissingPiece item)
  | it::tail,piece::rest =>
      match diagnose_piece rounds md sy item it piece with
      | Some issue => Some issue
      | None => diagnose_functions rounds md sy (S item) tail rest
      end
  end.

Definition explain_output rounds md outputs :=
  let lines := output_lines outputs in
  if unique_labels lines then
    if existsb is_todo lines then Some UnfinishedInstruction
    else diagnose_functions rounds md (module_symbols md) 0 md outputs
  else Some RepeatedSymbol.

Lemma diagnose_piece_spec rounds md sy item it piece :
  diagnose_piece rounds md sy item it piece = None <-> check_piece rounds sy it piece = true.
Proof.
  destruct it as [f| | | ]; try (split; reflexivity).
  unfold diagnose_piece, check_piece.
  destruct (function_interface sy f) as [spec|] eqn:Interface, piece as [|code [|other rest]];
    try (split; discriminate).
  rewrite <- diagnose_procedure_spec. destruct (diagnose_procedure _ _ _); split; congruence.
Qed.

Lemma diagnose_functions_spec rounds md sy item items outputs :
  diagnose_functions rounds md sy item items outputs = None <->
  check_functions rounds sy items outputs = true.
Proof.
  revert outputs item. induction items as [|it tail IH]; intros [|piece rest] item;
    try solve [split; reflexivity|split; discriminate].
  cbn [diagnose_functions check_functions]. rewrite andb_true_iff.
  rewrite <- (diagnose_piece_spec _ md _ item), <- (IH rest (S item)).
  destruct (diagnose_piece _ _ _ _ _ _); intuition discriminate.
Qed.

Theorem explain_output_spec rounds md outputs :
  explain_output rounds md outputs = None <-> audit_output rounds md outputs = true.
Proof.
  unfold explain_output, audit_output. rewrite !andb_true_iff, negb_true_iff.
  rewrite <- (diagnose_functions_spec _ md _ 0).
  destruct (unique_labels _), (existsb _ _); intuition discriminate.
Qed.

(** ## Compiling with a diagnostic

    The two compiler entry points can refuse the source
    before producing any assembly pieces. We retain those
    explanations and distinguish them from failures in the
    final machine checks. *)

Definition explain_result rounds mode source (result : compiled) :=
  match result with
  | Refused why => Some (CompilerRefused why)
  | Outside why => Some (CompilerOutside why)
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | None,_ => Some EmissionFailed
      | Some _,None => Some MissingFinalModule
      | Some outputs,Some md => explain_output rounds md outputs
      end
  end.

Definition explain_compile rounds mode source :=
  explain_result rounds mode source (compile_allocated_checks mode source).

Definition explain_cc rounds mode source :=
  explain_result rounds mode source (cc_allocated_checks mode source).

Lemma explain_result_spec rounds mode source result :
  explain_result rounds mode source result = None <->
  exists md outputs, audited_result rounds mode source result = Some (md,outputs).
Proof.
  unfold explain_result, audited_result.
  destruct result as [| |ps]; try solve [split; [discriminate|intros (? & ? & Bad); discriminate]].
  destruct (force_pieces ps), (final_module mode source);
    try solve [split; [discriminate|intros (? & ? & Bad); discriminate]].
  rewrite explain_output_spec. destruct (audit_output _ _ _).
  - split; [intros; eexists; eexists|]; reflexivity.
  - split; [discriminate|intros (? & ? & Bad); discriminate].
Qed.

Theorem explain_compile_spec rounds mode source :
  explain_compile rounds mode source = None <->
  exists md outputs, compile_audited rounds mode source = Some (md,outputs).
Proof. apply explain_result_spec. Qed.

Theorem explain_cc_spec rounds mode source :
  explain_cc rounds mode source = None <->
  exists md outputs, cc_audited rounds mode source = Some (md,outputs).
Proof. apply explain_result_spec. Qed.

(** ## Identifying a rejected procedure

    The index in a procedure diagnostic selects both a
    function from the final IR and its actual assembly piece.
    Every preceding pair of items passed its piece check. *)

Local Lemma diagnose_piece_rejected rounds md sy base it piece item entry issue source :
  diagnose_piece rounds md sy base it piece = Some (RejectedProcedure item entry issue source) ->
  exists f spec code, item = base /\ it = IFunc f /\ piece = [code] /\
    function_interface sy f = Some spec /\ entry = symbol spec /\
    diagnose_procedure rounds spec code = Some issue /\
    source = procedure_detail md item code issue.
Proof.
  unfold diagnose_piece. destruct it as [f| | | ]; try discriminate.
  destruct (function_interface sy f) as [spec|] eqn:Interface, piece as [|code [|other rest]];
    try discriminate.
  destruct (diagnose_procedure _ _ _) as [cause|] eqn:Bad; [|discriminate].
  intro Found. injection Found as <- <- <- <-. exists f,spec,code.
  repeat split; assumption.
Qed.

Local Lemma first_procedure rounds md sy base items outputs item entry issue source :
  diagnose_functions rounds md sy base items outputs =
    Some (RejectedProcedure item entry issue source) ->
  exists k f spec code,
    item = base + k /\ nth_error items k = Some (IFunc f) /\
    nth_error outputs k = Some [code] /\ function_interface sy f = Some spec /\
    entry = symbol spec /\ diagnose_procedure rounds spec code = Some issue /\
    source = procedure_detail md item code issue /\
    forall j it piece, j < k -> nth_error items j = Some it -> nth_error outputs j = Some piece ->
      check_piece rounds sy it piece = true.
Proof.
  revert outputs base. induction items as [|it tail IH]; intros [|piece rest] base;
    try discriminate.
  cbn [diagnose_functions]. destruct (diagnose_piece _ _ _ _ _ _) as [problem|] eqn:Checked.
  - intro Found. rewrite Found in Checked.
    destruct (diagnose_piece_rejected _ _ _ _ _ _ _ _ _ _ Checked)
      as (f & spec & code & -> & -> & -> & Interface & -> & Failed & Detail).
    exists 0,f,spec,code. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Interface|]. split; [reflexivity|]. split; [exact Failed|].
    split; [exact Detail|]. intros. lia.
  - intro Found. destruct (IH _ _ Found) as
      (k & f & spec & code & Pos & Fn & Piece & Interface & Entry & Failed & Detail & Before).
    exists (S k),f,spec,code. split; [lia|]. split; [exact Fn|]. split; [exact Piece|].
    split; [exact Interface|]. split; [exact Entry|]. split; [exact Failed|].
    split; [exact Detail|]. intros [|j] earlier lines Lt At Output.
    + injection At as <-. injection Output as <-.
      exact (proj1 (diagnose_piece_spec _ _ _ _ _ _) Checked).
    + exact (Before j _ _ ltac:(lia) At Output).
Qed.

Theorem rejected_procedure rounds md outputs item entry issue source :
  let sy := module_symbols md in
  explain_output rounds md outputs = Some (RejectedProcedure item entry issue source) ->
  exists f spec code,
    nth_error md item = Some (IFunc f) /\ nth_error outputs item = Some [code] /\
    function_interface sy f = Some spec /\ entry = symbol spec /\
    diagnose_procedure rounds spec code = Some issue /\ check_procedure rounds spec code = false /\
    source = procedure_detail md item code issue /\
    forall j it piece, j < item -> nth_error md j = Some it -> nth_error outputs j = Some piece ->
      check_piece rounds sy it piece = true.
Proof.
  intros sy. unfold explain_output. destruct (unique_labels _); [|discriminate].
  destruct (existsb _ _); [discriminate|]. intro Found.
  destruct (first_procedure _ _ _ _ _ _ _ _ _ _ Found)
    as (k & f & spec & code & -> & Fn & Piece & Interface & Entry & Failed & Detail & Before).
  exists f,spec,code. split; [exact Fn|]. split; [exact Piece|].
  split; [exact Interface|]. split; [exact Entry|]. split; [exact Failed|]. split.
  - apply Bool.not_true_is_false. rewrite <- diagnose_procedure_spec, Failed. discriminate.
  - exact (conj Detail Before).
Qed.

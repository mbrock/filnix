(** We run a source test before emitting any code.
    Success gives the ordinary compiler's output
    and a proof about every fast entry in the file.
    Clients can also ask to run the table checker.
    We prove that doing so cannot change the result. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax Validate.
From Backend Require Import Asm Layout Regs Compile Amd64Compiled Amd64Labels
  Amd64AuditCompiler Amd64AuditCompilerExplain Amd64Prepare
  Amd64WordFile Amd64WordPipeline Amd64WordCoverage Amd64WordRecheck.
Import ListNotations.
Local Open Scope list_scope.

Inductive certification :=
| CertifiedWords (md : Syntax.module) (outputs : list (list (list line)))
| CompilerIssue (reason : compiler_issue)
| NotCovered (item : nat) (reason : obstacle)
| TableMismatch.

Definition source_certificate mode source :=
  match prepare_file mode source with
  | InvalidSource why => CompilerIssue (CompilerRefused why)
  | OutsideSource why => CompilerIssue (CompilerOutside why)
  | ReadySource md =>
      match first_obstacle md 0 with
      | Some (i,why) => NotCovered i why
      | None =>
          match force_pieces (module_code_allocated md) with
          | Some outputs => CertifiedWords md outputs
          | None => CompilerIssue EmissionFailed
          end
      end
  end.

(** ## The ordinary output

    A source test that passes suffices for emission.
    Conversely, every success describes the exact
    lines produced by the ordinary driver for the
    selected optimization mode. *)

Theorem source_certificate_iff mode source md :
  (exists outputs, source_certificate mode source = CertifiedWords md outputs) <->
  (exists ps, compile_allocated_checks mode source = Pieces ps) /\
    final_module mode source = Some md /\ word_file_test md = true.
Proof.
  unfold source_certificate. split.
  - intros [outputs Done]. destruct (prepare_file mode source) as [| |ir] eqn:Ready;
      try discriminate.
    destruct (first_obstacle _ _) as [[i why]|] eqn:Test; [discriminate|].
    destruct (force_pieces _); [|discriminate]. injection Done as -> _.
    apply prepared_iff in Ready. apply coverage_spec in Test. tauto.
  - intros (Made & Final & Test).
    pose proof (proj2 (prepared_iff mode source md) (conj Final Made)) as Ready.
    rewrite Ready, (proj2 (coverage_spec _ 0) Test).
    destruct (prepared_valid _ _ _ Ready)
      as (_ & Valid & _).
    destruct (word_file_safe _ Valid (proj1 (word_file_test_spec _) Test)) as (os & Built & _).
    rewrite Built. now exists os.
Qed.

Theorem certified_output_safe mode source md outputs :
  source_certificate mode source = CertifiedWords md outputs ->
  final_module mode source = Some md /\ valid md = Some true /\
  compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  word_file md /\ file_safety md outputs.
Proof.
  unfold source_certificate.
  destruct (prepare_file mode source) as [| |ir] eqn:Ready; try discriminate.
  destruct (first_obstacle _ _) as [[i why]|] eqn:Test; [discriminate|].
  destruct (force_pieces _) as [os|] eqn:Built; [|discriminate].
  intro Done. injection Done as -> ->.
  destruct (prepared_valid _ _ _ Ready) as (Final & Valid & Made).
  apply coverage_spec in Test. apply word_file_test_spec in Test.
  destruct (word_file_safe _ Valid Test) as (os & Other & Safe).
  rewrite Built in Other. injection Other as <-.
  exact (conj Final (conj Valid (conj Made (conj Built (conj Test Safe))))).
Qed.


(** ## Output for the command line

    The model resolves symbolic labels by looking
    for the first definition. The assembler also
    needs each symbol to have at most one definition.
    Before printing, we check this and reject any
    placeholder left in code or data. *)

Definition printable_words md outputs :=
  let code := output_lines outputs in
  if negb (unique_labels code) then CompilerIssue RepeatedSymbol
  else if existsb is_todo code then CompilerIssue UnfinishedInstruction
  else CertifiedWords md outputs.

Definition report_words again mode source :=
  match source_certificate mode source with
  | CertifiedWords md outputs =>
      if again && negb (recheck_file md outputs) then TableMismatch
      else printable_words md outputs
  | other => other
  end.

Theorem recheck_no_change again mode source :
  report_words again mode source = report_words false mode source.
Proof.
  unfold report_words. destruct (source_certificate mode source) as [md outputs| | |] eqn:Result;
    try reflexivity.
  destruct (certified_output_safe _ _ _ _ Result) as (_ & Valid & _ & Built & [All _] & _).
  rewrite (recheck_total _ _ Valid All Built). now destruct again.
Qed.

Theorem report_words_iff again mode source md outputs :
  report_words again mode source = CertifiedWords md outputs <->
  source_certificate mode source = CertifiedWords md outputs /\
    unique_labels (output_lines outputs) = true /\
    existsb is_todo (output_lines outputs) = false.
Proof.
  rewrite recheck_no_change. unfold report_words.
  split.
  - destruct (source_certificate mode source) as [ir os| | |]; try discriminate.
    cbn [andb]. unfold printable_words. cbn zeta.
    destruct (unique_labels (output_lines os)) eqn:Names; [|discriminate].
    destruct (existsb is_todo (output_lines os)) eqn:Done; [discriminate|].
    intro Eq. injection Eq as <- <-. now repeat split.
  - intros (-> & Names & Done). cbn [andb]. unfold printable_words.
    now rewrite Names, Done.
Qed.

Theorem report_words_safe again mode source md outputs :
  report_words again mode source = CertifiedWords md outputs ->
  valid md = Some true /\
  compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  recheck_file md outputs = true /\ file_safety md outputs.
Proof.
  rewrite report_words_iff. intros [Result _].
  destruct (certified_output_safe _ _ _ _ Result) as (_ & Valid & Made & Built & [All _] & Safe).
  exact (conj Valid (conj Made (conj Built (conj (recheck_total _ _ Valid All Built) Safe)))).
Qed.

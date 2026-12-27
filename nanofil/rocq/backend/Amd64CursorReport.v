(** We expose the cursor check beside the ordinary
    compiler report. Both return the original assembly.
    The extra list gives the zero-based indices of the
    final IR functions that needed cursor rules. A
    refusal produces no assembly and no list of successes. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled Amd64Labels
  Amd64CompiledMemory Amd64AuditInterface Amd64AuditCompiler Amd64AuditCompilerExplain
  Amd64AuditModule Amd64AuditSafety Amd64AuditReport Amd64CursorScan Amd64CursorFile.
Import ListNotations.
Local Open Scope list_scope.

(** ## The compiler report

    We force the pieces once. Both compiler entry points
    check the same pieces against the same final IR.
    A data item occupies its usual position in the index. *)

Definition cursor_report_with_sites rounds mode source (result : compiled)
    : audit_result * list nat :=
  match result with
  | Refused why => (RejectedAssembly (CompilerRefused why),[])
  | Outside why => (RejectedAssembly (CompilerOutside why),[])
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | None,_ => (RejectedAssembly EmissionFailed,[])
      | Some _,None => (RejectedAssembly MissingFinalModule,[])
      | Some outputs,Some md =>
          match cursor_output rounds md outputs with
          | inl sites => (AcceptedAssembly md outputs,sites)
          | inr why => (RejectedAssembly why,[])
          end
      end
  end.

Definition compile_cursor_report_with_sites rounds mode source :=
  cursor_report_with_sites rounds mode source (compile_allocated_checks mode source).

Definition cc_cursor_report_with_sites rounds mode source :=
  cursor_report_with_sites rounds mode source (cc_allocated_checks mode source).

Definition compile_cursor_report rounds mode source :=
  fst (compile_cursor_report_with_sites rounds mode source).

Definition cc_cursor_report rounds mode source :=
  fst (cc_cursor_report_with_sites rounds mode source).

(** ## What the indices mean

    The scan records the index precisely when the original
    checker refused that piece. The alternative must then
    accept it under the same caller contract. *)

Theorem accepted_cursor_report rounds mode source result md outputs sites :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  cursor_report_with_sites rounds mode source result = (AcceptedAssembly md outputs,sites) ->
  final_module mode source = Some md /\ result = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  audited_program md outputs /\ module_entries md outputs /\
  forall item it, nth_error md item = Some it ->
  exists piece, nth_error outputs item = Some piece /\
    (In item sites <-> check_piece rounds (module_symbols md) it piece = false) /\
    (In item sites -> cursor_fallback rounds md (module_symbols md) it piece = true).
Proof.
  intro Build. destruct result as [| |ps]; try discriminate.
  unfold cursor_report_with_sites.
  destruct (force_pieces ps) as [parts|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ Build Forced) as (final & Final & Same & Proofs).
  rewrite Final. destruct (cursor_output _ _ _) as [found|] eqn:Scan; [|discriminate].
  intro Accepted. injection Accepted as <- <- <-. subst ps.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Forced|].
  split; [exact (cursor_program _ _ _ _ Proofs Scan)|].
  split; [exact (cursor_entries _ _ _ _ Scan)|].
  intros item it At.
  destruct (cursor_output_piece _ _ _ _ _ _ Scan At) as (piece & Here & Checked & Why).
  exists piece. split; [exact Here|]. split; [exact Why|].
  intro Member. apply Why in Member. destruct Checked; congruence.
Qed.

Lemma cursor_report_entries rounds mode source result md outputs :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  fst (cursor_report_with_sites rounds mode source result) = AcceptedAssembly md outputs ->
  module_entries md outputs.
Proof.
  intros Build.
  destruct (cursor_report_with_sites _ _ _ _) as [answer sites] eqn:Report.
  cbn [fst]. intro Accepted. subst answer.
  destruct (accepted_cursor_report _ _ _ _ _ _ _ Build Report)
    as (_ & _ & _ & _ & Entries & _). exact Entries.
Qed.

Theorem accepted_cursor_memory_safety rounds mode source md outputs :
  (compile_cursor_report rounds mode source = AcceptedAssembly md outputs \/
   cc_cursor_report rounds mode source = AcceptedAssembly md outputs) ->
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec,
    function_interface (module_symbols md) f = Some spec /\
    safe_entry (module_symbols md) f spec (output_lines outputs).
Proof.
  intros Success item f At.
  assert (Entries : module_entries md outputs).
  { destruct Success as [Ordinary|Optimized].
    - exact (cursor_report_entries rounds mode source _ _ _ (or_introl eq_refl) Ordinary).
    - exact (cursor_report_entries rounds mode source _ _ _ (or_intror eq_refl) Optimized). }
  destruct (Entries _ _ At) as (spec & code & Spec & _ & _ & _ & ABI & _).
  exists spec. exact (conj Spec (entry_permissions _ _ _ _ Spec ABI)).
Qed.

Corollary cursor_sites_named rounds md outputs sites item :
  cursor_output rounds md outputs = inl sites -> In item sites ->
  exists f piece, nth_error md item = Some (IFunc f) /\
    nth_error outputs item = Some piece /\
    check_piece rounds (module_symbols md) (IFunc f) piece = false /\
    cursor_fallback rounds md (module_symbols md) (IFunc f) piece = true.
Proof.
  intros Checked Member. pose proof Checked as Scan.
  unfold cursor_output in Scan. cbv zeta in Scan.
  destruct (unique_labels _); [|discriminate].
  destruct (existsb _ _); [discriminate|].
  pose proof (cursor_indices _ _ _ _ _ _ _ _ Scan Member) as Limit.
  assert (SomeItem : nth_error md item <> None).
  { apply nth_error_Some. lia. }
  destruct (nth_error md item) as [it|] eqn:Here; [|contradiction].
  destruct (cursor_output_piece _ _ _ _ _ _ Checked Here) as (piece & Found & Valid & Why).
  apply Why in Member. destruct Valid as [First|Second]; [congruence|].
  destruct it as [f| | |]; try discriminate.
  exists f,piece. auto.
Qed.

(** ## Preserving previous successes

    If every function already passed, the extended scan
    keeps the same result and reports an empty list.
    No extra proof search takes place in this case. *)

Lemma ordinary_scan rounds md sy item items outputs :
  diagnose_functions rounds md sy item items outputs = None ->
  scan_cursors rounds md sy item items outputs = inl [].
Proof.
  revert outputs item. induction items as [|it tail IH]; intros outputs item.
  - reflexivity.
  - destruct outputs as [|piece rest]; [discriminate|].
    cbn [diagnose_functions scan_cursors]. unfold cursor_piece.
    destruct (diagnose_piece _ _ _ _ _ _); [discriminate|].
    intro Pass. now rewrite (IH _ _ Pass).
Qed.

Theorem ordinary_preserved rounds mode source md outputs :
  compile_report rounds mode source = AcceptedAssembly md outputs ->
  compile_cursor_report_with_sites rounds mode source = (AcceptedAssembly md outputs,[]).
Proof.
  unfold compile_report, report_result, compile_cursor_report_with_sites, cursor_report_with_sites.
  destruct (compile_allocated_checks _ _) as [| |ps]; try discriminate.
  destruct (force_pieces ps) as [parts|], (final_module mode source) as [ir|]; try discriminate.
  unfold explain_output, cursor_output. cbv zeta.
  destruct (unique_labels _); [|discriminate].
  destruct (existsb _ _); [discriminate|].
  destruct (diagnose_functions _ _ _ _ _ _) eqn:Report; [discriminate|].
  intro Pass. injection Pass as <- <-. now rewrite (ordinary_scan _ _ _ _ _ _ Report).
Qed.

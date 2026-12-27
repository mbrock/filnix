(** We run the ordinary Nanofil compiler and check each
    function under a contract for its caller. The compiler
    reports the contract beside the assembly. It produces
    no assembly if any function fails.

    The proof concerns every instruction the machine can
    reach from a typed entry. Its assumptions depend on the
    reported contract for that entry. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Poll
  Amd64Labels Amd64Compiled Amd64CompiledMemory Amd64AuditX87 Amd64AuditInterface
  Amd64AuditCompiler Amd64AuditCompilerExplain Amd64AuditSelected Amd64AuditContracts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The compiler result

    The successful case retains the final IR and the exact
    pieces emitted by the backend. The caller can look up
    each contract by its position in that module. *)

Inductive contract_result :=
| AcceptedContracts (md : Syntax.module) (outputs : list (list (list line)))
    (cs : list (option entry_contract))
| RejectedContracts (issue : compiler_issue).

Definition contract_report rounds mode source (result : compiled) :=
  match result with
  | Refused why => RejectedContracts (CompilerRefused why)
  | Outside why => RejectedContracts (CompilerOutside why)
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | None,_ => RejectedContracts EmissionFailed
      | Some _,None => RejectedContracts MissingFinalModule
      | Some outputs,Some md =>
          match audit_contracts rounds md outputs with
          | inl cs => AcceptedContracts md outputs cs
          | inr why => RejectedContracts why
          end
      end
  end.

Definition compile_contracts rounds mode source :=
  contract_report rounds mode source (compile_allocated_checks mode source).

Definition cc_contracts rounds mode source :=
  contract_report rounds mode source (cc_allocated_checks mode source).

Definition checked_entries md outputs cs :=
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec code c,
    nth_error cs item = Some (Some c) /\
    function_interface (module_symbols md) f = Some spec /\
    nth_error outputs item = Some [code] /\
    selected_control outputs item (SelectedEntry f spec code (output_lines outputs)) /\
    entry_safe c (module_symbols md) f spec (output_lines outputs).

Record contract_program md outputs cs : Prop := {
  contract_memory : memory_guarantees md outputs;
  contract_labels : NoDup (symbolic_labels (output_lines outputs));
  contract_complete : forall l, In l (output_lines outputs) -> is_todo l = false;
  contract_entries : checked_entries md outputs cs
}.

Lemma contract_program_sound rounds mode source result md outputs cs :
  final_module mode source = Some md ->
  result = Pieces (module_code_allocated md) ->
  force_pieces (module_code_allocated md) = Some outputs ->
  memory_guarantees md outputs ->
  audit_contracts rounds md outputs = inl cs ->
  contract_program md outputs cs.
Proof.
  intros Final Build Forced Memory Accepted.
  pose proof Accepted as Checks.
  unfold audit_contracts in Checks.
  destruct (unique_labels _) eqn:Global; [|discriminate].
  destruct (existsb _ _) eqn:Ready; [discriminate|].
  constructor; [exact Memory|now apply unique_labels_spec| |].
  - intros l Member. destruct (is_todo l) eqn:Todo; [|reflexivity].
    assert (Bad : existsb is_todo (output_lines outputs) = true).
    { apply existsb_exists. exists l. now split. }
    congruence.
  - intros item f At.
    destruct (audited_contract _ _ _ _ _ _ Accepted At)
      as (spec & code & c & Choice & Selected).
    destruct (select_entry_sound _ _ _ _ _ _ Selected) as (Position & Control & Good).
    exists spec,code,c. destruct Position as (Fn & Lines & Interface & File).
    split; [exact Choice|]. split; [exact Interface|]. split; [exact Lines|].
    split; [exact Control|].
    refine (contract_sound rounds mode source item result _ c _ _ Interface Good).
    exists md,outputs. split; [exact Final|]. split; [exact Build|]. split; [exact Forced|].
    split; [exact Memory|]. split; [|exact Control].
    exact (conj Fn (conj Lines (conj Interface File))).
Qed.

(** ## Memory safety from a compiler invocation

    Either frontend can supply a module. The proof first
    identifies the emitted pieces and instantiates the
    general IR theorem. It then uses the reported contracts
    to cover all paths through the assembly file. *)

Lemma accepted_contracts rounds mode source result md outputs cs :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  contract_report rounds mode source result = AcceptedContracts md outputs cs ->
  final_module mode source = Some md /\ result = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\ contract_program md outputs cs.
Proof.
  intros Build.
  destruct result as [| |parts]; try discriminate.
  unfold contract_report.
  destruct (force_pieces parts) as [pieces|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ Build Forced) as (final & Final & Same & Proofs).
  rewrite Final. destruct (audit_contracts _ _ _) as [found|] eqn:Checked; [|discriminate].
  intro Success. injection Success as <- <- <-. subst parts.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Forced|].
  exact (contract_program_sound _ _ _ _ _ _ _ Final eq_refl Forced Proofs Checked).
Qed.

Theorem contract_memory_safety rounds mode source md outputs cs :
  (compile_contracts rounds mode source = AcceptedContracts md outputs cs \/
   cc_contracts rounds mode source = AcceptedContracts md outputs cs) ->
  contract_program md outputs cs.
Proof.
  intros [Left|Right].
  - exact (proj2 (proj2 (proj2
      (accepted_contracts rounds mode source _ _ _ _ (or_introl eq_refl) Left)))).
  - exact (proj2 (proj2 (proj2
      (accepted_contracts rounds mode source _ _ _ _ (or_intror eq_refl) Right)))).
Qed.

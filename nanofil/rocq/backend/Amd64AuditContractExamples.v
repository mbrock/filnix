(** We put three different functions in one assembly
    file. The first loads a word at a computed address.
    The second uses a [[capability]] from the caller's
    stack. The last reads a pointer from an object and can
    consult its shadow array.

    The caller of the first function needs only the basic
    contract. The other functions in the file impose no
    additional conditions on that call. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Checks Amd64AuditCompilerExplain Amd64AuditReport
  Amd64AuditContracts Amd64AuditContractReport Amd64AuditDirectExamples
  Amd64AuditPointerExamples Amd64AuditShadowExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition contents_of (source : term) :=
  match source with
  | TApp _ [TList xs] => xs
  | _ => []
  end.

Definition three_inputs before :=
  TApp "module" [TList (contents_of unchecked_lookup ++
    contents_of (pointer_source_module "export" before) ++ contents_of unchecked_fetch)].

Definition requirements source :=
  match compile_contracts 2 CMCombined source with
  | AcceptedContracts _ _ cs => Some cs
  | RejectedContracts _ => None
  end.

Example three_entries :
  requirements (three_inputs full_bank) =
    Some [Some RegisterInputs; Some StackInputs; Some ShadowInputs].
Proof. vm_compute. reflexivity. Qed.

Example split_pointer :
  requirements (three_inputs earlier) = requirements (three_inputs full_bank).
Proof. vm_compute. reflexivity. Qed.

Example all_registers :
  requirements (three_inputs []) =
    Some [Some RegisterInputs; Some RegisterInputs; Some ShadowInputs].
Proof. vm_compute. reflexivity. Qed.

Example basic_refusal :
  match compile_report 2 CMCombined (three_inputs full_bank) with
  | RejectedAssembly (RejectedProcedure item _ _ _) => item = 1%nat
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** The last pointer needs two more names after the
    checker has used all its scratch names. Refusal
    withholds all three functions. *)

Example too_many_words :
  match compile_contracts 2 CMCombined (three_inputs four_pairs) with
  | RejectedContracts (RejectedProcedure item _ _ _) => item = 1%nat
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

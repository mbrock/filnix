(** We exercise the whole-file theorem on a module
    with data, an alias and two separate control
    graphs. We also show why the naming condition
    matters and why the checker has to recognize
    guards at the entrance to a label. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Labels Amd64Compiled
  Amd64AuditInterface Amd64AuditABIRun Amd64AuditCompiler
  Amd64WordProduce Amd64WordCertificate Amd64WordExamples
  Amd64WordTotalExamples Amd64WordFile Amd64WordPipeline.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition mixed :=
  [IData (TAtom "head") LLocal 8 [Sym (TAtom "choose") 0];
   IFunc local_uses;
   IAlias (TAtom "select") (TAtom "export") (TAtom "choose");
   IData (TAtom "seen") (LTls (TAtom "local")) 8 [Item Wl 1];
   IFunc fork].

Example mixed_safe :
  exists outputs, force_pieces (module_code_allocated mixed) = Some outputs /\
    file_safety mixed outputs.
Proof.
  apply word_file_safe.
  - vm_compute. reflexivity.
  - apply word_file_test_spec. vm_compute. reflexivity.
Qed.

(** ## A collision after printing

    The IR distinguishes an integer from an atom
    containing its digits. The printer gives them
    identical spellings, including identical entry
    symbols when the signatures agree. *)

Definition numbered :=
  mkFunc (TInt 7) (fn_linkage local_uses) (fn_ret local_uses)
    (fn_params local_uses) (fn_blocks local_uses).

Definition spelled :=
  mkFunc (TAtom "7") (fn_linkage fork) (fn_ret fork)
    (fn_params fork) (fn_blocks fork).

Definition collision := [IFunc numbered; IFunc spelled].

Example distinct_terms :
  valid collision = Some true /\ forallb encodable_item collision = true /\
  word_file_test collision = false.
Proof. vm_compute. repeat split. Qed.

Example same_entry :
  option_map symbol (function_interface (module_symbols collision) numbered) =
  option_map symbol (function_interface (module_symbols collision) spelled) /\
  option_map (fun os => unique_labels (output_lines os))
    (force_pieces (module_code_allocated collision)) = Some false.
Proof. vm_compute. split; reflexivity. Qed.

(** ## The incoming edge

    The check in the loop ends just before the
    label for the branch. We compare the same
    rows under the two control checkers. We also
    submit the original rows with a corrupted
    store to the independent checker. *)

Definition compare_checkers e :=
  let it := convention e in
  (abi_table (bounds it) (listing e) (symbol it) (context it) (certificate e),
   verify_words example_symbols fork (listing e) (certificate e),
   verify_words example_symbols fork (map extend_store (listing e)) (certificate e)).

Example permission_before_label :
  option_map compare_checkers explanation_of_fork = Some (false,true,false).
Proof. vm_compute. reflexivity. Qed.

(** The ordinary compiler places the code for each
    function among other definitions. We find that
    piece by its index, construct a table and prove
    safety for the machine that starts at its entry
    in the combined listing. We consider both ways
    to call the optimizing compiler. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64AuditInterface Amd64AuditArrival Amd64AuditABIRun Amd64AuditPiece
  Amd64AuditCompiler Amd64AuditModule Amd64AuditSafety
  Amd64Compiled Amd64NativeGuarantee Amd64CompiledMemory
  Amd64WordSubset Amd64WordCompiler Amd64WordRecognize Amd64WordProduce.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The piece at a source position

    Each compiler item contributes one piece of the
    output. We prove that the explanation describes
    the lines at that position, even when other items
    use instructions outside the supported set. *)

Definition explained_at md outputs index f e :=
  let sy := module_symbols md in
  explain md sy f = Some e /\
  nth_error outputs index = Some [listing e] /\
  function_interface sy f = Some (convention e) /\
  accepts e = true.

Lemma emitted_explanation md outputs index f :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (IFunc f) -> supported_native f ->
  exists e, explained_at md outputs index f e /\
    safe_entry (module_symbols md) f (convention e) (listing e).
Proof.
  intros Valid Built At Sub.
  destruct (emitted_function_piece _ _ _ _ Built At) as (pl & code & Lower & Emit & Piece).
  assert (Lines : item_code_allocated (module_symbols md) (IFunc f) = Some code).
  { cbn [item_code_allocated]. now rewrite Lower. }
  destruct (explained_safety _ _ _ _ Valid (nth_error_In _ _ At)
     (proj2 (native_word_spec _) Sub) Lines) as (e & Made & <- & Spec & Pass & Safe).
  exists e. split; [|exact Safe].
  exact (conj Made (conj Piece (conj Spec Pass))).
Qed.

Definition safe_in_file md outputs index f e :=
  let code := listing e in
  let spec := convention e in
  piece_confined (lines_before outputs index) code (lines_after outputs index) (symbol spec) /\
  safe_entry (module_symbols md) f spec (output_lines outputs).

Theorem explained_in_file md outputs index f e :
  explained_at md outputs index f e ->
  separated_piece (lines_before outputs index) (listing e) ->
  safe_in_file md outputs index f e.
Proof.
  intros [_ [Piece [Spec Pass]]] Separate.
  pose proof (separate_piece_confined _ _ (lines_after outputs index)
    _ _ _ _ _ Separate Pass) as Local.
  split; [exact Local|]. rewrite (output_slice _ _ _ Piece).
  exact (entry_permissions _ _ _ _ Spec
    (piece_abi _ _ _ _ _ Local (arrival_table_sound _ _ _ _ _ Pass))).
Qed.

(** The first piece has an empty prefix. It can be
    followed by arbitrary code or data. *)
Corollary first_native md outputs f :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md 0 = Some (IFunc f) -> supported_native f ->
  exists e, explained_at md outputs 0 f e /\ safe_in_file md outputs 0 f e.
Proof.
  intros Valid Built At Sub.
  destruct (emitted_explanation _ _ _ _ Valid Built At Sub) as (e & Here & _).
  exists e. split; [exact Here|]. apply explained_in_file; [exact Here|].
  intros target _. exact (fun H => H).
Qed.

Theorem validated_file md outputs :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some outputs ->
  unique_labels (output_lines outputs) = true ->
  forall index f, nth_error md index = Some (IFunc f) -> supported_native f ->
  exists e, explained_at md outputs index f e /\ safe_in_file md outputs index f e.
Proof.
  intros Valid Built Unique index f At Sub.
  destruct (emitted_explanation _ _ _ _ Valid Built At Sub) as (e & Here & _).
  exists e. split; [exact Here|]. apply explained_in_file; [exact Here|].
  rewrite (output_slice _ _ _ (proj1 (proj2 Here))) in Unique.
  exact (unique_separation _ _ _ Unique).
Qed.


(** ## Compiling unchecked IR

    The compiler can choose any check optimization mode.
    It supplies the proof of validation for the final IR.
    We inspect the instructions of that IR so a program
    can enter the supported set during optimization. *)

Definition compilation mode source ps :=
  compile_allocated_checks mode source = Pieces ps \/ cc_allocated_checks mode source = Pieces ps.

Theorem compiled_explanations mode source ps outputs :
  compilation mode source ps -> force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\ valid md = Some true /\
    ps = module_code_allocated md /\ memory_guarantees md outputs /\
    forall index f, nth_error md index = Some (IFunc f) -> supported_native f ->
    exists e, explained_at md outputs index f e /\
      safe_entry (module_symbols md) f (convention e) (listing e) /\
      (separated_piece (lines_before outputs index) (listing e) ->
        safe_in_file md outputs index f e).
Proof.
  intros Build Forced.
  destruct (compiled_memory _ _ _ _ Build Forced) as (md & Final & Same & Facts).
  pose proof (validated_output _ _ (access_proofs _ _ Facts)) as Valid.
  exists md. split; [exact Final|]. split; [exact Valid|].
  split; [exact Same|]. split; [exact Facts|].
  intros index f At Sub. rewrite Same in Forced.
  destruct (emitted_explanation _ _ _ _ Valid Forced At Sub) as (e & Proof & Safe).
  exists e. exact (conj Proof (conj Safe (explained_in_file _ _ _ _ _ Proof))).
Qed.

Theorem compiled_native mode source ps outputs :
  compilation mode source ps -> force_pieces ps = Some outputs ->
  unique_labels (output_lines outputs) = true ->
  exists md, final_module mode source = Some md /\ valid md = Some true /\
    forall index f, nth_error md index = Some (IFunc f) -> native_word f = true ->
    exists spec, function_interface (module_symbols md) f = Some spec /\
      safe_entry (module_symbols md) f spec (output_lines outputs).
Proof.
  intros Build Forced Unique.
  destruct (compiled_explanations _ _ _ _ Build Forced)
    as (md & Final & Valid & Same & Facts & Every).
  exists md. split; [exact Final|]. split; [exact Valid|]. intros index f At Test.
  destruct (Every _ _ At (proj1 (native_word_spec _) Test)) as (e & Here & _ & Whole).
  destruct Here as [_ [Piece [Spec _]]].
  rewrite (output_slice _ _ _ Piece) in Unique.
  exists (convention e). exact (conj Spec (proj2 (Whole (unique_separation _ _ _ Unique)))).
Qed.

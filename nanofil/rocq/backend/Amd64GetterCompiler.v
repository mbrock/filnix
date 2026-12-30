(** We run the [[getter]] checker on ordinary
    compiler output. Two item indices select a
    local declaration and a scalar function. We
    recover the cache name, header policy and
    entry convention from these items.

    The proof ties the declaration to the actual
    emitted data and instructions in the file.
    It covers both compiler paths to allocated
    assembly. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64Compiled Amd64StaticUsesIndex Amd64CompiledMemory Amd64AuditCompiler
  Amd64AuditInterface Amd64AuditOptimized Amd64AuditModule Amd64AuditWorld
  Amd64FipStack Amd64FipCheck Amd64FipModel Amd64FipCatalogue Amd64FipCompiler
  Amd64GetterLayout Amd64GetterLeaf Amd64GetterWorld Amd64GetterCheck
  Amd64GetterSafety.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## Recovering a declaration

    We accept private definitions with and without
    the read-only attribute. The compiler emits one
    piece for each such item at its own index. *)

Definition local_definition it :=
  match it with
  | IData (TAtom name) LLocal al its => Some (LocalData name false al its)
  | IData (TAtom name) (LRo (TAtom kind)) al its =>
      if String.eqb kind "local" then Some (LocalData name true al its) else None
  | _ => None
  end.

Lemma local_definition_sound it d :
  local_definition it = Some d -> it = local_item d.
Proof.
  destruct it as [| |n lk al its|]; try discriminate.
  destruct n as [|name| |]; try discriminate.
  destruct lk as [| | |t| | | | |]; try discriminate.
  - intro Same. injection Same as <-. reflexivity.
  - destruct t as [|kind| |]; try discriminate.
    cbn [local_definition].
    destruct (String.eqb kind "local") eqn:Local; [|discriminate].
    apply String.eqb_eq in Local as ->. intro Same. injection Same as <-. reflexivity.
Qed.

Lemma local_piece md outputs index d :
  force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (local_item d) ->
  nth_error outputs index = Some [local_lines d].
Proof.
  intros Forced Item. set (sy := module_symbols md).
  assert (At : nth_error (module_code_allocated md) index =
    Some (item_piece_allocated sy (local_item d))).
  { unfold module_code_allocated. rewrite nth_error_app1, nth_error_map.
    - rewrite Item. reflexivity.
    - rewrite length_map. apply nth_error_Some. rewrite Item. discriminate. }
  destruct (all_some_index _ _ _ _ _ Forced At) as (lines & Here & Built).
  assert (Local : item_piece_allocated sy (local_item d) tt = Some [local_lines d]).
  { destruct d as [name [] al its]; reflexivity. }
  rewrite Local in Built. injection Built as <-. exact Here.
Qed.

(** ## Compiling and checking a selected entry

    We recover the scalar signature and use its
    own stack depth and naming context. The same
    concatenated output supplies every instruction,
    including the callee's return. *)

Record getter_program := GetterProgram {
  getter_file : assembly;
  getter_proc : routine;
  getter_data : local_data
}.

Definition getter_select rounds data_index caller_index md outputs :=
  match nth_error md data_index, nth_error md caller_index with
  | Some it, Some (IFunc f) =>
      match local_definition it, function_interface (module_symbols md) f with
      | Some d, Some spec =>
          let proc := origin_entry spec in
          let file := Assembly (output_lines outputs) [proc] in
          if scalar_signature f &&
             match root_registers (bounds spec) with [] => true | _ => false end &&
             unique_labels (code file) && negb (existsb is_todo (code file)) &&
             getter_check rounds file proc (context spec) d
          then Some (GetterProgram file proc d) else None
      | _,_ => None
      end
  | _,_ => None
  end.

Definition getter_compile optimized rounds mode source data_index caller_index :=
  match allocate_ir optimized mode source with
  | Pieces parts =>
      match force_pieces parts, final_ir optimized mode source with
      | Some outputs, Some md => getter_select rounds data_index caller_index md outputs
      | _,_ => None
      end
  | _ => None
  end.

Definition getter_guarantee file proc d :=
  forall area n w rt gp base link height,
    getter_input area (depth proc) n w d rt gp base ->
    (forall target t, execution file rt link height (entry proc) (initial w) target t ->
       getter_restored area w d rt gp base target t) /\
    forall inside s pc v, reached file rt link height (entry proc) (initial w) inside s pc v ->
      safe_getter_visit area file proc d w rt link gp base inside pc v.

Record getter_origin md outputs data_index caller_index program : Prop := {
  getter_memory : memory_guarantees md outputs;
  getter_plain : plain_data (getter_data program) = true;
  getter_decl : nth_error md data_index = Some (local_item (getter_data program));
  getter_output : nth_error outputs data_index = Some [local_lines (getter_data program)];
  getter_code : code (getter_file program) = output_lines outputs;
  getter_unique : NoDup (symbolic_labels (code (getter_file program)));
  getter_complete : forall l, In l (code (getter_file program)) -> is_todo l = false;
  getter_caller : exists f spec,
    nth_error md caller_index = Some (IFunc f) /\
    function_interface (module_symbols md) f = Some spec /\ scalar_signature f = true /\
    bounds spec = scalar_bounds (depth (getter_proc program)) /\
    getter_proc program = origin_entry spec;
  getter_guaranteed : getter_guarantee (getter_file program) (getter_proc program)
                                       (getter_data program)
}.

Theorem getter_selected rounds data_index caller_index md outputs program :
  memory_guarantees md outputs ->
  force_pieces (module_code_allocated md) = Some outputs ->
  getter_select rounds data_index caller_index md outputs = Some program ->
  getter_origin md outputs data_index caller_index program.
Proof.
  intros Memory Forced. unfold getter_select.
  destruct (nth_error md data_index) as [it|] eqn:Data; [|discriminate].
  destruct (nth_error md caller_index) as [[f| | |]|] eqn:Caller; try discriminate.
  destruct (local_definition it) as [d|] eqn:Local; [|discriminate].
  apply local_definition_sound in Local as ->.
  destruct (function_interface _ _) as [spec|] eqn:Interface; [|discriminate].
  destruct (_ && _) eqn:Test; [|discriminate].
  intro Result. injection Result as <-.
  rewrite !andb_true_iff, negb_true_iff in Test.
  destruct Test as [[[[Scalar Roots] Unique] Complete] Check].
  constructor; cbn [getter_file getter_proc getter_data].
  - exact Memory.
  - unfold getter_check in Check. rewrite !andb_true_iff in Check. tauto.
  - exact Data.
  - exact (local_piece _ _ _ _ Forced Data).
  - reflexivity.
  - now apply unique_labels_spec.
  - intros l Member. destruct (is_todo l) eqn:Todo; [|reflexivity].
    assert (Bad : existsb is_todo (output_lines outputs) = true).
    { apply existsb_exists. exists l. now split. }
    cbn [code] in Complete. congruence.
  - exists f,spec. split; [exact Caller|]. split; [exact Interface|].
    split; [exact Scalar|]. split; [|reflexivity].
    unfold origin_entry, scalar_bounds. cbn [depth].
    destruct (bounds spec) as [size [|r rs]]; [reflexivity|discriminate].
  - intros area n w rt gp base link height Input. split.
    + intros target t Done. exact (checked_getter_return _ _ _ _ _ _ _ _ _ link _ _ _ _ _
        Check Input Done).
    + intros inside s pc v Seen. exact (checked_getter_visit _ _ _ _ _ _ _ _ _ link _ _ _ _ _ _ _
        Check Input Seen).
Qed.

Theorem getter_compile_sound optimized rounds mode source data_index caller_index program :
  getter_compile optimized rounds mode source data_index caller_index = Some program ->
  exists md outputs,
    final_ir optimized mode source = Some md /\
    allocate_ir optimized mode source = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    getter_origin md outputs data_index caller_index program.
Proof.
  unfold getter_compile.
  destruct (allocate_ir _ _ _) as [| |parts] eqn:Build; try discriminate.
  destruct (force_pieces parts) as [outputs|] eqn:Forced; [|discriminate].
  destruct (allocated_final _ _ _ _ Build) as (md & Final & Valid & ->).
  rewrite Final. intro Accepted. exists md,outputs.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Forced|].
  exact (getter_selected _ _ _ _ _ _ (validated_memory _ _ Valid Forced) Forced Accepted).
Qed.

Corollary getter_compiled_entry optimized rounds mode source data_index caller_index program :
  getter_compile optimized rounds mode source data_index caller_index = Some program ->
  getter_guarantee (getter_file program) (getter_proc program) (getter_data program).
Proof.
  intro Accepted. destruct (getter_compile_sound _ _ _ _ _ _ _ Accepted)
    as (md & outputs & _ & _ & _ & Origin).
  exact (getter_guaranteed _ _ _ _ _ Origin).
Qed.

Corollary getter_emitted_entry md outputs data_index caller_index program :
  getter_origin md outputs data_index caller_index program ->
  exists start, getter_at (getter_file program) (getter_data program) start.
Proof.
  intro Origin. destruct Origin as [_ Plain _ Output File Unique _ _ _].
  eapply getter_emitted; [exact Plain|now apply unique_labels_spec|].
  rewrite File. exact (output_slice _ _ _ Output).
Qed.

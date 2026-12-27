(** We run the direct call checker on the ordinary allocated
    output. The theorem relates the final IR to the complete
    assembly file and gives each scalar entry a safety result
    for the model with nested calls.

    The caller supplies the linked continuation addresses, a
    stack reservation and the poll contract. The checker uses
    the other compiled bodies to discharge the direct calls. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64Compiled Amd64CompiledMemory Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditOptimized Amd64AuditWorld Amd64AuditABI Amd64FipStack Amd64FipCheck
  Amd64FipModel Amd64FipSafety Amd64FipCatalogue.
Import ListNotations.
Local Open Scope list_scope.

(** ## Ordinary compiler output

    The frontend can supply optimized IR or leave promotion
    and copy propagation to the backend. In either case we
    require the same final module and the same emitted lines
    as the corresponding compiler path. *)

Definition final_ir (optimized : bool) mode source :=
  if optimized then checked_final mode source else final_module mode source.

Definition direct_compile optimized rounds limit mode source :=
  match allocate_ir optimized mode source with
  | Pieces ps =>
      match force_pieces ps, final_ir optimized mode source with
      | Some outputs, Some md =>
          option_map (fun file => (md,outputs,file)) (audit_file rounds limit md outputs)
      | _,_ => None
      end
  | _ => None
  end.

Lemma allocated_final optimized mode source parts :
  allocate_ir optimized mode source = Pieces parts ->
  exists md, final_ir optimized mode source = Some md /\
    Validate.valid md = Some true /\ parts = module_code_allocated md.
Proof.
  destruct optimized.
  - exact (checked_allocated_valid mode source parts).
  - exact (allocated_valid mode source parts).
Qed.

(** ## The guarantee for an entry

    We state the result both for completed returns and for
    arbitrary intermediate instructions. An instruction in
    a nested function uses its own frame and stack budget. *)

Definition direct_guarantee limit file proc :=
  forall area height rt link w,
  stride area = limit ->
  reserved area (depth proc) height w -> stack_poll area w rt ->
  (forall target t, execution file rt link height (entry proc) (initial w) target t ->
     restored (scalar_bounds (depth proc)) w target t /\ older area w t) /\
  forall inside u pc v,
    reached file rt link height (entry proc) (initial w) inside u pc v ->
    exists active n, resolve file inside = Some active /\
      reserved area (depth active) (S n) (enter w u) /\
      intact (scalar_bounds (depth active)) (enter w u) v /\ older area (enter w u) v /\
      forall name suffix args, nth_error (code file) pc = Some (Ins name suffix args) ->
        safe_line area file rt link active (enter w u) pc v n (Ins name suffix args).

Record direct_program limit md outputs file : Prop := {
  output_memory : memory_guarantees md outputs;
  emitted_file : code file = output_lines outputs;
  distinct_labels : NoDup (symbolic_labels (code file));
  no_unfinished_lines : forall l, In l (code file) -> is_todo l = false;
  entry_for_function : forall f, In (IFunc f) md ->
    exists spec proc, function_interface (module_symbols md) f = Some spec /\
      scalar_signature f = true /\ symbol spec = entry proc /\
      bounds spec = scalar_bounds (depth proc) /\
      resolve file (entry proc) = Some proc /\ direct_guarantee limit file proc;
  callee_origin : forall name proc, resolve file name = Some proc ->
    exists f spec, In (IFunc f) md /\ function_interface (module_symbols md) f = Some spec /\
      scalar_signature f = true /\ symbol spec = name /\
      bounds spec = scalar_bounds (depth proc)
}.

Theorem audited_direct_program rounds limit md outputs file :
  memory_guarantees md outputs -> audit_file rounds limit md outputs = Some file ->
  direct_program limit md outputs file.
Proof.
  intros Memory Accepted.
  destruct (audited_catalogue _ _ _ _ _ Accepted) as
    (Lines & Checked & Ready & Entries & Origins).
  constructor; [exact Memory|exact Lines| |exact Ready| |].
  - apply unique_labels_spec. unfold checked_file in Checked. now apply andb_true_iff in Checked as [Labels _].
  - intros f Member. destruct (Entries _ Member) as (proc & Found & Valid).
    destruct (function_origin _ _ _ Valid) as (spec & Interface & Kind & Bounds & Symbol).
    exists spec,proc. split; [exact Interface|]. split; [exact Kind|]. split; [exact Symbol|].
    split; [exact Bounds|]. split; [exact Found|]. intros area height rt link w <- Layout Poll.
    split.
    + intros target t. exact (execution_safe _ _ _ _ _ _ _ _ _ _ Checked Found Layout Poll).
    + intros inside u pc v. exact (reached_safe _ _ _ _ _ _ _ _ _ _ _ _ Checked Found Layout Poll).
  - intros name proc Selected. destruct (resolved _ _ _ Selected) as [Member ->].
    destruct (Origins _ Member) as (f & Here & Valid).
    destruct (function_origin _ _ _ Valid) as (spec & Interface & Kind & Bounds & Symbol).
    exists f,spec. exact (conj Here (conj Interface (conj Kind (conj Symbol Bounds)))).
Qed.

Theorem direct_compile_sound optimized rounds limit mode source md outputs file :
  direct_compile optimized rounds limit mode source = Some (md,outputs,file) ->
  final_ir optimized mode source = Some md /\
  allocate_ir optimized mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  direct_program limit md outputs file.
Proof.
  unfold direct_compile.
  destruct (allocate_ir _ _ _) as [| |parts] eqn:Build; try discriminate.
  destruct (force_pieces parts) as [pieces|] eqn:Forced; [|discriminate].
  destruct (allocated_final _ _ _ _ Build) as (final & Final & Valid & Same).
  rewrite Final. destruct (audit_file _ _ _ _) as [candidate|] eqn:Test; [|discriminate].
  intro Success. injection Success as <- <- <-. subst parts.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Forced|].
  exact (audited_direct_program _ _ _ _ _ (validated_memory _ _ Valid Forced) Test).
Qed.

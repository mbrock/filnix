(** We connect a native caller's pointer argument to an
    IR function selected by its name in the compiled module.
    The initial placement of a [[capability]] suffices to
    decide the check. The interpreter makes no assumption
    about page mappings in the native machine. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Validate.
From Backend Require Import Amd64Word Amd64Machine Amd64Checks Amd64NativeHeap
  Amd64AuditWorld Amd64AuditAccess Amd64ByteFamily Amd64ByteIR Amd64ByteIRCaller
  Amd64ByteOpenReuse Amd64ByteOpenItems Amd64ByteOpenSource Amd64ByteOpenRun
  Checks Compile Amd64Compiled.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The result in any environment

    A registered object either grants the write or traps.
    The null capability always traps. These cases account
    for every possible execution of the selected definition. *)

Theorem open_call_result ge nm n d w m' o :
  0 <= d < 8 -> well_placed byte_bounds w ->
  find_fn ge (TAtom nm) = Some (Semantics.Defined (named_byte nm n d)) ->
  (named_call ge nm (objects w) (byte_argument w) m' o <-> caller_result n d w m' o).
Proof.
  intros Range Layout Lookup. unfold caller_result.
  destruct (caller_decision _ Layout) as [Grant|[why Denied]].
  - rewrite Grant. exact (named_success_iff ge nm n d _ (byte_argument w) _ _ Lookup Range
      (addresses_fit _ _ Layout) Grant).
  - rewrite Denied. exact (named_trap_iff ge nm n d _ (byte_argument w) why _ _ Lookup
      (get_reg_range S64 RDX (initial w)) Denied).
Qed.

Corollary open_call_iff ge nm n d w m' o :
  0 <= d < 8 -> well_placed byte_bounds w ->
  find_fn ge (TAtom nm) = Some (Semantics.Defined (named_byte nm n d)) ->
  (named_call ge nm (objects w) (byte_argument w) m' o <->
    byte_run n d (objects w) (byte_argument w) m' o).
Proof.
  intros Range Layout Lookup. rewrite (open_call_result _ _ _ _ _ _ _ Range Layout Lookup).
  symmetry. now apply caller_result_iff.
Qed.

(** ## Compilation supplies the lookup

    We need no premise that the selected name is unique.
    Successful compilation implies validation of the final
    IR, which supplies the lookup for every global table
    and runtime. *)

Theorem compiled_open_caller source ps nm n d :
  0 <= d < 8 -> module_has (byte_item nm n d) source ->
  compile_allocated_checks CMCombined source = Pieces ps ->
  exists md i,
    final_module CMCombined source = Some md /\ valid md = Some true /\
    nth_error md i = Some (IFunc (named_byte nm n d)) /\
    forall globals runtime w, well_placed byte_bounds w ->
      let ge := mkGenv md globals runtime in
      exists m' o, named_call ge nm (objects w) (byte_argument w) m' o /\
        caller_result n d w m' o /\
        forall m'' o', named_call ge nm (objects w) (byte_argument w) m'' o' ->
          m'' = m' /\ o' = o.
Proof.
  intros Range Member Compiled.
  destruct (compiled_member _ _ _ _ _ Range Member Compiled)
    as (md & i & Final & Valid & _ & Here & Lookup).
  exists md,i. split; [exact Final|]. split; [exact Valid|]. split; [exact Here|].
  intros globals runtime w Layout ge.
  pose proof (fun m o => open_call_iff ge nm n d w m o Range Layout (Lookup globals runtime))
    as Call.
  destruct (caller_terminates n d w Range Layout) as (m' & o & Run & Result & Only).
  exists m',o. split; [now apply Call|]. split; [exact Result|].
  intros m'' o' Other. apply Only. now apply Call.
Qed.

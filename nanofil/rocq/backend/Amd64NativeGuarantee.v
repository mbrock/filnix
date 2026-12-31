(** What does nanofil guarantee about the memory operations
    in its output? We start with the actual compiler result
    and follow each function to the assembly it emitted.
    We distinguish the checks a native execution necessarily
    passed from the conditions that identify the object or
    justify reusing an earlier [[check]].

    Validation also protects the final IR. At that level we
    recover permission for each reached [[raw-access|raw access]]
    and exclude unchecked outcomes. The native results below
    do not assume a simulation of a complete IR execution. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Checks Amd64ReusedCheck Amd64Compiled Amd64CompiledSetup Amd64CompiledAccess
  Amd64CompiledTrace Amd64NativeSite Amd64NativeStack Amd64NativeUses
  Amd64NativeReuseSites Amd64NativeReuseReads Amd64NativeReuseReadTransfer.
Import ListNotations.
Local Open Scope nat_scope.

(** ## One function in the output

    The function's position selects its actual list of lines.
    We locate every paired heap check in any block of the
    final IR. We also locate each access for which the plan
    has retained a use of an earlier check. *)

Definition function_attempts f pl code :=
  (forall b k test raw rest q v side n r al x off need,
    In b (fn_blocks f) -> skipn k (b_insts b) = test :: raw :: rest ->
    heap_test q v n r al side test -> Validate.raw_access raw = Some (q,x,off,need) ->
    off = 0%Z /\ supported_check n al /\ covers_operand x need n r al /\
    paired_use f pl code b raw q v side n r al x need) /\
  (forall pb ac,
    In pb (pl_blocks pl) -> In (PInst (FReused ac)) (pb_insts pb) ->
    reused_use f pl code pb ac) /\
  (forall pb d delta es place,
    In pb (pl_blocks pl) ->
    In (PInst (FReused (ALoadPointer d delta es place))) (pb_insts pb) ->
    guarded_read_site f pl code pb d delta es place).

(** A function that calls [setjmp] is included. The register emitter prints
    its lines too, with every value in the frame and no register assigned. *)
Definition native_attempts md outputs :=
  forall ordinal f,
    let sy := module_symbols md in
    nth_error md ordinal = Some (IFunc f) ->
    exists pl code,
      nth_error outputs ordinal = Some [code] /\
      lower_function sy f = Some pl /\
      function_code_allocated sy f pl = Some code /\
      function_attempts f pl code.

Lemma all_attempts md outputs :
  native_functions md outputs ->
  native_reuses md outputs ->
  native_attempts md outputs.
Proof.
  intros Functions Reuses ordinal f sy Item.
  destruct (Functions _ _ Item) as (pl & code & Piece & Lower & Emit & Checks).
  destruct (Reuses _ _ Item) as (plan & lines & Out & Built & _ & Uses).
  rewrite Piece in Out. injection Out as <-.
  rewrite Lower in Built. injection Built as <-.
  exists pl,code. split; [exact Piece|]. split; [exact Lower|]. split; [exact Emit|].
  split.
  - intros b k test raw rest q v side n r al x off need Block Here Check Raw.
    destruct (Checks _ _ _ _ _ _ _ _ _ _ _ _ _ _ Block Here Check Raw)
      as (-> & Span & Covers & Site).
    split; [reflexivity|]. split; [exact Span|]. split; [exact Covers|].
    exact (paired_use_from_site _ _ _ _ _ _ _ _ _ _ _ _ _ Span Covers Raw Site).
  - split.
    + intros pb ac Block Here. apply reused_use_from_site. now apply Uses.
    + intros pb d delta es place Block Here.
      apply guarded_read_implementation, reuse_read_implementation. now apply Uses.
Qed.

(** ## Compiling a module

    Both entry points produce pieces of assembly. We require
    every piece to succeed, so an error in a later function
    cannot be mistaken for successful compilation. The theorem
    quantifies over all check optimizations. *)

Record access_guarantees md outputs : Prop := {
  (** The final IR passes the specification validator. *)
  validated_output : Validate.valid md = Some true;

  (** A run from a valid call cannot produce an unchecked
      outcome. The emitted guard agrees with a reached IR
      check when its input words and header match. *)
  covered_runs : safe_runs md outputs;

  (** The machine can obtain the check inputs from the
      allocated locations or the preceding calculation. *)
  prepared_runs : setup_runs md outputs;

  (** For each reached raw access with no pending trap, the
      interpreter can recover permission for the operand. *)
  justified_runs : authorized_runs md outputs;

  (** We can compare an actual visit in a finite native
      trace with the corresponding reached IR check. *)
  matching_runs : trace_runs md outputs;

  (** We can recover the tests and effective addresses in the
      machine model even when the operand itself faults. *)
  attempted_accesses : native_attempts md outputs
}.

Lemma validated_attempts md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  access_guarantees md outputs.
Proof.
  intros Valid Forced.
  pose proof (validated_guards _ _ Valid Forced) as Safe.
  constructor.
  - exact Valid.
  - exact Safe.
  - exact (setup_from_runs _ _ Valid Safe).
  - exact (validated_accesses _ _ Valid Forced).
  - exact (traces_from_runs _ _ Safe).
  - exact (all_attempts _ _ (validated_native_functions _ _ Valid Forced)
      (emitted_reuses _ _ Forced)).
Qed.

Theorem compiled_attempts mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    ps = module_code_allocated md /\ access_guarantees md outputs.
Proof.
  intros Build Forced.
  destruct (compiled_native_functions _ _ _ _ Build Forced)
    as (md & Final & Valid & Same & Safe & Setup & Authority & Traces & Functions).
  exists md. split; [exact Final|]. split; [exact Same|].
  constructor; try assumption.
  apply all_attempts; [exact Functions|]. apply emitted_reuses.
  now rewrite <- Same.
Qed.

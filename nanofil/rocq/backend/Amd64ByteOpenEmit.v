(** We locate the byte function in the pieces returned
    by ordinary register allocation. The module can contain
    other definitions. We specialize the native proof to the
    name [read_byte] because its emitted labels and branch
    targets include that spelling.

    The procedure runner interprets the selected piece in
    its own label space. This theorem concerns that piece
    before linking. It makes no claim about how a linker
    resolves labels from different pieces. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Compiled
  Amd64AuditInterface Amd64AuditSafety Amd64ByteFamily Amd64ByteCertificate
  Amd64ByteSource Amd64ByteOpenReuse Amd64ByteOpenItems Amd64ByteOpenSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Emission under any symbol table

    The function makes no calls and uses no global data.
    We leave the symbol table arbitrary while reducing
    the register allocator. The emitter still chooses
    between a short store and a full-width constant. *)

Lemma emit_byte_anywhere sy n d :
  0 <= d < 8 ->
  item_code_allocated sy (IFunc (byte_function n d)) = Some (byte_code n d).
Proof. apply byte_emission_symbols. Qed.

Lemma byte_contract_anywhere sy n d :
  0 <= d < 8 ->
  exists spec, function_interface sy (byte_function n d) = Some spec /\
    bounds spec = byte_bounds /\ symbol spec = byte_entry /\
    safe_entry sy (byte_function n d) spec (byte_code n d).
Proof.
  intro Range.
  pose proof (byte_caller_symbols sy n d Range) as Interface.
  destruct (function_interface _ _) as [spec|] eqn:Found; [|discriminate].
  injection Interface as Bounds Symbol.
  exists spec. split; [reflexivity|]. split; [exact Bounds|]. split; [exact Symbol|].
  apply entry_permissions; [exact Found|]. rewrite Bounds,Symbol. exact (byte_abi n d Range).
Qed.

(** ## The selected piece

    The compiler returns a list of computations, one
    for each item followed by shared material. It suffices
    to force the computation at the selected index. When
    the driver forces the whole module, the same code
    appears at that index in the result. *)

Lemma byte_piece_index md i n d :
  0 <= d < 8 -> nth_error md i = Some (IFunc (byte_function n d)) ->
  exists piece, nth_error (module_code_allocated md) i = Some piece /\
    piece tt = Some [byte_code n d].
Proof.
  intros Range Here.
  exists (item_piece_allocated (module_symbols md) (IFunc (byte_function n d))).
  split.
  - unfold module_code_allocated. rewrite nth_error_app1, nth_error_map.
    + now rewrite Here.
    + rewrite length_map. apply nth_error_Some. now rewrite Here.
  - unfold item_piece_allocated. now rewrite (emit_byte_anywhere _ _ _ Range).
Qed.

Lemma forced_byte_index ps i piece n d :
  nth_error ps i = Some piece -> piece tt = Some [byte_code n d] ->
  forall outputs, force_pieces ps = Some outputs -> nth_error outputs i = Some [byte_code n d].
Proof.
  intros At Built outputs Forced.
  destruct (Amd64Compiled.piece_at _ _ _ _ Forced At) as (code & Actual & Position).
  rewrite Built in Actual. injection Actual as <-. exact Position.
Qed.

Theorem compiled_open_byte source ps n d :
  0 <= d < 8 -> module_has (byte_item "read_byte" n d) source ->
  compile_allocated_checks CMCombined source = Pieces ps ->
  exists md i piece spec,
    final_module CMCombined source = Some md /\ valid md = Some true /\
    nth_error md i = Some (IFunc (byte_function n d)) /\
    nth_error ps i = Some piece /\ piece tt = Some [byte_code n d] /\
    (forall outputs, force_pieces ps = Some outputs -> nth_error outputs i = Some [byte_code n d]) /\
    function_interface (module_symbols md) (byte_function n d) = Some spec /\
    bounds spec = byte_bounds /\ symbol spec = byte_entry /\
    safe_entry (module_symbols md) (byte_function n d) spec (byte_code n d).
Proof.
  intros Range Has Build.
  destruct (compiled_member _ _ _ _ _ Range Has Build)
    as (md & i & Final & Valid & -> & Here & _).
  destruct (byte_piece_index md i n d Range Here) as (piece & At & Built).
  destruct (byte_contract_anywhere (module_symbols md) n d Range) as (spec & Contract).
  exists md,i,piece,spec.
  split; [exact Final|]. split; [exact Valid|]. split; [exact Here|].
  split; [exact At|]. split; [exact Built|].
  split; [exact (forced_byte_index _ _ _ _ _ At Built)|exact Contract].
Qed.

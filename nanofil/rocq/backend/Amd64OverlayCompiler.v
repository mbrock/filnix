(** We prove a theorem about compiling ordinary stores.
    The input writes a word at the argument, derives a
    second pointer and changes the word through either
    pointer. It contains no checks and no annotations
    about which accesses may share a check.

    We identify exactly when the optimizer redirects
    every store to the first check. In that case the
    compiler emits the assembly we certify. The safety
    conclusion covers attempts to access memory, including
    attempts that fault before the instruction completes. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64BufferModule
  Amd64AuditInterface Amd64AuditSafety Amd64ByteFamily
  Amd64Patch Amd64Overlay Amd64OverlayValid Amd64OverlayInsert
  Amd64OverlayPipeline Amd64OverlayFinal Amd64OverlayCode Amd64OverlayCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition overlay_function x d es := over_function x d (map (written_field d) es).
Definition overlay_code x d es := over_listing (choose_store x) d (map (written_field d) es).

Definition single_check_output mode x d es :=
  let src := ordinary_source x d es in
  let md := overlay x d es in
  let code := overlay_code x d es in
  valid_unchecked_module src /\
  final_module mode src = Some md /\
  valid md = Some true /\
  compile_allocated_checks mode src = Pieces (module_code_allocated md) /\
  safe_runs md (single_output code) /\
  certified_output certify_overlay md (overlay_function x d es) over_interface code.

(** The equivalence concerns the exact one-check result.
    An access outside the first word can be legal in a
    larger object. In that case the compiler can leave
    another runtime check in place. *)
Theorem ordinary_store_lowering mode x d w y more :
  let es := changes w y more in
  single_check_output mode x d es <->
    mode <> CMReference /\ Forall (contained d) es.
Proof.
  intro es. split.
  - intros (_ & Same & _). apply (proj1 (overlay_exact mode x d _ _)). exact Same.
  - intros [Mode Fits].
    pose proof (over_valid mode x d es Mode Fits) as Valid.
    assert (Out : certified_output certify_overlay (overlay x d es) (overlay_function x d es)
                   over_interface (overlay_code x d es)).
    { exact (overlay_output x d w y (map (written_field d) more) Valid). }
    split; [apply ordinary_valid|].
    split; [apply (proj2 (overlay_exact mode x d _ _)); now split|].
    split; [exact Valid|].
    split; [now apply overlay_pieces|].
    split; [exact (validated_guards _ _ Valid (proj1 Out))|exact Out].
Qed.

(** The compiler supplies all the pieces of the module.
    For the fast entry, every attempted payload access
    has permission from an actual pointer parameter. *)
Corollary ordinary_stores_safe mode x d w y more :
  let es := changes w y more in
  mode <> CMReference -> Forall (contained d) es ->
  exists ps code,
    compile_allocated_checks mode (ordinary_source x d es) = Pieces ps /\
    force_pieces ps = Some (single_output code) /\
    safe_entry (module_symbols (overlay x d es)) (overlay_function x d es)
      over_interface code.
Proof.
  intros es Mode Fits.
  destruct (proj2 (ordinary_store_lowering mode x d w y more) (conj Mode Fits))
    as (_ & _ & _ & Compile & _ & Force & _ & Safe & _).
  exists (module_code_allocated (overlay x d es)), (overlay_code x d es).
  exact (conj Compile (conj Force Safe)).
Qed.


(** ## Moving a halfword by one byte

    The last store writes two bytes. At offset six the
    store ends at the end of the word. At seven the
    optimizer can retain the known lower bound, but it
    must still test the upper bound. *)

Example last_halfword_fits mode :
  mode <> CMReference -> single_check_output mode 0 6 sample_changes.
Proof.
  intro Mode. apply (proj2 (ordinary_store_lowering mode 0 6 ByteField 6 _)).
  split; [assumption|].
  repeat constructor; cbn [written_field field_off size place delta field_kind
                            field_width width_bytes]; lia.
Qed.

Example last_halfword_crosses :
  valid_unchecked_module (ordinary_source 0 7 sample_changes) /\
  valid (overlay 0 7 sample_changes) = Some false /\
  ~ single_check_output CMCombined 0 7 sample_changes /\
  In (Let (TAtom "chk3") A (HalfCheck Upper 0 2 Write 1)
        [Tmp (TAtom "chk0");Tmp (TAtom "a")])
    (flat_map (fun it => match it with
      | IFunc f => flat_map b_insts (fn_blocks f) | _ => [] end)
      (optimized_stores CMCombined 0 7 sample_changes)).
Proof.
  split; [apply ordinary_valid|].
  assert (Invalid : valid (overlay 0 7 sample_changes) = Some false) by (vm_compute; reflexivity).
  split; [exact Invalid|]. split.
  - intros (_ & _ & Valid & _). congruence.
  - vm_compute. tauto.
Qed.

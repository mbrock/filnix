(** We start with ordinary stores through two pointers
    whose addresses differ by a signed displacement. The
    compiler inserts checks and can share one check when
    the displacement is zero. Otherwise the optimizer
    keeps a second check and can omit one comparison.

    We prove that the emitted assembly passes the native
    checker for every list of subsequent word stores.
    The input supplies no checks, allocation or certificate. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64BufferModule
  Amd64AuditInterface Amd64AuditSafety Amd64ByteFamily
  Amd64Patch Amd64Overlay Amd64OverlayValid Amd64OverlayInsert
  Amd64OverlayPipeline Amd64OverlayFinal Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayCertificate Amd64EmitSafety Amd64EmitChoice
  Amd64TwinWords Amd64TwinFinal Amd64TwinCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition certify_writes := prefer certify_twin certify_overlay.
Definition checked_writes md := twin_words md \/ overlays md.

Lemma twins_decline_one : declines overlays certify_twin.
Proof.
  intros md Valid (x & d & w & y & fs & ->) f [Member|[]] sy pl Plan rc code it.
  injection Member as <-.
  rewrite over_lower in Plan by exact Valid. injection Plan as <-.
  unfold certify_twin, explain_twin. rewrite over_selected.
  destruct (read_form rc); reflexivity.
Qed.

Theorem writes_certified : certifies checked_writes certify_writes.
Proof. exact (certified_choice _ _ _ _ twins_certified overlays_certified twins_decline_one). Qed.

Theorem ordinary_writes mode x d w y more :
  mode <> CMReference ->
  Forall (contained d) (changes w y more) ->
  certified_compilation certify_writes mode (ordinary_source x d (changes w y more)).
Proof.
  intros Mode Fits.
  pose proof (ordinary_pipeline mode x d (changes w y more)) as Pipeline.
  rewrite (one_check _ _ _ _ Mode Fits) in Pipeline.
  destruct Pipeline as (Final & Valid & Compile).
  eapply compile_certified with
    (f := over_function x d (map (written_field d) (changes w y more))).
  - exact writes_certified.
  - right. exists x,d,w,y,(map (written_field d) more). reflexivity.
  - apply ordinary_valid.
  - exact Final.
  - exact Valid.
  - exact Compile.
  - apply over_no_thunks.
Qed.

(** ## Compiling stores that can cross a word boundary

    The second store has the same width as the first one.
    It can start before, inside or after the first word.
    An out-of-bounds destination is a case the native
    program must guard against at run time. *)

Theorem word_pair_lowering mode x d y ws :
  original_widths mode ->
  -2147483648 <= d <= 2147483647 ->
  certified_compilation certify_writes mode (twin_source x d y ws).
Proof.
  intros Mode Fits. destruct (Z.eq_dec d 0) as [->|Apart].
  - exact (ordinary_writes mode x 0 LongField y (map whole ws) (proj1 Mode) (zero_offset y ws)).
  - pose proof (ordinary_pipeline mode x d (twin_changes y ws)) as Pipeline.
    rewrite (two_checks _ _ _ _ _ Mode Fits Apart) in Pipeline.
    destruct Pipeline as (Final & Valid & Compile).
    eapply compile_certified with (f := twin_function x d y (saved_bound mode d) ws).
    + exact writes_certified.
    + left. exists x,d,y,(saved_bound mode d),ws. exact (conj Fits (conj Apart eq_refl)).
    + apply ordinary_valid.
    + exact Final.
    + exact Valid.
    + exact Compile.
    + apply twin_no_thunks.
Qed.

Corollary ordinary_word_pairs_safe mode x d y ws :
  original_widths mode -> -2147483648 <= d <= 2147483647 ->
  exists ps f it code,
    final_module mode (twin_source x d y ws) = Some [IFunc f] /\
    compile_allocated_checks mode (twin_source x d y ws) = Pieces ps /\
    force_pieces ps = Some (single_output code) /\
    function_interface (module_symbols [IFunc f]) f = Some it /\
    safe_entry (module_symbols [IFunc f]) f it code.
Proof.
  intros Mode Fits. exact (compiled_entry _ _ _ (word_pair_lowering mode x d y ws Mode Fits)).
Qed.

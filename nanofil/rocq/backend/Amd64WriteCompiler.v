(** We prove memory safety for the ordinary compiler
    on a family of functions that write to two addresses.
    The input has no checks. The compiler chooses which
    checks to insert, reuse, narrow or widen and where to
    keep both addresses. We cover every check mode and
    any number of further stores to either address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64BufferModule
  Amd64AuditInterface Amd64AuditSafety Amd64ByteFamily
  Amd64Patch Amd64Overlay Amd64OverlayValid Amd64OverlayInsert
  Amd64OverlayPipeline Amd64OverlayFinal Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayCertificate Amd64EmitSafety Amd64EmitChoice
  Amd64TwinWords Amd64TwinFinal Amd64TwinCertificate Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinCompiler Amd64WriteChecks Amd64WriteSchedule Amd64WriteCode Amd64WriteCertificate
  Amd64EmitTrial.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition all_writes md := full_writes md \/ half_words md \/ overlays md.

Definition certify_all_writes := prefer certify_full certify_writes.

Lemma full_declines_half : declines half_words certify_full.
Proof.
  intros md Valid (x & d & y & side & ws & Fits & Apart & ->) f [Member|[]]
    sy pl Plan rc code it.
  injection Member as <-.
  rewrite twin_lower in Plan. injection Plan as <-.
  unfold certify_full, explain_full. rewrite twin_selected.
  destruct (read_form rc); reflexivity.
Qed.

Lemma full_declines_one : declines overlays certify_full.
Proof.
  intros md Valid (x & d & w & y & fs & ->) f [Member|[]] sy pl Plan rc code it.
  injection Member as <-.
  rewrite over_lower in Plan by exact Valid. injection Plan as <-.
  unfold certify_full, explain_full. rewrite over_selected.
  destruct (read_form rc); reflexivity.
Qed.

Lemma half_or_one : certifies (fun md => half_words md \/ overlays md) certify_writes.
Proof.
  intros md Valid Shape. apply writes_certified; [assumption|].
  destruct Shape as [(x & d & y & side & ws & Fits & Apart & Shape)|Over].
  - left. exists x,d,y,(Some side),ws. now repeat split.
  - now right.
Qed.

Theorem all_writes_certified : certifies all_writes certify_all_writes.
Proof.
  apply certified_choice; [exact full_writes_certified|exact half_or_one|].
  intros md Valid [Half|One].
  - exact (full_declines_half md Valid Half).
  - exact (full_declines_one md Valid One).
Qed.

Lemma single_write_function md :
  all_writes md ->
  exists f, md = [IFunc f] /\ forall sy, module_thunk_calls sy md = [].
Proof.
  intros [(x & d & y & n & m & a & b & steps & _ & _ & _ & ->)|
    [(x & d & y & side & ws & _ & _ & ->)|(x & d & w & y & fs & ->)]].
  - eexists. split; [reflexivity|intro sy; apply write_no_thunks].
  - eexists. split; [reflexivity|intro sy; apply twin_no_thunks].
  - eexists. split; [reflexivity|intro sy; apply over_no_thunks].
Qed.


(** ## From unchecked input to a safe native entry

    A function first writes a word through its argument.
    It writes another word at a signed displacement and
    can keep writing to either address. A check can
    fail at runtime, even on the first write. The
    theorem requires no assumption about the size of
    the caller's object. *)

Lemma ordinary_write_family mode x d es :
  all_writes (optimized_stores mode x d es) ->
  certified_compilation certify_all_writes mode (ordinary_source x d es).
Proof.
  intro Shape.
  destruct (ordinary_pipeline mode x d es) as (Final & Valid & Compile).
  destruct (single_write_function _ Shape) as (f & One & Empty).
  rewrite One in Final,Valid,Compile,Shape,Empty.
  eapply compile_certified with (f := f).
  - exact all_writes_certified.
  - exact Shape.
  - apply ordinary_valid.
  - exact Final.
  - exact Valid.
  - exact Compile.
  - apply Empty.
Qed.

Theorem all_word_pairs_lowering mode x d y ws :
  -2147483648 <= d <= 2147483647 ->
  certified_compilation certify_all_writes mode (twin_source x d y ws).
Proof.
  intro Fits. apply ordinary_write_family. now apply all_write_modes.
Qed.

Corollary all_word_pairs_checked mode x d y ws :
  -2147483648 <= d <= 2147483647 ->
  check_compilation certify_all_writes mode (twin_source x d y ws) = Some true.
Proof.
  intro Fits. apply certified_trial. now apply all_word_pairs_lowering.
Qed.

Corollary all_word_pairs_safe mode x d y ws :
  -2147483648 <= d <= 2147483647 ->
  exists ps f it code,
    final_module mode (twin_source x d y ws) = Some [IFunc f] /\
    compile_allocated_checks mode (twin_source x d y ws) = Pieces ps /\
    force_pieces ps = Some (single_output code) /\
    function_interface (module_symbols [IFunc f]) f = Some it /\
    safe_entry (module_symbols [IFunc f]) f it code.
Proof.
  intro Fits. exact (compiled_entry _ _ _ (all_word_pairs_lowering mode x d y ws Fits)).
Qed.

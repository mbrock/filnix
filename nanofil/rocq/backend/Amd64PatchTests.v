(** We run the certificate producer and the checker
    together. We also let a producer describe stores
    that the IR validator would reject. A proposed
    row cannot authorize a store outside the span
    established by the actual instructions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Machine
  Amd64AuditClaims Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64ByteFamily
  Amd64EmitSafety Amd64EmitBounds Amd64EmitPair
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64PatchEntry Amd64PatchStore Amd64PatchPath
  Amd64PatchCertificate Amd64EmitValidate Amd64AuditExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition patch_trial n x fs :=
  let md := patch_module n x fs in
  let f := patch_function n x fs in
  option_map (check_explanation (module_symbols md) f)
    (emit_explained certify_patch md f).

Theorem patch_trial_succeeds n x fs :
  valid (patch_module n x fs) = Some true -> n <= 2147483647 ->
  patch_trial n x fs = Some true.
Proof.
  intros Valid Size.
  assert (Shape : patches (patch_module n x fs)) by (now exists n,x,fs).
  destruct (explained_total _ _ patches_certified _ Valid Shape (patch_function n x fs)
    (or_introl eq_refl)) as (out & Compiled & _ & Checked).
  unfold patch_trial. rewrite Compiled. exact (f_equal (@Some bool) Checked).
Qed.

Example patch_mixed :
  patch_trial 8 0 patch_examples = Some true /\
  patch_trial 2147483647 (2^53) [Field LongField 2147483639 (-1)] = Some true.
Proof. vm_compute. now split. Qed.

Example patch_refusals :
  patch_trial 8 0 [Field HalfField 7 0] = Some false /\
  patch_trial 8 0 [Field ByteField (-1) 0] = Some false /\
  patch_trial 7 0 [] = Some false /\
  patch_trial (2^31) 0 [] = None.
Proof. vm_compute. repeat split. Qed.

(** ## Changing just the listing

    We keep the explanation fixed and change one
    instruction at a time. An inverted borrow branch
    loses the guard. Replacing the store with one of
    the same width and a different value remains safe
    even though it changes what the function does. *)

Definition patch_edit pc replacement :=
  let fs := [Field ByteField 7 255] in
  let md := patch_module 8 0 fs in
  let f := patch_function 8 0 fs in
  option_map (fun out =>
    check_explanation (module_symbols md) f
      (Explained (at_line (listing out) pc replacement) (proposed out)))
    (emit_explained certify_patch md f).

Example patch_mutations :
  patch_edit 22 (ins0 "jae" [sym (patch_failure 8)]) = Some false /\
  patch_edit 28 (ins "lea" "q" [mem 8 "r10"; reg "rax"]) = Some false /\
  patch_edit 29 (ins "mov" "w" [imm 0; mem 0 "rax"]) = Some false /\
  patch_edit 29 (ins "mov" "b" [imm 0; mem 0 "rax"]) = Some true.
Proof. vm_compute. repeat split. Qed.

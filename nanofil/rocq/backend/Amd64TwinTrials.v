(** The checker reads the listing returned by the
    ordinary compiler. We test the case where the two
    pointers coincide and the cases where the optimizer
    keeps the upper or lower bound. We also try modes
    that can change the number or width of the checks. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64BufferModule
  Amd64AuditInterface Amd64AuditSafety Amd64ByteFamily
  Amd64Patch Amd64Overlay Amd64OverlayValid Amd64OverlayInsert
  Amd64OverlayPipeline Amd64OverlayFinal Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayCertificate Amd64EmitSafety Amd64EmitChoice
  Amd64TwinWords Amd64TwinFinal Amd64TwinCertificate Amd64TwinCompiler Amd64EmitTrial.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition write_result mode x d y ws :=
  check_compilation certify_writes mode (twin_source x d y ws).

Theorem writes_checked mode x d y ws :
  original_widths mode -> -2147483648 <= d <= 2147483647 ->
  write_result mode x d y ws = Some true.
Proof.
  intros Mode Fits. exact (certified_trial _ _ _ (word_pair_lowering mode x d y ws Mode Fits)).
Qed.

Example covered_cases :
  write_result CMCombined 1 4 2 alternate_words = Some true /\
  write_result CMHalf 1 (-4) 2 alternate_words = Some true /\
  write_result CMHull 1 0 2 alternate_words = Some true /\
  write_result CMExtended 1 (-2147483648) (2^53) [] = Some true /\
  write_result CMRenew 1 2147483647 2 [] = Some true.
Proof. vm_compute. repeat split. Qed.

(** When a certificate producer does not recognize the
    plan, it returns no table. It can also propose rows
    that the checker refuses. The last case steps outside
    the immediate range of the address calculation. *)
Example limits_of_two_checks :
  write_result CMReference 1 4 2 [] = Some true /\
  write_result CMReference 1 4 2 alternate_words = None /\
  write_result CMSchedule 1 4 2 alternate_words = None /\
  write_result CMCombined 1 2147483648 2 alternate_words = Some false.
Proof. vm_compute. repeat split. Qed.

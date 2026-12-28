(** We run the certificate producer on unchecked
    input, then change individual instructions in
    the emitted listing. The tests separate what
    the safety checker learns about the addresses
    from what a behavior proof must say about the
    values at those addresses. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64BufferModule
  Amd64AuditInterface Amd64AuditSafety Amd64ByteFamily
  Amd64Patch Amd64Overlay Amd64EmitSafety Amd64EmitChoice Amd64EmitTrial
  Amd64TwinWords Amd64Relay Amd64RelayValid Amd64RelayFinal Amd64RelayFuse
  Amd64RelayLayout Amd64RelayCode Amd64RelayCertificate
  Amd64RelayCompiler Amd64RelayBody Amd64EmitReuse Amd64AuditExamples Amd64AuditDecode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_result mode d ws :=
  check_compilation certify_relay mode (relay_source d ws).

Example relay_results :
  relay_result CMCombined 1 [Base] = Some true /\
  relay_result CMGetter (-2147483648) [Base;Derived] = Some true /\
  relay_result CMHull 2147483647 [Derived;Derived] = Some true /\
  relay_result CMExtended 0 [] = Some true /\
  relay_result CMCombined 0 [Base] = Some true.
Proof. vm_compute. repeat split. Qed.

Definition relay_edit pc l :=
  let f := relay_program 1 [Base] in
  let code := relay_listing false 1 (Some Upper) [Base] in
  check_listing certify_relay f (at_line code pc l).

Definition test_flags_mask m := ins "test" "b" [imm m;mem (-2) "rcx"].

Example relay_flags :
  relay_edit 46 (test_flags_mask 6) = Some true /\
  relay_edit 46 (test_flags_mask 2) = Some false /\
  relay_edit 46 (test_flags_mask 4) = Some false.
Proof. vm_compute. repeat split. Qed.

Example relay_reload_root :
  relay_edit 40 (ins "mov" "q" [mem (-56) "rbp";reg "rcx"]) = Some true /\
  relay_edit 40 (ins "mov" "q" [mem (-48) "rbp";reg "rcx"]) = Some false.
Proof. vm_compute. split; reflexivity. Qed.

Example relay_store_range :
  relay_edit 49 (address_line HRbx 0) = Some true /\
  relay_edit 49 (address_line HRbx 8) = Some false /\
  relay_edit 49 (address_line HRbx (-1)) = Some false.
Proof. vm_compute. repeat split. Qed.

(** The checker allows a store of the counter
    instead of the loaded word. That changes
    the payload while using the same permission. *)
Example wrong_relay_value :
  relay_edit 48 (data_line Write HR10) = Some true /\
  relay_edit 48 (data_line Write HR12) = Some true.
Proof. vm_compute. split; reflexivity. Qed.

(** We run the ordinary compiler and check its actual
    output in every mode. A separate example uses three
    different check widths and repeats a store with and
    without a new check. We then change the size operand
    and a branch in the assembly. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Machine
  Amd64AuditClaims Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64ByteFamily
  Amd64EmitSafety Amd64EmitBounds Amd64EmitPair
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64PatchEntry Amd64PatchStore Amd64PatchPath Amd64PatchCertificate
  Amd64EmitBuffer Amd64EmitValidate Amd64Compiled Amd64BufferModule
  Amd64Overlay Amd64OverlayFinal Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayCode Amd64OverlayTable Amd64Access Amd64TwinWords Amd64TwinValid Amd64TwinFuse
  Amd64TwinPlan Amd64TwinBlocks Amd64TwinLayout Amd64TwinBody Amd64TwinCode
  Amd64TwinEntry Amd64TwinStores Amd64TwinTable Amd64TwinCertificate
  Amd64WriteChecks Amd64WriteFuse Amd64WritePlan Amd64WriteBlocks Amd64WriteLayout
  Amd64WriteBody Amd64WriteContext Amd64WriteKinds Amd64WriteCode Amd64WriteTable
  Amd64WriteCertificate Amd64WriteCompiler Amd64EmitTrial Amd64TwinTrials Amd64TwinTests
  Amd64AuditExamples Checks Compile.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition write_modes :=
  [CMReference;CMReuse;CMRenew;CMGuard;CMHoist;CMSchedule;
   CMHalf;CMForward;CMCombined;CMHull;CMGetter;CMExtended].

Lemma includes_each_mode mode : In mode write_modes.
Proof. destruct mode; unfold write_modes; repeat (first [now left|right]). Qed.

Definition ordinary_result mode d ws :=
  check_compilation certify_all_writes mode (twin_source 1 d 2 ws).

Example across_all_modes :
  map (fun mode => ordinary_result mode 4 alternate_words) write_modes =
    repeat (Some true) (List.length write_modes).
Proof. vm_compute. reflexivity. Qed.

(** The first scheduled check looks ahead to the end of
    the second word. The first store still writes eight
    bytes. The next check renews permission at the other
    address before writing there. *)
Example scheduled_two_widths :
  final_module CMSchedule (twin_source 1 4 2 alternate_words) =
    Some (write_module 1 4 2 12 8 BeforeUse (FromEarlier (TAtom "chk0"))
      (map (Action false) alternate_words)).
Proof. vm_compute. reflexivity. Qed.

Example write_boundaries :
  ordinary_result CMReference 0 [] = Some true /\
  ordinary_result CMReference 0 [(Derived,40)] = Some true /\
  ordinary_result CMReference 0 alternate_words = Some true /\
  ordinary_result CMSchedule (-2147483648) heavy_derived = Some true /\
  ordinary_result CMSchedule 2147483647 [(Base,0)] = Some true /\
  ordinary_result CMCombined 2147483648 alternate_words = Some false.
Proof. vm_compute. repeat split. Qed.

Definition alternating_checks :=
  [Action false (Base,3); Action true (Derived,2^48);
   Action false (Derived,4); Action true (Base,5)].

Definition three_widths := write_function 1 4 2 12 24 AtStore AtStore alternating_checks.
Definition three_guards := emit_explained certify_all_writes [IFunc three_widths] three_widths.

Example mixed_checks :
  valid [IFunc three_widths] = Some true /\
  List.length (write_kinds 12 24 alternating_checks) = 3%nat /\
  option_map (check_explanation (module_symbols [IFunc three_widths]) three_widths)
    three_guards = Some true.
Proof. vm_compute. repeat split. Qed.


(** Both original widths must still be present in
    the emitted checks. The checker also follows the
    branch to its actual destination. A branch to a
    missing handler has no row to justify it. *)

Definition edit_guards pc replacement :=
  option_map (fun out => check_explanation (module_symbols [IFunc three_widths]) three_widths
    (Explained (at_line (listing out) pc replacement) (proposed out))) three_guards.

Example width_mutations :
  edit_guards 21 (ins "sub" "q" [imm 12;reg "rdx"]) = Some true /\
  edit_guards 21 (ins "sub" "q" [imm 8;reg "rdx"]) = Some false /\
  edit_guards 36 (ins "sub" "q" [imm 24;reg "rdx"]) = Some true /\
  edit_guards 36 (ins "sub" "q" [imm 12;reg "rdx"]) = Some false /\
  edit_guards 37 (ins0 "jb" [sym (patch_failure 16)]) = Some false.
Proof. vm_compute. repeat split. Qed.

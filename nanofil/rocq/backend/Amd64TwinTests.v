(** The checker must reject a half check that tests the
    wrong bound even if a producer supplies all its rows.
    We compile the invalid IR directly to test the audit
    independently of the IR validation that normally
    precedes emission. *)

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
  Amd64AuditExamples Amd64EmitReuse Amd64TwinWeights Checks Compile.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition twin_out d side ws :=
  emit_explained certify_twin (twin_module 1 d 2 side ws) (twin_function 1 d 2 side ws).

Definition twin_trial d side ws :=
  option_map (check_explanation (module_symbols (twin_module 1 d 2 side ws))
    (twin_function 1 d 2 side ws)) (twin_out d side ws).

Definition heavy_derived := [(Base,0);(Derived,1);(Derived,2);(Derived,2^48)].

Example tests_both_bounds :
  twin_trial 1 (Some Upper) alternate_words = Some true /\
  twin_trial 1 (Some Lower) alternate_words = Some false /\
  twin_trial (-1) (Some Upper) [] = Some false /\
  twin_trial (-1) (Some Lower) [] = Some true.
Proof. vm_compute. repeat split. Qed.

Example tests_every_layout :
  addresses None [(Base,5)] = InlineAddress /\
  twin_trial 2147483647 None [(Base,5)] = Some true /\
  addresses (Some Upper) [] = InPlace /\
  twin_trial 2147483647 (Some Upper) [] = Some true /\
  addresses (Some Lower) alternate_words = Separate Base /\
  twin_trial (-2147483648) (Some Lower) alternate_words = Some true /\
  addresses None heavy_derived = Separate Derived /\
  twin_trial (-2147483648) None heavy_derived = Some true.
Proof. vm_compute. repeat split. Qed.


(** ## Editing one instruction

    At offset four the first word supplies the lower
    bound. The upper test still needs the object's end
    and the correct size. Each edit uses the actual
    producer's original rows. *)

Definition twin_edit pc replacement :=
  let f := twin_function 1 4 2 (Some Upper) alternate_words in
  option_map (fun out => check_explanation (module_symbols [IFunc f]) f
    (Explained (at_line (listing out) pc replacement) (proposed out)))
    (twin_out 4 (Some Upper) alternate_words).

Example guarded_mutations :
  twin_edit 28 (ins "lea" "q" [mem 5 "r10";reg "r11"]) = Some false /\
  twin_edit 30 (ins "mov" "q" [mem (-8) "rbp";reg "rcx"]) = Some false /\
  twin_edit 32 (ins "sub" "q" [imm 4;reg "rdx"]) = Some false /\
  twin_edit 35 (ins0 "jb" [sym (patch_failure 8)]) = Some false /\
  twin_edit 38 (ins "mov" "q" [imm 99;mem 0 "rax"]) = Some true.
Proof. vm_compute. repeat split. Qed.

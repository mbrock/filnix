(** We read the four bytes just before a checked pointer.
    The two checks cover bytes zero through three and
    twelve through fifteen of the same object. Neither
    check alone covers the read at offset eight.

    We use the ordinary allocation of [hull_load]. The
    [[validator]] translates both ranges to offsets from
    the second pointer. The cursor checker finds the
    corresponding machine facts at the address setup. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64AuditWorld Amd64AuditClaims Amd64AuditABIRun Amd64AuditInterface
  Amd64AuditSelected Amd64AuditCompiler Amd64AuditExamples Amd64AuditSafety
  Amd64ReusedExamples Amd64CursorPermission Amd64CursorTransfer Amd64CursorRules
  Amd64CursorSuggest Amd64CursorAudit Amd64CursorEntry Amd64CursorScan Amd64CursorFile
  Amd64Location Amd64LocationChoice Amd64Compiled.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition hull_ir := [IFunc hull_load].
Definition hull_symbols := module_symbols hull_ir.
Definition hull_code :=
  match item_code_allocated hull_symbols (IFunc hull_load) with
  | Some code => code
  | None => []
  end.

Definition hull_piece code := [[code]; []; [EmitModule.end_lines]].
Definition hull_fact := mkFact (TAtom "r") (Tmp (TAtom "v")) 0 4 Write 1.
Definition hull_ranges := [(-12,-8,Write);(0,4,Write)].
Definition hull_rule :=
  SpanRule 43 (TAtom "v") (PmReg HR10) 32 hull_fact hull_ranges (-4) 4 Read 1.

Definition hull_rules :=
  match lower_function hull_symbols hull_load with
  | Some pl =>
      match cursor_emitter hull_symbols hull_load pl with
      | Some (Amd64NativeReuseSetup.ReuseAllocated rc) =>
          cursor_rules hull_symbols hull_ir hull_load pl rc
      | _ => []
      end
  | None => []
  end.

Example actual_hull :
  valid hull_ir = Some true /\
  force_pieces (module_code_allocated hull_ir) = Some (hull_piece hull_code) /\
  hull_rules = [hull_rule].
Proof. vm_compute. repeat split. Qed.

Example combines_guards :
  check_piece 3 hull_symbols (IFunc hull_load) [hull_code] = false /\
  cursor_output 3 hull_ir (hull_piece hull_code) = inl [0%nat].
Proof. vm_compute. now split. Qed.

Theorem hull_safe :
  exists spec, function_interface hull_symbols hull_load = Some spec /\
    safe_entry hull_symbols hull_load spec (output_lines (hull_piece hull_code)).
Proof.
  destruct (cursor_entries _ _ _ _ (proj2 combines_guards) 0%nat hull_load eq_refl)
    as (spec & code & Spec & _ & _ & _ & File & _).
  exists spec. exact (conj Spec (entry_permissions _ _ _ _ Spec File)).
Qed.

(** ## Changing one instruction

    The attempted address must match the new claim.
    A wrong displacement can move the read outside both
    checked ranges. A change to the second pointer can
    invalidate the translation from the first range. *)

Definition hull_test code :=
  match function_interface hull_symbols hull_load with
  | Some spec => cursor_entry 3 hull_ir (SelectedEntry hull_load spec code code)
  | None => false
  end.

Example changed_address :
  hull_test hull_code = true /\
  hull_test (at_line hull_code 43 (ins "lea" "q" [mem (-16) "r10";reg "rax"])) = false /\
  hull_test (at_line hull_code 28 (ins "add" "q" [imm 13;reg "r10"])) = false.
Proof. vm_compute. repeat split. Qed.

Example corrupted_capability :
  hull_test (at_line hull_code 12 (ins "mov" "q" [reg "rdx";mem (-32) "rbp"])) = false.
Proof. vm_compute. reflexivity. Qed.

(** We replace the second store with a label. A new
    branch reaches the address calculation there without
    executing the guard for the upper endpoint. *)

Definition skip_upper_guard :=
  at_line (at_line hull_code 42 (label ".Lhull_load.skip")) 29
    (ins0 "jmp" [sym ".Lhull_load.skip"]).

Example missing_endpoint : hull_test skip_upper_guard = false.
Proof. vm_compute. reflexivity. Qed.

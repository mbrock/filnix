(** We enter the third function of the compiler's complete
    assembly output. Its first two neighbors contribute
    hundreds of lines, including branches and access failure
    blocks. We prove that every visit stays in the third
    function and compare every run with the function alone. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Abi Layout Checks Amd64Word Amd64Memory
  Amd64Machine Amd64Flow Amd64Poll Amd64Procedure Amd64ProcedureLoop
  Amd64LoopAttempt Amd64ProcedureExtended Amd64AuditWorld Amd64AuditABIRun
  Amd64AuditX87 Amd64AuditInterface Amd64AuditCompiler Amd64AuditPiece Amd64AuditModule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The compiler's choice of entry

    The procedure takes two pointers. The first lower
    bound arrives in RCX and the second in R9. We recover
    those registers and the symbol from the compiled IR. *)

Definition extended_output :=
  match compile_audited 2 CMCombined unchecked_extended with
  | Some (_,outputs) => outputs
  | None => []
  end.

Definition extended_lines := output_lines extended_output.
Definition extended_prefix := lines_before extended_output 2.
Definition reuse_bounds := CallBounds 88 [RCX;R9].

Local Definition third_interface md :=
  match nth_error md 2 with
  | Some (IFunc f) =>
      option_map (fun spec => (symbol spec,bounds spec))
        (function_interface (module_symbols md) f)
  | _ => None
  end.

Local Lemma third_accepted :
  match compile_audited 2 CMCombined unchecked_extended with
  | Some (md,outputs) =>
      third_interface md = Some (extended_entry true,reuse_bounds) /\
      nth_error outputs 2 = Some [extended_code true] /\
      List.length (lines_before outputs 2) = 323 /\ List.length (extended_code true) = 167
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

(** ## Every entry into the third function

    The theorem covers every possible choice of registers,
    memory and undefined flags. The two procedure contracts
    specify what callers must supply for the memory and x87
    guarantees. The range and trace statements hold without
    those assumptions. *)

Section Entry.
Local Opaque compile_audited extended_code.

Theorem third_procedure :
  procedure_abi reuse_bounds extended_lines (extended_entry true) /\
  procedure_x87 1 [poll_helper] extended_lines (extended_entry true) /\
  (forall rt hs s n pc v, arrives rt hs (extended_entry true) extended_lines s n pc v ->
    323 <= pc < 490) /\
  (forall fuel rt hs s, run_loop fuel rt hs (extended_entry true) extended_lines s =
    shifted_result extended_prefix (run_loop fuel rt (piece_choices extended_prefix hs)
      (extended_entry true) (extended_code true) s)).
Proof.
  pose proof third_accepted as Accepted.
  unfold extended_lines, extended_prefix, extended_output.
  destruct (compile_audited 2 CMCombined unchecked_extended) as [[md outputs]|] eqn:Build;
    [|contradiction].
  destruct Accepted as (InterfaceOf & Piece & Offset & Size).
  unfold third_interface in InterfaceOf.
  destruct (nth_error md 2) as [[f| | |]|] eqn:At; [|discriminate InterfaceOf..].
  destruct (compile_module_entries _ _ _ _ _ Build _ _ At)
    as (spec & code & Found & Part & Confined & Runs & ABI & Stack).
  rewrite Found in InterfaceOf. injection InterfaceOf as Symbol Bounds.
  rewrite Piece in Part.
  assert (Same : extended_code true = code).
  { exact (f_equal (fun part : option (list (list line)) =>
      match part with Some (first :: _) => first | _ => [] end) Part). }
  subst code.
  rewrite Symbol,Bounds in ABI. rewrite Symbol in Stack,Confined,Runs.
  split; [exact ABI|]. split; [exact Stack|]. split.
  - intros rt hs s n pc v Visit. rewrite (output_slice _ _ _ Piece) in Visit.
    destruct (Confined _ _ _ _ _ _ Visit) as (off & -> & Inside & _). lia.
  - rewrite (output_slice _ _ _ Piece). exact Runs.
Qed.
End Entry.

(** ## A return and a denial

    We start the runner at the third entry in the complete
    assembly file. Its first write places a constant in the
    source object. The next load reads back the constant.
    If the destination is one byte too short, the reporter
    sees the original destination contents. *)

Example third_returns hs :
  let s := extended_machine extended_source false 8210 12306 in
  match run_loop 100 extended_linkage hs (extended_entry true) extended_lines s with
  | Some (Returned address,t,trace) =>
      extended_events extended_lines s trace = extended_first ++ extended_last extended_literal /\
      extended_contents (bytes t) extended_literal extended_literal /\
      extended_return address t 71 /\ x87 t = []
  | _ => False
  end.
Proof.
  destruct third_procedure as (_ & _ & _ & Runs).
  cbv zeta. rewrite Runs. vm_compute. repeat split.
Qed.

Example third_denied hs :
  let s := extended_machine extended_source false 8210 12305 in
  match run_loop 100 extended_linkage hs (extended_entry true) extended_lines s with
  | Some (AccessFailure,t,trace) =>
      extended_events extended_lines s trace = extended_first /\
      extended_contents (bytes t) extended_literal extended_target /\
      extended_report t 12296 12288 49216 49152 /\ x87 t = []
  | _ => False
  end.
Proof.
  destruct third_procedure as (_ & _ & _ & Runs).
  cbv zeta. rewrite Runs. vm_compute. repeat split.
Qed.

(** ## Crossing a boundary

    The procedure check rejects a branch with no local
    target even when another piece supplies that target.
    The module check also rejects a second definition of
    an otherwise valid entry symbol. *)

Example cannot_jump_to_neighbor :
  let first := [label "first";ins0 "jmp" [sym "next"]] in
  let second := [label "next";ins0 "ret" []] in
  audit_x87 2 1 [] first "first" = false /\
  audit_x87 2 1 [] (first ++ second) "first" = true.
Proof. vm_compute. split; reflexivity. Qed.

Example duplicate_entry_rejected :
  match compile_audited 2 CMCombined unchecked_extended with
  | Some (md,outputs) =>
      let changed := outputs ++ [[[label (extended_entry true)]]] in
      check_functions 2 (module_symbols md) md changed = true /\
      audit_output 2 md changed = false
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

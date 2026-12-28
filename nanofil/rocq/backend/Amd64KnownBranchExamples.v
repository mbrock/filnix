(** A known zero can stop the machine before a header
    read. We check that the memory audit accepts this
    code and still refuses a path around the test. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64KnownBranch Amd64AuditABIRun PizlonateEvidenceProof Checks Compile Amd64AuditCompiler Amd64AuditReport.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The untaken edge

    The procedure receives no pointers. A header read
    would need a capability that the caller did not
    supply. On every visit the jump skips that read. *)

Definition empty_check initial lower extra :=
  [label "check"; ins "mov" "q" [imm initial; reg "rcx"];
   ins "test" "q" [reg lower;reg lower]] ++ extra ++
  [ins0 "jz" [sym "end"]; ins "mov" "q" [mem (-16) "rcx";reg "rax"];
   label "end"; ins0 "ret" []].

Definition check_code := empty_check 0 "rcx" [].
Definition no_arguments := CallBounds 8 [].
Definition check_context := mkCtx "check" nm_empty nm_empty 0 0 nm_empty.

Example audit_after_prediction :
  plain_abi 2 no_arguments check_code "check" check_context = false /\
  audit_abi 2 no_arguments check_code "check" check_context = true /\
  procedure_abi no_arguments check_code "check".
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  apply (audit_abi_sound 2 _ _ _ check_context). vm_compute. reflexivity.
Qed.

Theorem no_header_read rt hs s n v :
  ~ arrives rt hs "check" check_code s n 4 v.
Proof.
  intro Visit.
  destruct (arrives_predecessor _ _ _ _ _ _ 3 v "jz" None [sym "end"] Visit eq_refl)
    as (k & u & _ & Before & Step).
  destruct (prediction_step _ _ _ _ _ _ _ _ (ins0 "jz" [sym "end"]) "end"
    Before eq_refl eq_refl) as [_ Taken].
  unfold ins0 in Taken. congruence.
Qed.

(** ## Changes to the incoming paths

    An intervening label could admit a second path with
    a different value of the zero flag. A branch straight
    to the read bypasses the zero test altogether. *)

Example altered_checks :
  let accepts code := audit_abi 2 no_arguments code "check" check_context in
  accepts (empty_check 1 "rcx" []) = false /\
  accepts (empty_check 0 "rax" []) = false /\
  accepts (empty_check 0 "rcx" [label "other"]) = false /\
  accepts (empty_check 0 "rcx" [ins "test" "q" [reg "rax";reg "rax"]]) = false /\
  accepts ([label "check";ins0 "jz" [sym "bypass"]] ++
           firstn 3 (tl check_code) ++ [label "bypass"] ++ skipn 4 check_code) = false.
Proof. vm_compute. repeat split. Qed.

(** ## The compiler's own failure path

    The weak function asks for a word at the integer
    address sixteen. It has no pointer argument. The
    machine reaches neither the header nor the payload
    read, whatever the entry state. *)

Definition integer_source := PizlonateProof.enc_umodule [UIFunc
  (mkUFunc (TAtom "f") (TAtom "weak") (RClass W) []
    [mkUBlock (TAtom "start") []
      [ULoad (TAtom "v") W (LdNarrow Sw) (Const 16)]
      ir{ ret %"v" }])].

Definition integer_report := compile_report 2 CMCombined integer_source.
Definition integer_code :=
  match integer_report with
  | AcceptedAssembly _ outputs => output_lines outputs
  | _ => []
  end.

Example checked_integer :
  (exists md outputs, integer_report = AcceptedAssembly md outputs) /\
  nth_error integer_code 18 = Some (ins "mov" "q" [mem (-16) "rcx";reg "rdx"]) /\
  nth_error integer_code 23 = Some (ins "mov" "l" [mem 0 "rax";reg "r10d"]).
Proof.
  split; [eexists; eexists; vm_compute; reflexivity|]. vm_compute. split; reflexivity.
Qed.

Theorem no_integer_access rt hs s n pc v :
  pc = 18%nat \/ pc = 23%nat ->
  ~ arrives rt hs "pizlonatedFIP2_f" integer_code s n pc v.
Proof.
  intros [->| ->]; apply skipped_unreachable; vm_compute; reflexivity.
Qed.

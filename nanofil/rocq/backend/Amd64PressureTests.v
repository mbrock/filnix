(** We change one spill in real compiler output. The
    load reads the fourth byte of the word. The machine
    then saves that byte at a frame offset and later
    reloads four bytes from the same place.

    We ask the safety checker and the result checker
    about each change. An answer of [(true,false)]
    means that the assembly remains safe but the proof
    of the requested result fails. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step
  Amd64AuditState Amd64AuditClaims Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditExamples Amd64ByteFamily Amd64ByteCertificate
  Amd64Readback Amd64ReadbackCheck Amd64ReadbackRun
  Amd64LocationPressure Amd64LocationSpills Amd64PressureReadback.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition spill_verdict code :=
  let table := infer_table 2 code byte_entry starts weaker
    (abi_transfer pressure_bounds code byte_context) common in
  let query := spilled_query 3 in
  let phases := infer_table 2 code byte_entry Waiting phase_eqb
    (readback_transfer query table) (fun x _ => x) in
  (abi_table pressure_bounds code byte_entry byte_context table,
   check_readback pressure_bounds code byte_entry byte_context query 305419896 table phases).

(** ## Moving the result

    The second block no longer needs the displaced
    pointer after the load. We can reuse its slot if
    the reload follows the change. *)

Definition change_spill src save restore :=
  let code := at_line pressure_code 48 (ins "mov" "q" [reg src;mem save "rbp"]) in
  at_line code 57 (ins "mov" "l" [mem restore "rbp";reg "edx"]).

Example consistent_moves :
  spill_verdict pressure_code = (true,true) /\
  spill_verdict (change_spill "rax" (-24) (-24)) = (true,true).
Proof. vm_compute. now split. Qed.

Example wrong_source_or_slot :
  spill_verdict (change_spill "r10" (-8) (-8)) = (true,false) /\
  spill_verdict (change_spill "rax" (-8) (-24)) = (true,false) /\
  spill_verdict (change_spill "rax" (-8) (-6)) = (true,false).
Proof. vm_compute. now repeat split. Qed.

(** ## Intervening instructions

    Once we spill the result, clearing the source
    register is harmless. Writing to the spill or
    overwriting the final result register can change
    the return value. *)

Example clear_source :
  spill_verdict (at_line pressure_code 49 (ins "xor" "l" [reg "eax";reg "eax"])) = (true,true).
Proof. vm_compute. reflexivity. Qed.

Example clobber_spill :
  spill_verdict (at_line pressure_code 49 (ins "mov" "q" [reg "r10";mem (-8) "rbp"])) =
    (true,false).
Proof. vm_compute. reflexivity. Qed.

Definition after_clear dst :=
  firstn 59 pressure_code ++ [ins "mov" "l" [imm 1;reg dst]] ++ skipn 59 pressure_code.

Example clobber_result :
  spill_verdict (after_clear "r10d") = (true,true) /\
  spill_verdict (after_clear "edx") = (true,false) /\
  spill_verdict (after_clear "eax") = (true,false).
Proof. vm_compute. now repeat split. Qed.

(** The frame write before the load is allowed only
    inside the caller's stack allowance. At offset
    eight it would overwrite the return address. *)

Example overwrite_return :
  spill_verdict (at_line pressure_code 44 (ins "mov" "q" [reg "rax";mem 8 "rbp"])) =
    (false,false).
Proof. vm_compute. reflexivity. Qed.

(** The displaced address is already in RAX when
    the machine saves it. A redundant read at that
    address is safe, but changes the object trace. *)

Example extra_payload_read :
  spill_verdict (at_line pressure_code 44 (ins "movzb" "l" [mem 0 "rax";reg "eax"])) =
    (true,false).
Proof. vm_compute. reflexivity. Qed.

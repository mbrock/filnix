(** We change a procedure one instruction at a time and
    ask the checker which line first lacks evidence. An
    edit in a [[check]] can leave the instructions readable
    but remove the reason for trusting the following store.

    The report includes the source position of the original
    store. Changing its address instead changes the displayed
    assembly at that position as well. *)

From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm Plan Layout Regs Amd64CompiledExamples
  Amd64HalfReachExamples Amd64ProcedureExamples Amd64ProcedureLoopCount
  Amd64ProcedureLoopIR Amd64NativeLoopEntry Amd64RawAuthorityExamples
  Amd64ReuseAgreement Amd64NativeReuseExample Amd64StaticUsesReport Amd64AuditDiagnostic
  Amd64AuditExplain Amd64AuditExamples Amd64AuditControl Amd64AuditControlExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The loop store

    The function writes through a pointer that the caller
    supplied. We compare the original procedure with a
    version that changes the header mask and another that
    changes the store address. *)

Definition explain_count code :=
  explain_audit repeat_module 0 2 one_root code repeat_entry count_context.

Definition weakened_mask := at_line repeat_code 35 (ins "test" "b" [imm 4;mem (-2) "rcx"]).
Definition changed_store := at_line repeat_code 37 (ins "mov" "q" [reg "rbx";mem 8 "rbp"]).
Definition shifted_root := at_line repeat_code 20 (ins "mov" "q" [reg "rdx";mem (-48) "rbp"]).

Local Definition at_transfer pc b k tag start offset current original :=
  Some (RejectedLine pc RejectedTransfer,
    Some (DiagnosticContext (Some (rendered_line current))
      (Some (b,k,tag,start,offset,rendered_line original)))).

Example explain_count_changes :
  let store := ins "mov" "q" [reg "rbx";mem 0 "rax"] in
  let header := ins "mov" "q" [mem (-16) "rcx";reg "rdx"] in
  explain_count repeat_code = None /\
  explain_count weakened_mask = at_transfer 37 1 1 "check" 24 13 store store /\
  explain_count changed_store =
    at_transfer 37 1 1 "check" 24 13 (ins "mov" "q" [reg "rbx";mem 8 "rbp"]) store /\
  explain_count shifted_root = at_transfer 30 1 1 "check" 24 6 header header.
Proof. vm_compute. repeat split. Qed.

(** ## A missing comparison and a reused range

    The second load in the backward read needs the lower
    comparison. In the byte reader the earlier check covers
    eight bytes. The last of those bytes still passes, while
    the next byte fails at the load. *)

Example explain_lower :
  let load := ins "mov" "q" [mem 0 "rax";reg "r10"] in
  let changed := at_line read_back_code 29 (ins "mov" "q" [reg "rax";reg "rax"]) in
  explain_audit reads_module 0 2 one_root changed read_back_entry (rc_cx read_context) =
    at_transfer 32 0 4 "lower" 26 6 load load.
Proof. vm_compute. reflexivity. Qed.

Definition explain_byte d :=
  explain_audit byte_module 0 2 one_root (displaced_byte d) byte_entry byte_context.

Example explain_displacement :
  let load := ins "movzb" "l" [mem 0 "rax";reg "r10d"] in
  explain_byte 7 = None /\
  explain_byte 8 = at_transfer 31 1 1 "reused" 30 1 load load.
Proof. vm_compute. repeat split. Qed.

(** ## An unfinished table

    In the sample loop one pass leaves an overly strong
    fact at the exit. A second pass weakens that fact and
    the same control edges pass the check. *)

Definition explain_loop rounds :=
  diagnose_control sample_loop "start" true drop_input track_transfer
    (infer_table rounds sample_loop "start" true drop_input track_transfer andb).

Example explain_rounds :
  explain_loop 1 = Some (RejectedLine 2 (RejectedEdge (Some "done") (InsufficientFacts 7))) /\
  explain_loop 2 = None.
Proof. vm_compute. split; reflexivity. Qed.

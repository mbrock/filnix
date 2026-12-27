(** These compiler outputs pass the memory and return
    checks together. The proofs apply to every execution
    from a suitable caller, including every trip around
    the counting loop.

    We then change stores and restores in the emitted
    assembly. All the changes stay in permitted memory.
    We show which ones break the calling convention and
    observe the results in the machine runner. *)

From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64NativeLoopEntry
  Amd64HalfReachExamples Amd64ProcedureExamples Amd64ProcedureLoopExamples
  Amd64ProcedureLoopCount Amd64ProcedureLoopIR
  Amd64RawAuthorityExamples Amd64ReuseAgreement Amd64NativeReuseExample
  Amd64StaticUsesExamples Amd64ProcedureExtended
  Amd64AuditWorld Amd64AuditCheck Amd64AuditRun Amd64AuditExamples
  Amd64AuditABI Amd64AuditABIRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Returning to the caller

    The successful checks cover all directions through the
    branches. They bound the inference work without bounding
    the number of instructions that can execute. *)

Example count_abi : procedure_abi one_root repeat_code repeat_entry.
Proof. apply (audit_abi_sound 2 _ _ _ count_context). vm_compute. reflexivity. Qed.

Example reads_abi : procedure_abi one_root read_back_code read_back_entry.
Proof. apply (audit_abi_sound 2 _ _ _ (rc_cx read_context)). vm_compute. reflexivity. Qed.

Example clear_abi : procedure_abi one_root clear_code clear_entry.
Proof. apply (audit_abi_sound 2 _ _ _ (named_context "clear")). vm_compute. reflexivity. Qed.

Example byte_abi : procedure_abi one_root emitted_byte_code byte_entry.
Proof. apply (audit_abi_sound 2 _ _ _ byte_context). vm_compute. reflexivity. Qed.

Example set_abi : procedure_abi one_root set_code set_entry.
Proof. apply (audit_abi_sound 2 _ _ _ (named_context "set_extended")). vm_compute. reflexivity. Qed.

Example copy_abi : procedure_abi two_roots (extended_code false) (extended_entry false).
Proof. apply (audit_abi_sound 2 _ _ _ (named_context "copy_extended")). vm_compute. reflexivity. Qed.

Example reuse_abi : procedure_abi two_roots (extended_code true) (extended_entry true).
Proof. apply (audit_abi_sound 2 _ _ _ (named_context "reuse_extended")). vm_compute. reflexivity. Qed.

(** In particular, the register restore in the counting
    loop works independently of how often the loop takes
    its slow poll path. *)

Theorem count_caller w rt hs fuel target t trace :
  well_placed one_root w -> poll_contract one_root w rt ->
  run_loop fuel rt hs repeat_entry repeat_code (initial w) = Some (Returned target,t,trace) ->
  target = read_at S64 (bytes (initial w)) (sp w) /\
  get_reg S64 RSP t = wrap S64 (sp w + 8) /\
  (forall r, In r [RBX; RBP; R12; R13; R14; R15] ->
    get_reg S64 r t = get_reg S64 r (initial w)) /\
  intact one_root w t.
Proof.
  intros Layout Contract Run.
  pose proof (abi_returns _ _ _ _ _ _ _ _ _ _ count_abi Layout Contract Run) as Restored.
  split; [exact (restored_target _ _ _ _ Restored)|].
  split; [exact (restored_stack _ _ _ _ Restored)|].
  split; [exact (callee_saved_values _ _ _ _ Restored)|].
  exact (restored_memory _ _ _ _ Restored).
Qed.

(** ## Damaging a saved register

    The counting loop saves RBX and R12 in adjacent frame
    slots. We direct a byte store into the old frame pointer
    and a word store into a callee save. We also try loading
    RBX from the wrong slot. *)

Local Definition breaks_saves pc l :=
  let changed := at_line repeat_code pc l in
  audit 2 one_root changed repeat_entry count_context = true /\
  audit_abi 2 one_root changed repeat_entry count_context = false.

Example damaged_frame_pointer :
  nth_error repeat_code 59 = Some (ins0 "leave" []) /\
  breaks_saves 37 (ins "mov" "b" [imm 1; mem 0 "rbp"]).
Proof. vm_compute. repeat split. Qed.

Example damaged_callee_save :
  nth_error repeat_code 10 = Some (ins "mov" "q" [reg "rbx"; mem (-32) "rbp"]) /\
  breaks_saves 37 (ins "mov" "q" [reg "rbx"; mem (-32) "rbp"]).
Proof. vm_compute. repeat split. Qed.

Example wrong_restore :
  nth_error repeat_code 57 = Some (ins "mov" "q" [mem (-32) "rbp"; reg "rbx"]) /\
  breaks_saves 57 (ins "mov" "q" [mem (-40) "rbp"; reg "rbx"]).
Proof. vm_compute. repeat split. Qed.

(** A write to the unused word just above the RBX save
    leaves both saves intact. The check covers memory and
    calling convention safety, so this change need not
    preserve the result of the original program. *)

Example adjacent_word :
  let changed := at_line repeat_code 37 (ins "mov" "q" [reg "rbx"; mem (-24) "rbp"]) in
  audit_abi 2 one_root changed repeat_entry count_context = true.
Proof. vm_compute. reflexivity. Qed.

(** We run each version with a count of one. In order, the
    observations are the return target, the frame pointer,
    the value of RBX and the word in the heap. The write to
    unused space preserves the first three and leaves the
    old heap word in place. *)

Local Definition one_trip code :=
  match run_loop 100 count_linkage (fun _ _ _ => false) repeat_entry code (repeat_machine 1) with
  | Some (Returned target,t,_) =>
      Some (target,get_reg S64 RBP t,get_reg S64 RBX t,read_at S64 (bytes t) 8192)
  | _ => None
  end.

Local Open Scope Z_scope.

Example observed_returns :
  one_trip repeat_code = Some (16384,4608,17,1) /\
  one_trip (at_line repeat_code 37 (ins "mov" "b" [imm 1; mem 0 "rbp"])) =
    Some (16384,4609,17,37) /\
  one_trip (at_line repeat_code 37 (ins "mov" "q" [reg "rbx"; mem (-32) "rbp"])) =
    Some (16384,4608,1,37) /\
  one_trip (at_line repeat_code 57 (ins "mov" "q" [mem (-40) "rbp"; reg "rbx"])) =
    Some (16384,4608,18,1) /\
  one_trip (at_line repeat_code 37 (ins "mov" "q" [reg "rbx"; mem (-24) "rbp"])) =
    Some (16384,4608,17,37).
Proof. vm_compute. repeat split. Qed.

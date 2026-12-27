(** A successful IR store does not guarantee completion
    of the native code. We give both executions the same
    argument with write permission. One payload byte is
    unmapped in the native machine, so the first store
    faults and the byte load never runs. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64ReuseAgreement
  Amd64AuditWorld Amd64AuditCheck Amd64AuditBlocked Amd64SequenceFault
  Amd64ByteFamily Amd64ByteSource Amd64ByteIR Amd64ByteIRCaller Amd64ByteIRSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The first unmapped byte

    The earlier example narrowed the store to let the
    load fault. Here we retain the compiler's full word
    store. Byte 8195 now blocks that store itself. *)

Definition missing_byte_world := load_case_world true.

Lemma missing_byte_permitted :
  well_placed byte_bounds missing_byte_world /\
  poll_contract byte_bounds missing_byte_world byte_linkage /\
  caller_check missing_byte_world = Some ok /\
  mapped (initial missing_byte_world) 8195 = false.
Proof.
  exact (conj (load_case_placed true) (conj (load_case_poll true) (conj eq_refl eq_refl))).
Qed.

Example missing_byte_result hs :
  let w := missing_byte_world in
  let code := byte_code 305419896 3 in
  byte_source_run (byte_source 305419896 3) (objects w) (byte_argument w)
    (byte_written 305419896 (objects w) (byte_argument w)) (Ret (WInt 18)) /\
  nth_error code 27 = Some (ins "mov" "q" [imm 305419896;mem 0 "rax"]) /\
  blocked_instruction byte_linkage hs byte_entry code (initial w) 21 27 /\
  forall fuel, run_loop fuel byte_linkage hs byte_entry code (initial w) = None.
Proof.
  intros w code.
  destruct missing_byte_permitted as (Layout & _ & Grant & _).
  split.
  - apply (byte_source_run_iff 305419896 3 _ _ _ _ ltac:(lia)).
    exact (caller_success 305419896 3 w ltac:(lia) Layout Grant).
  - split; [vm_compute; reflexivity|].
    apply (first_blocked_sound 27 byte_linkage hs byte_entry code (initial w) 21 27).
    vm_compute. reflexivity.
Qed.

(** We run the countdown with a missing byte on the stack.
    It writes the object three times and faults when it tries
    to read the return address. The finite trace still tells
    us what the machine checked on each visit.

    The guard proof below applies to any initial machine.
    It needs neither a successful return nor a correspondence
    with an IR state. It describes the bounds and permissions
    found in the actual header bytes. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Syntax Values Memory Maps.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Flow Amd64Guarded Amd64ReusedCheck Amd64Procedure Amd64ProcedureLoop
  Amd64ProcedureLoopExamples Amd64ProcedureLoopCount Amd64ProcedureLoopIRGuard
  Amd64LoopTrace Amd64LoopGuard Amd64NativePolicy Amd64NativeOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition missing_return :=
  let s := repeat_machine 3 in
  mkMachine (regs s) (flags s) (bytes s) (fun a => negb (a =? 4104) && mapped s a).

Example later_fault hs :
  run_loop 200 count_linkage hs repeat_entry repeat_code missing_return = None /\
  match observe_loop 200 count_linkage hs repeat_entry repeat_code missing_return with
  | Some tr => stores_seen tr = [(8192,3); (8192,2); (8192,1)]
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

(** We can also stop after the second visit without waiting
    for the fault. The second store has event index 52. *)
Example early_stop hs :
  match observe_loop 200 count_linkage hs repeat_entry repeat_code missing_return with
  | Some tr => stores_seen (firstn 53 tr) = [(8192,3); (8192,2)]
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** The store at line 37 uses the checked address directly.
    The guard tests the write bits at the high end of the
    header as well as both unsigned bounds. *)
Theorem every_count_store rt hs entry s tr tick out :
  loop_trace rt hs entry repeat_code s tr ->
  nth_error tr tick = Some (37,out) ->
  native_policy (at_event s tr tick) None 8 Write 1.
Proof.
  intros Run Seen. destruct count_guard_position as (Code & Prefix & Len & Line).
  rewrite Code in Run.
  assert (At : nth_error tr tick =
    Some (Z.of_nat (List.length count_prefix + List.length count_guard),out))
    by (rewrite Prefix, Len; exact Seen).
  assert (Span : supported_check 8 1) by (unfold supported_check; split; [lia|now left]).
  assert (Cover : covers_operand (Validate.XWidth Wl) Write 8 Write 1)
    by (vm_compute; repeat split; discriminate).
  destruct (native_visit rt hs entry count_prefix _ _ _ _ _ count_tail s tr tick out
    (Validate.XWidth Wl) Write Span Cover Run At) as (_ & _ & _ & _ & After).
  exact After.
Qed.

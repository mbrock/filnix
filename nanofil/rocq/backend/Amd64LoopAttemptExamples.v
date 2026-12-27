(** The compiled [read_back] function first loads the last
    word of a sixteen-byte object. We keep the original bounds
    and unmap only the final byte. The processor reaches the
    load and faults before it can record an event for the load. *)

From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Step
  Amd64Guarded Amd64Procedure Amd64ProcedureFlow Amd64ProcedureLoop Amd64LoopTrace
  Amd64LoopGuard Amd64NativePolicy Amd64LoopAttempt Amd64HalfReachExamples
  Amd64ProcedureExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition missing_byte :=
  let s := read_back_machine 8192 2048 in
  mkMachine (regs s) (flags s) (bytes s) (fun p => mapped s p && negb (p =? 8207)).

Definition before_fault hs :=
  observe_at 100 read_back_linkage hs read_back_code O 5 missing_byte.

Definition at_load hs := at_event missing_byte (before_fault hs) 18.

(** The last event is the branch at the end of the [[check]].
    It falls through to the load at line 25, which has no event
    of its own. Line indices count from zero. *)
Example arrives_at_load hs :
  arrives read_back_linkage hs read_back_entry read_back_code missing_byte 19 25 (at_load hs).
Proof.
  assert (Trace : loop_trace read_back_linkage hs read_back_entry read_back_code
    missing_byte (before_fault hs)).
  { exists 5%nat. split; [vm_compute; reflexivity|].
    exact (observe_at_path 100 read_back_linkage hs read_back_code O 5 missing_byte). }
  assert (At : option_map fst (nth_error (before_fault hs) 18) = Some 24)
    by (vm_compute; reflexivity).
  destruct (nth_error (before_fault hs) 18) as [[pc t]|] eqn:Last; [|discriminate].
  injection At as ->.
  assert (Prev : arrives read_back_linkage hs read_back_entry read_back_code
     missing_byte 18 24 (at_load hs)).
  { exact (visit_arrives _ _ _ _ _ _ _ 24 _ Trace Last). }
  refine (ArriveNext _ _ _ _ _ _ _ _ "ja" None
    [sym ".Lread_back..fail.8.0.1"] None _ _ Prev _ _ eq_refl).
  - vm_compute. reflexivity.
  - set (v := at_load hs).
    change (Some (Continue (if condition_holds CondA (flags v)
       then Some ".Lread_back..fail.8.0.1" else None),v) = Some (Continue None,v)).
    assert (Pass : condition_holds CondA (flags v) = false) by (vm_compute; reflexivity).
    now rewrite Pass.
Qed.

Definition first_guard := guard_lines (rc_cx read_context) None 8 Read 1.

Local Lemma first_guard_placed :
  placed_at read_back_code 16 first_guard.
Proof.
  pose proof (placed_in_piece (firstn 16 read_back_code) first_guard (skipn 25 read_back_code))
    as Here.
  assert (Code : firstn 16 read_back_code ++ first_guard ++ skipn 25 read_back_code = read_back_code)
    by (vm_compute; reflexivity).
  rewrite Code in Here. exact Here.
Qed.

Example guard_passes_but_load_faults hs :
  let v := at_load hs in
  native_policy v None 8 Read 1 /\
  get_reg S64 RAX v = 8200 /\ accessible S64 8200 v = false /\
  nth_error read_back_code 25 = Some (ins "mov" "q" [mem 0 "rax"; reg "r11"]) /\
  procedure_step read_back_linkage (hs 19%nat 25%nat)
    (ins "mov" "q" [mem 0 "rax"; reg "r11"]) v = None /\
  List.length (before_fault hs) = 19%nat /\
  run_loop 100 read_back_linkage hs read_back_entry read_back_code missing_byte = None.
Proof.
  intro v. split.
  - exact (arrival_native _ _ _ _ _ 16 (rc_cx read_context) None 8 Read 1 19 v
      (conj (conj eq_refl eq_refl) (or_introl eq_refl)) first_guard_placed (arrives_at_load hs)).
  - vm_compute. repeat split.
Qed.

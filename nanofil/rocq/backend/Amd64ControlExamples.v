(** We apply the branch count to three emitted procedures.
    One stores a pointer in a stack object, one stores and
    loads a pointer through arguments, and one reuses a
    [[check]] from an earlier block. In each case an extra
    branch to an internal label must fail the test. *)

From Stdlib Require Import String List Bool ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64LoopGuard Amd64LoopAttempt
  Amd64ProcedureRoundTrip Amd64LoopPointerEntry Amd64LoopPointerExamples
  Amd64AllocatedExamples Amd64ReusedExamples Amd64ReuseReachExamples
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePointer
  Amd64PointerReadAttemptState Amd64PointerReadAttempt
  Amd64LocalAccessGuard Amd64LocalAccessExamples
  Amd64ControlTargets Amd64ControlEntry Amd64ControlPointer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition extra_jump (code : list line) target :=
  code ++ [ins0 "jmp" [sym target]].

Definition reused_code :=
  match allocated_function successor_load with Some ls => ls | _ => [] end.
Definition reused_entry := "pizlonatedFIP1073_successor_load".

(** ## The named local

    The bad offset is sixteen bytes into a sixteen-byte object.
    Both the check on that offset and a second check before
    the load have their own internal labels. *)

Example save_checked :
  checked_targets (save_code 16) save_entry = true /\
  checked_targets (save_code 16) ".Lsave_pointer.entry..1.localok" = false /\
  checked_targets (extra_jump (save_code 16) ".Lsave_pointer.entry..1.localok") save_entry = false /\
  checked_targets (extra_jump (save_code 16) ".Lsave_pointer.entry..2.localfail") save_entry = false.
Proof. vm_compute. repeat split. Qed.

Example save_count_entry :
  single_entry (save_code 16) save_entry 30 48 = true.
Proof.
  pose proof (placed_in_piece (firstn 30 (save_code 16)) (cell_guard 16)
    (skipn 49 (save_code 16))) as Here.
  assert (Code : firstn 30 (save_code 16) ++ cell_guard 16 ++ skipn 49 (save_code 16)
    = save_code 16) by (vm_compute; reflexivity).
  rewrite Code in Here.
  exact (checked_local_guard _ _ 30 cell_layout (TAtom "entry") "1" (TAtom "cell")
    cell_slot 16 8 Write 8 (proj1 save_checked) eq_refl Here).
Qed.

(** ## The heap store and load

    A single count covers the internal labels of both
    operations. We apply the two general proofs to obtain
    the entry facts for the complete store and load. *)

Example trip_checked :
  checked_targets trip_code trip_entry = true.
Proof. vm_compute. reflexivity. Qed.

Example trip_private_labels :
  forallb (fun name => negb (checked_targets (extra_jump trip_code name) trip_entry))
    [".Lround_trip.entry..0.haveaux"; ".Lround_trip.entry..0.nobarrier";
     ".Lround_trip.entry..1.nolower"; ".Lround_trip.entry..1.have"] = true.
Proof. vm_compute. reflexivity. Qed.

Example trip_count_entry :
  single_entry trip_code trip_entry 43 71 = true /\
  single_entry trip_code trip_entry 84 103 = true.
Proof.
  split.
  - assert (Here : placed_at trip_code 43 trip_write).
    { rewrite (proj1 trip_store_layout), app_assoc. apply placed_in_piece. }
    exact (proj1 (checked_pointer_store _ _ 43 (ReuseAllocated trip_context)
      (TAtom "entry") 0 (Tmp (TAtom "dst")) (Tmp (TAtom "v")) 0 trip_checked Here)).
  - assert (Here : placed_at trip_code 84 trip_read).
    { rewrite (proj1 trip_load_layout), app_assoc. apply placed_in_piece. }
    exact (proj1 (checked_pointer_load _ _ 84 (ReuseAllocated trip_context)
      (TAtom "entry") 1 (TAtom "back") 0 (AtValue (Tmp (TAtom "slot"))) trip_checked Here)).
Qed.

(** ## A pointer in the second word

    The first block checks sixteen bytes and reads the first
    word. The next block adds eight to the checked pointer and
    begins its own shadow lookup on line 32. *)

Example reused_checked :
  checked_targets reused_code reused_entry = true /\
  checked_targets (extra_jump reused_code ".Lsuccessor_load.next..0.have") reused_entry = false.
Proof. vm_compute. split; reflexivity. Qed.

Example reused_count_read rt hs s part k v :
  arrives rt hs reused_entry reused_code s k (32 + read_offset part)%nat v ->
  reuse_read_attempt rt hs reused_entry reused_code s 29
    (ReuseAllocated successor_context) (Tmp (TAtom "p")) 8 part k v.
Proof.
  intro Seen.
  assert (Here : placed_at reused_code 29 second_segment).
  { pose proof (placed_in_piece (firstn 29 reused_code) second_segment
      (skipn 51 reused_code)) as Body.
    assert (Code : firstn 29 reused_code ++ second_segment ++ skipn 51 reused_code =
      reused_code) by (vm_compute; reflexivity).
    rewrite Code in Body. exact Body. }
  exact (checked_reuse_read _ _ _ _ _ 29 (ReuseAllocated successor_context)
    (TAtom "next") 0 (Tmp (TAtom "p")) (TAtom "d") 8 part k v (proj1 reused_checked) Here Seen).
Qed.

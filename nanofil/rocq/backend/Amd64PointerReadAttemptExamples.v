(** The compiled [round_trip] stores a pointer in one slot
    and reads a pointer from another. We give the first slot
    of the object a direct [[lower]] or an entry that points
    to a [[box]]. We also unmap one byte of the address word
    after arranging for every metadata read to succeed. *)

From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Import Term Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Guarded Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64ProcedureRoundTrip Amd64LoopTrace Amd64LoopGuard
  Amd64LoopAttempt Amd64LoopPointerEntry Amd64LoopPointerLoad Amd64LoopPointerExamples
  Amd64NativePolicy Amd64NativeCompilation Amd64PointerReadAttemptState
  Amd64PointerReadAttemptEntry Amd64PointerReadAttempt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The compiled lookup

    The lookup begins at line 84. The last jump goes to
    the label just before line 99, the address read. The
    entry test covers these lines even when the read faults. *)

Lemma trip_read_attempt rt hs s part n v :
  arrives rt hs trip_entry trip_code s n (84 + read_offset part) v ->
  examined_read rt hs trip_entry trip_code s 84 None part n v.
Proof.
  intro Seen.
  set (cx := rc_cx trip_context).
  pose proof (proj1 trip_load_layout) as Lines.
  assert (Guard : placed_at trip_code 73 (guard_lines cx None 8 Read 8)).
  { rewrite Lines. exact (placed_in_piece (firstn 73 trip_code) _
      (trip_read ++ skipn 103 trip_code)). }
  assert (Region : placed_at trip_code 84 (read_region cx (TAtom "entry") "1")).
  { pose proof (placed_in_piece (firstn 84 trip_code) (read_region cx (TAtom "entry") "1")
      (skipn 100 trip_code)) as Here.
    assert (Code : firstn 84 trip_code ++ read_region cx (TAtom "entry") "1" ++
        skipn 100 trip_code = trip_code) by (vm_compute; reflexivity).
    rewrite Code in Here. exact Here. }
  eapply checked_read; [exact Region| | |exact Seen].
  - intros k w Start.
    exact (arrival_native _ _ _ _ _ 73 cx None 8 Read 8 _ _
      (conj (conj eq_refl eq_refl) (or_intror (or_intror (or_intror eq_refl)))) Guard Start).
  - intro Address. vm_compute. reflexivity.
Qed.

Definition trip_reader (boxed : bool) (hole : Z) :=
  let s := trip_machine 8200 24576 8192 12288 0 in
  let b := write_at S64 (bytes s) 8192 24584 in
  let b := write_at S64 b 12288 (if boxed then 28673 else 24576) in
  let b := write_at S64 b 28680 24576 in
  mkMachine (regs s) (flags s) b
    (fun p => (mapped s p || ((28672 <=? p) && (p <? 28688))) && negb (p =? hole)).

Definition reader_trace hs t := observe_at 200 trip_runtime hs trip_code O 5 t.

Lemma reader_arrives hs t n pc :
  let tr := reader_trace hs t in
  option_map fst (nth_error tr n) = Some (Z.of_nat pc) ->
  arrives trip_runtime hs trip_entry trip_code t n pc (at_event t tr n).
Proof.
  intros tr Event.
  assert (Trace : loop_trace trip_runtime hs trip_entry trip_code t tr).
  { exists 5%nat. split; [vm_compute; reflexivity|].
    exact (observe_at_path 200 trip_runtime hs trip_code O 5 t). }
  destruct (nth_error tr n) as [[i u]|] eqn:Here; [|discriminate].
  injection Event as ->. exact (visit_arrives _ _ _ _ _ _ _ _ _ Trace Here).
Qed.

(** The direct path skips the box. Both paths finish the
    lookup with the same lower and load the same address.
    Dereferencing the resulting pointer returns 95. *)
Example direct_and_boxed hs (boxed : bool) :
  let s := trip_reader boxed 0 in
  let tr := reader_trace hs s in
  let n := if boxed then 82%nat else 79%nat in
  let v := at_event s tr n in
  examined_read trip_runtime hs trip_entry trip_code s 84 None AddressPart n v /\
  get_reg S64 RSI v = 24576 /\
  option_map (fun event => (fst event, get_reg S64 RAX (snd event))) (nth_error tr n) =
    Some (99,24584) /\
  match run_loop 200 trip_runtime hs trip_entry trip_code s with
  | Some (Returned 16384,t,_) => get_reg S64 RDX t = 95
  | _ => False
  end.
Proof.
  intros s tr n v. split.
  - apply trip_read_attempt. apply reader_arrives. destruct boxed; vm_compute; reflexivity.
  - destruct boxed; vm_compute; repeat split.
Qed.

(** ## Faults after the guard

    An instruction that lacks a byte cannot add an event
    to the trace. We use its predecessor to prove that the
    machine reached the instruction before it stopped. *)

Example address_missing_byte hs :
  let s := trip_reader true 8199 in
  let tr := reader_trace hs s in
  let v := at_event s tr 81 in
  examined_read trip_runtime hs trip_entry trip_code s 84 None AddressPart 82 v /\
  get_reg S64 RAX v = 8192 /\ get_reg S64 RSI v = 24576 /\
  lookup_mapped v /\ accessible S64 8192 v = false /\
  procedure_step trip_runtime (hs 82%nat 99%nat) (read_instruction AddressPart) v = None /\
  List.length tr = 82%nat.
Proof.
  intros s tr v. split.
  - apply trip_read_attempt.
    refine (ArriveNext _ _ _ _ _ 81 95 v "jmp" None
      [sym ".Lround_trip.entry..1.have"] (Some ".Lround_trip.entry..1.have") v _
      (reader_arrives hs s 81 95 _) _ _ _).
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + reflexivity.
    + vm_compute. reflexivity.
  - vm_compute. repeat split.
Qed.

Definition untag h u :=
  let word := get_reg S64 RSI u in
  let mask := wrap S64 (-2) in
  set_flags h (binary_flags BAnd S64 word mask)
    (set_reg S64 RSI (Z.land word mask) u).

Example box_missing_byte hs :
  let s := trip_reader true 28687 in
  let tr := reader_trace hs s in
  let v := untag (hs 79%nat 93%nat) (at_event s tr 79) in
  examined_read trip_runtime hs trip_entry trip_code s 84 None BoxPart 80 v /\
  read_operand BoxPart v = 28680 /\ accessible S64 28680 v = false /\
  procedure_step trip_runtime (hs 80%nat 94%nat) (read_instruction BoxPart) v = None /\
  List.length tr = 80%nat.
Proof.
  intros s tr v. split.
  - apply trip_read_attempt.
    refine (ArriveNext _ _ _ _ _ 79 93 (at_event s tr 79) "and" (Some "q")
      [imm (-2); reg "rsi"] None v _ (reader_arrives hs s 79 93 _) _ _ _).
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + reflexivity.
    + reflexivity.
  - vm_compute. repeat split.
Qed.

(** A unique label can still have an outside caller. Appending
    a jump to the last label in the lookup leaves every label
    unique, but the entry test rejects the new edge. *)
Example outside_jump_to_read :
  let code := trip_code ++ [ins0 "jmp" [sym ".Lround_trip.entry..1.have"]] in
  Amd64Labels.unique_labels code = true /\ single_entry code trip_entry 84 100 = false.
Proof. vm_compute. split; reflexivity. Qed.

(** We apply the entry test to a compiled function that writes
    a pointer and then reads it back through another argument.
    The code has internal jumps around both helpers and around
    parts of the shadow lookup. We also try adding an external
    jump to one of the internal labels. *)

From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Guarded Amd64Procedure
  Amd64ProcedureLoop Amd64ProcedureRoundTrip Amd64LoopGuard Amd64AllocatedPointerLoad
  Amd64LoopPointerEntry Amd64LoopPointerLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two access sequences

    We describe just the homes these fragments use. We compare
    the emitted instructions and guards with the compilation of
    the unchecked source, starting from the export label. *)

Definition trip_entry := "pizlonatedFIP141514_round_trip".

Definition trip_context :=
  let slots := nm_of_list [(key_term KThread,8); (key_term KAux,16);
      (key_term (KLower (KTmp (TAtom "dst"))),64);
      (key_term (KLower (KTmp (TAtom "v"))),56);
      (key_term (KLower (KTmp (TAtom "slot"))),48);
      (key_term (KLower (KTmp (TAtom "back"))),64)] in
  let cx := mkCtx "round_trip" slots nm_empty 80 80 nm_empty in
  let homes := nm_of_list [(TAtom "dst",HRbx); (TAtom "v",HR12);
                           (TAtom "slot",HR13); (TAtom "back",HR10)] in
  mkRCtx cx homes nm_empty [] true (module_symbols []).

Definition trip_write :=
  rraw_access trip_context (TAtom "entry") "0"
    (AStorePointer 0 (Tmp (TAtom "v")) (AtValue (Tmp (TAtom "dst"))) Validate.store_effects).

Definition trip_read :=
  rraw_access trip_context (TAtom "entry") "1"
    (ALoadPointer (TAtom "back") 0 load_effects (AtValue (Tmp (TAtom "slot")))).

Example trip_store_layout :
  trip_code = firstn 30 trip_code ++ guard_lines (rc_cx trip_context) None 8 Write 8 ++
    trip_write ++ skipn 71 trip_code /\
  single_entry trip_code trip_entry 43 71 = true.
Proof. vm_compute. split; reflexivity. Qed.

Example trip_load_layout :
  trip_code = firstn 73 trip_code ++ guard_lines (rc_cx trip_context) None 8 Read 8 ++
    trip_read ++ skipn 103 trip_code /\
  single_entry trip_code trip_entry 84 103 = true /\
  pointer_destination trip_context (TAtom "back") (PmReg HR10) 64.
Proof. vm_compute. repeat split. discriminate. Qed.

Example trip_bad_entries :
  single_entry (trip_code ++ [ins0 "jmp" [sym ".Lround_trip.entry..0.nobarrier"]])
    trip_entry 43 71 = false /\
  single_entry (trip_code ++ [ins0 "jmp" [sym ".Lround_trip.entry..1.have"]])
    trip_entry 84 103 = false.
Proof. vm_compute. split; reflexivity. Qed.

(** ## Reaching the two words

    We look for the guard, the entry, and both transfers in each
    sequence. The second execution skips both calls. The program
    counters at the transfers stay the same even though the
    positions in the trace change. *)

Definition trip_visits hs aux mark expected :=
  let s := trip_machine 8200 24576 8200 aux mark in
  match run_loop 200 trip_runtime hs trip_entry trip_code s with
  | Some (Returned address,t,tr) =>
      let points := [30;43;69;70;73;84;90;99] in
      filter (fun i => existsb (Z.eqb i) points) (map fst tr) = points /\
      trip_calls s tr = expected /\ trip_contents t = (12288,24584,24576) /\
      address = 16384 /\ get_reg S64 RDX t = 95
  | _ => False
  end.

Example trip_calls_and_visits hs : trip_visits hs 0 1 trip_helpers.
Proof. vm_compute. repeat split. Qed.

Example trip_skips_and_visits hs : trip_visits hs 12288 0 [].
Proof. vm_compute. repeat split. Qed.

(** In any execution that reaches the payload read, the machine
    uses the address it had on entry to the lookup. We leave
    the runtime, the initial state and the flag choices arbitrary. *)
Theorem trip_read_uses_entry fuel rt hs s why t tr n out :
  run_loop fuel rt hs trip_entry trip_code s = Some (why,t,tr) ->
  nth_error tr n = Some (99,out) ->
  exists k first,
    (k <= n)%nat /\ nth_error tr k = Some (84,first) /\
    stays_inside 84 103 tr (S k) n /\
    get_reg S64 RAX (at_event s tr n) = get_reg S64 RAX (at_event s tr k) /\
    get_reg S64 RAX out =
      read_at S64 (bytes (at_event s tr k)) (get_reg S64 RAX (at_event s tr k)).
Proof.
  intros Run Seen.
  destruct trip_load_layout as (Layout & Entry & Dest).
  assert (Placed : placed_at trip_code 84 trip_read).
  { rewrite Layout, (app_assoc _ _ (trip_read ++ _)).
    replace 84%nat with (List.length (firstn 73 trip_code ++
       guard_lines (rc_cx trip_context) None 8 Read 8)) by (vm_compute; reflexivity).
    apply placed_in_piece. }
  destruct (load_visit fuel rt hs trip_entry trip_code s why t tr n out 84 trip_context
    (TAtom "entry") "1" (TAtom "back") (PmReg HR10) 64 (TAtom "slot")
    Dest Run Placed Entry Seen) as (k & first & Before & At & Stay & Same & _ & Read).
  exists k,first. split; [exact Before|]. split; [exact At|]. split; [exact Stay|].
  split; [|exact Read]. unfold load_input in Same. now injection Same.
Qed.

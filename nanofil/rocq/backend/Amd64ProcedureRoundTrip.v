(** A pointer store writes an address and a [[lower]] bound.
    To test both words we store a pointer through one argument,
    reload it through another and dereference the result.
    We compile the unchecked source with the combined checks and
    run its emitted AMD64 instructions from the exported label. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Aux Amd64PointerExamples
  Amd64Compiled Amd64Procedure.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The three arguments

    The destination and the value each occupy a pair of argument
    registers. The caller passes the slot to read on the stack.
    Giving the slot the same address as the destination lets us
    observe the pointer that the store just wrote. *)

Definition unchecked_trip :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "round_trip") (TAtom "export") (RClass L)
      [(P,TAtom "dst"); (P,TAtom "v"); (P,TAtom "slot")]
      [mkUBlock (TAtom "entry") []
        [UStorePtr (Tmp (TAtom "v")) (Tmp (TAtom "dst"));
         ULoadPtr (TAtom "back") (Tmp (TAtom "slot"));
         ULoad (TAtom "answer") L LdL (Tmp (TAtom "back"))]
        (JRet (Tmp (TAtom "answer")))])].

Definition trip_code :=
  match compile_allocated_checks CMCombined unchecked_trip with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

(** The destination object at 8192 holds two words. The incoming
    value points at the second word of a different object at 24576.
    The [[aux]] array at 12288 can be present at entry or installed
    during the store. *)

Definition trip_bytes slot aux mark :=
  let b := write_at S64 zero_bytes 4104 16384 in
  let b := write_at S64 b 4112 slot in
  let b := write_at S64 b 4120 8192 in
  let b := write_at S64 b 8176 8208 in
  let b := write_at S64 b 8184 aux in
  let b := write_at S64 b 8192 37 in
  let b := write_at S64 b 8200 28680 in
  let b := write_at S64 b 12296 (if aux =? 0 then 0 else 28672) in
  let b := write_at S32 b 20480 mark in
  let b := write_at S64 b 24560 24592 in
  let b := write_at S64 b 24584 95 in
  let b := write_at S64 b 32768 2048 in
  write_at S64 b 32784 4624.

Definition trip_machine dst lower slot aux mark :=
  mkMachine (fun r =>
    match r with
    | RSP => 4104 | RBP => 4608 | RDI => 32768
    | RDX => dst | RCX => 8192 | R8 => 24584 | R9 => lower
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false) (trip_bytes slot aux mark)
    (fun a => ((4016 <=? a) && (a <? 4128)) || ((8176 <=? a) && (a <? 8208)) ||
              ((12288 <=? a) && (a <? 12304)) || ((20480 <=? a) && (a <? 20484)) ||
              ((24560 <=? a) && (a <? 24592)) || ((32768 <=? a) && (a <? 32792))).

(** ## Calls to the runtime

    Both helpers in [pointer_runtime] overwrite the caller's
    scratch registers. The allocator also installs the array in
    the header and returns its address. We give each failure
    descriptor a distinct address so the reporter identifies the
    access that failed. *)

Definition trip_runtime :=
  mkLinkage (fun name =>
    match name with
    | ".Lround_trip..origin_c" => Some 49152
    | ".Lround_trip..chk.8.1.8" => Some 49216
    | ".Lround_trip..chk.8.0.8" => Some 49248
    | ".Lround_trip..chk.8.0.1" => Some 49280
    | _ => symbol_address pointer_runtime name
    end) (call_helper pointer_runtime) (helper_stop pointer_runtime).

Definition run_trip hs s :=
  run_procedure trip_runtime hs "pizlonatedFIP141514_round_trip" trip_code s.

Definition trip_contents t :=
  let b := bytes t in
  (aux_address b 8192, read_at S64 b 8200, read_at S64 b 12296).

Definition trip_frame t :=
  let b := bytes t in
  let top := read_at S64 b 32784 in
  (top, read_at S64 b top, read_at S64 b (top + 8),
   map (fun off => read_at S64 b (top + off)) [16;24;32]).

(** We recover the arguments, frame and destination from the state
    just before each call. The trace gives the state after each
    instruction, so we pass it to the next step. *)
Fixpoint trip_calls (s : machine) (trace : procedure_trace) :=
  match trace with
  | [] => []
  | (i,t) :: rest =>
      let more := trip_calls t rest in
      match nth_error trip_code (Z.to_nat i) with
      | Some (Ins "call" None [OPlt (LSym name)]) =>
          (name, get_reg S64 RDI s, get_reg S64 RSI s, trip_frame s, trip_contents s) :: more
      | _ => more
      end
  end.

(** Both calls see the three [[root]] slots and the old pointer.
    The second call already sees the array installed by the first. *)
Definition trip_helpers :=
  let frame := (4016,4624,49152,[8192;24576;8192]) in
  [("filc_object_ensure_aux_ptr_outline",32768,8176,frame,(0,28680,0));
   ("filc_store_barrier_for_lower_slow",32768,24576,frame,(12288,28680,0))].

(** ## Loading through the stored pointer

    The last load can return 95 only after the code reloads the
    pointer and checks it against its own object's bounds.
    Both paths restore the caller's stack and frame chain. *)

Definition trip_returns hs aux mark expected :=
  let s := trip_machine 8200 24576 8200 aux mark in
  match run_trip hs s with
  | Some (Returned address,t,trace) =>
      trip_calls s trace = expected /\ trip_contents t = (12288,24584,24576) /\
      read_at S64 (bytes t) 8192 = 37 /\ read_at S64 (bytes t) 12288 = 0 /\
      address = 16384 /\ get_reg S64 RSP t = 4112 /\ get_reg S64 RBP t = 4608 /\
      get_reg S64 RDX t = 95 /\ get_reg S64 RAX t = 0 /\
      map (fun g => get_reg S64 g t) [RBX; R12; R13; R14; R15] = [17;18;19;20;21] /\
      read_at S64 (bytes t) 32784 = 4624
  | _ => False
  end.

Example trip_reuses_array hs : trip_returns hs 12288 0 [].
Proof. vm_compute. repeat split. Qed.

Example trip_calls_both_helpers hs : trip_returns hs 0 1 trip_helpers.
Proof. vm_compute. repeat split. Qed.

(** ## Rejecting one access at a time

    The destination check runs before the helpers. The slot check
    runs after the store has published both words. A null lower
    can pass through that store and load, but the final check
    must reject a dereference even when the address is in bounds. *)

Definition trip_reports hs s helpers bad lower descriptor contents roots :=
  match run_trip hs s with
  | Some (AccessFailure,t,trace) =>
      let frame := (4016,4624,49152,roots) in
      trip_calls s trace =
        helpers ++ [("filc_optimized_access_check_fail",bad,lower,frame,contents)] /\
      get_reg S64 RDX t = descriptor /\ trip_contents t = contents /\
      read_at S64 (bytes t) 8192 = 37 /\ read_at S64 (bytes t) 12288 = 0
  | _ => False
  end.

Example trip_past_destination hs :
  trip_reports hs (trip_machine 8208 24576 8200 0 1) []
    8208 8192 49216 (0,28680,0) [8192;24576;8192].
Proof. vm_compute. repeat split. Qed.

Example trip_unaligned_slot hs :
  trip_reports hs (trip_machine 8200 24576 8193 0 1) trip_helpers
    8193 8192 49248 (12288,24584,24576) [8192;24576;8192].
Proof. vm_compute. repeat split. Qed.

(** By the time the final guard runs, the allocator has reused
    the first slot for the lower bound of the reloaded pointer. *)
Example trip_missing_lower hs :
  trip_reports hs (trip_machine 8200 0 8200 12288 1) []
    24584 0 49280 (12288,24584,0) [0;0;8192].
Proof. vm_compute. repeat split. Qed.

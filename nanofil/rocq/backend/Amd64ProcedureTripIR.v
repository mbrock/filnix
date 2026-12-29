(** The compiled pointer example ends with a return or a call to
    the access reporter. We run the compiler's final IR through the
    same accesses and compare the outcome, the payload words and
    their [[capability]] slots with the AMD64 execution. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics Run Runtime.
From Nanofil Require Transport.
From Backend Require Import Asm Layout Emit Checks Amd64Word Amd64Memory
  Amd64Machine Amd64Flow Amd64Shadow Amd64PointerStore Amd64Compiled
  Amd64Procedure Amd64ProcedureRoundTrip.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input heap and the check descriptions

    The destination object holds 37 and the old address 28680.
    If the caller provides an [[aux]] array, the old address has
    the object at 28672 as its capability. The new pointer addresses
    the word containing 95 in the object at 24576. *)

Definition trip_memory aux :=
  let m := mkMem zero_bytes
    [mkRegion (global_id 8192) 8208 Heap Live; mkRegion (global_id 24576) 24592 Heap Live;
     mkRegion (global_id 28672) 28688 Heap Live]
    (fun a => if negb (aux =? 0) && (a =? 8200) then Obj (global_id 28672) else CNone) in
  let m := store_bytes m 8192 8 37 in
  let m := store_bytes m 8200 8 28680 in
  store_bytes m 24584 8 95.

Definition trip_args dst cap slot :=
  [WPtr (mkPtr dst (Obj (global_id 8192))); WPtr (mkPtr 24584 cap); WPtr (mkPtr slot (Obj (global_id 8192)))].

(** The compiler emits one static description for each access.
    We use the address passed in RDX to find its size, rights
    and alignment when a check fails. *)
Definition trip_kinds := [mkKind 8 false 1; mkKind 8 false 8; mkKind 8 true 8].

Example trip_emitted_descriptions :
  exists prefix, trip_code = prefix ++ flat_map (check_origin "round_trip") trip_kinds.
Proof.
  set (suffix := flat_map (check_origin "round_trip") trip_kinds).
  exists (firstn (List.length trip_code - List.length suffix) trip_code).
  vm_compute. reflexivity.
Qed.

Definition trip_denial m t why :=
  let address := get_reg S64 RDI t in
  let lower := get_reg S64 RSI t in
  let c := if lower =? 0 then CNone else Obj (global_id lower) in
  let matches := fun k =>
    match symbol_address trip_runtime (check_origin_label "round_trip" k) with
    | Some a => a =? get_reg S64 RDX t
    | None => false
    end in
  match find matches trip_kinds with
  | Some k =>
      access_res m address c (ck_size k) (if ck_write k then Write else Read) (ck_align k) =
        Some (RTrap why)
  | None => False
  end.

(** ## Comparing executions

    The reference driver takes eight steps to return. A trap
    can stop it earlier. We also run a shorter prefix that stops
    immediately before the final step so that we can inspect
    the heap on either path. *)

Definition trip_words := [8192;8200;24576;24584].

Definition trip_image m :=
  (m_regions m, map (fun a => (load_bytes m a 8,aux_at m a)) trip_words).

(** Every payload word in both objects must agree. At each word
    we also compare the [[lower]] obtained from the native shadow
    storage with the capability in the IR heap. *)
Definition trip_heap_agrees t m :=
  let slot := fun base a =>
    shadow_at t base a (native_lower (fun _ => 0) (aux_at m a)) in
  map (read_at S64 (bytes t)) trip_words = map (fun a => load_bytes m a 8) trip_words /\
  slot 8192 8192 /\ slot 8192 8200 /\ slot 24576 24576 /\ slot 24576 24584.

Definition trip_outcome_agrees m result t exit :=
  match result, exit with
  | Ret (WInt n), Returned _ => get_reg S64 RAX t = 0 /\ get_reg S64 RDX t = n
  | Trap why, AccessFailure => trip_denial m t why
  | _, _ => False
  end.

Definition trip_start ge dst cap slot aux :=
  match find_fn ge (TAtom "round_trip") with
  | Some (Semantics.Defined f) =>
      option_map (fun fr => (mkConfig fr [] (trip_memory aux) 1,32768))
                 (call_frame f (trip_args dst cap slot))
  | _ => None
  end.

Definition trip_agrees hs dst cap slot aux mark prefix result after :=
  let s := trip_machine dst (native_lower (fun _ => 0) cap) slot aux mark in
  match final_module CMCombined unchecked_trip, run_trip hs s with
  | Some md, Some (exit,t,_) =>
      let ge := mkGenv md [] InterpRuntime.free in
      match trip_start ge dst cap slot aux with
      | Some start =>
          match Transport.Model.run_steps ge prefix start with
          | inl (last,_) =>
              final ge last result /\
              Transport.Model.run_steps ge 8%positive start = inr (Finished result) /\
              trip_heap_agrees s (trip_memory aux) /\ trip_heap_agrees t (c_mem last) /\
              trip_image (c_mem last) = trip_image after /\
              trip_outcome_agrees (c_mem last) result t exit
          | _ => False
          end
      | None => False
      end
  | _, _ => False
  end.

Definition trip_written aux cap := stored_mem (trip_memory aux) 8200 (mkPtr 24584 cap).

Example trip_ir_reuses_array hs :
  trip_agrees hs 8200 (Obj (global_id 24576)) 8200 12288 0 7%positive
    (Ret (WInt 95)) (trip_written 12288 (Obj (global_id 24576))).
Proof. vm_compute. repeat split; discriminate. Qed.

Example trip_ir_calls_both_helpers hs :
  trip_agrees hs 8200 (Obj (global_id 24576)) 8200 0 1 7%positive
    (Ret (WInt 95)) (trip_written 0 (Obj (global_id 24576))).
Proof. vm_compute. repeat split; discriminate. Qed.

(** The store guard stops the first case before either word
    changes. In the other two cases both words are visible by
    the time the failing load requests its check. *)
Example trip_ir_past_destination hs :
  trip_agrees hs 8208 (Obj (global_id 24576)) 8200 0 1 1%positive
    (Trap OutOfBounds) (trip_memory 0).
Proof. vm_compute. repeat split; discriminate. Qed.

Example trip_ir_unaligned_slot hs :
  trip_agrees hs 8200 (Obj (global_id 24576)) 8193 0 1 3%positive
    (Trap Misaligned) (trip_written 0 (Obj (global_id 24576))).
Proof. vm_compute. repeat split; discriminate. Qed.

Example trip_ir_missing_lower hs :
  trip_agrees hs 8200 CNone 8200 12288 1 5%positive
    (Trap NullCapability) (trip_written 12288 CNone).
Proof. vm_compute. repeat split; discriminate. Qed.

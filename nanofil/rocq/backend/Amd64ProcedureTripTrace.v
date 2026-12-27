(** A pointer store publishes the [[lower]] bound before the
    address. A load reads the same two words in that order.
    To check this ordering we decode the memory operands of
    the instructions that actually ran in [round_trip]. We
    use the state before each instruction to compute its
    address, even when the load overwrites an index register. *)

From Stdlib Require Import String ZArith List Bool.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Aux Amd64Procedure Amd64ProcedureRoundTrip.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Finding the object accesses

    The procedure moves words between registers, the stack,
    the thread and the heap. We recognize the stack, thread
    and header operands by their addressing modes and check
    their addresses before excluding them from the result.
    Every other memory move contributes a row. *)

Local Definition trip_address op s :=
  match op with
  | OMemIndex d b i => indexed_address d b i s
  | _ => option_map (fun a => effective_address a s) (memory_operand op)
  end.

Local Definition metadata_move (write : bool) op (a : Z) :=
  match op with
  | OMem _ "rbp" => (4016 <=? a) && (a + 8 <=? 4128)
  | OMem (LInt 16) "rdi" | OMem (LInt 16) "rsi" => a =? 32784
  | OMem (LInt (-16)) "rcx" => negb write && ((a =? 8176) || (a =? 24560))
  | OMem (LInt (-8)) "rcx" => negb write && (a =? 8184)
  | _ => false
  end.

(** Each row gives the index in the emitted piece, a write bit,
    the effective address and the transferred word. A store must
    leave the source value in memory. A load must leave the
    previous memory value in the destination register. *)
Local Definition trip_move i (write : bool) op r s t : option (list (list Z)) :=
  match trip_address op s, sized_register S64 (OReg r) with
  | Some a, Some g =>
      let before := if write then get_reg S64 g s else read_at S64 (bytes s) a in
      let after := if write then read_at S64 (bytes t) a else get_reg S64 g t in
      if accessible S64 a s && (before =? after) then
        if metadata_move write op a then Some []
        else Some [[i; if write then 1 else 0; a; before]]
      else None
  | _, _ => None
  end.

Local Definition memory_argument op :=
  match op with
  | OReg _ | OImm _ | OPlt _ | OSym _ => false
  | _ => true
  end.

(** We check the stack limit, object flags and marking state
    at their expected addresses. The machine resolves a symbol
    through its linkage and [lea] computes an address without
    reading memory. Other unrecognized memory operands make
    the observation fail. *)
Local Definition trip_explicit i op width args s t : option (list (list Z)) :=
  match op, width, args with
  | "mov", Some "q", [OGotpcrel _; OReg _] => Some []
  | "mov", Some "q", [OReg r; a] => trip_move i true a r s t
  | "mov", Some "q", [a; OReg r] => trip_move i false a r s t
  | "cmp", Some "q", [OReg "rsp"; a] =>
      match trip_address a s with Some 32768 => Some [] | _ => None end
  | "cmp", Some "l", [OImm _; a] =>
      match trip_address a s with Some 20480 => Some [] | _ => None end
  | "test", Some "b", [OImm _; a] =>
      match trip_address a s with Some 8190 => Some [] | _ => None end
  | _, _, _ => None
  end.

Local Definition trip_line i l s t : option (list (list Z)) :=
  match l with
  | Ins "push" _ _ => if get_reg S64 RSP t =? 4096 then Some [] else None
  | Ins "leave" _ _ => if get_reg S64 RBP s =? 4096 then Some [] else None
  | Ins "ret" _ _ => if get_reg S64 RSP s =? 4104 then Some [] else None
  | Ins "lea" _ _ => Some []
  | Ins op width args =>
      if existsb memory_argument args then trip_explicit i op width args s t else Some []
  | _ => None
  end.

Fixpoint trip_accesses s (trace : procedure_trace) :=
  match trace with
  | [] => Some []
  | (i,t) :: rest =>
      match nth_error trip_code (Z.to_nat i), trip_accesses t rest with
      | Some l, Some tail =>
          option_map (fun rows => rows ++ tail) (trip_line i l s t)
      | _, _ => None
      end
  end.

(** ## The order of the two words

    The same two instructions store the pointer whether the
    [[aux]] array was present or had to be allocated. After
    reloading the pointer the code reads the value 95 through
    it. These observations cover every choice of undefined flags. *)

Definition trip_order hs s expected :=
  match run_trip hs s with
  | Some (_,_,trace) => trip_accesses s trace = Some expected
  | None => False
  end.

Definition trip_writes lower := [[69;1;12296;lower]; [70;1;8200;24584]].
Definition trip_reads lower := [[90;0;12296;lower]; [99;0;8200;24584]].
Definition trip_all_accesses := trip_writes 24576 ++ trip_reads 24576 ++ [[114;0;24584;95]].

Example trip_fast_order hs :
  trip_order hs (trip_machine 8200 24576 8200 12288 0) trip_all_accesses.
Proof. vm_compute. reflexivity. Qed.

Example trip_slow_order hs :
  trip_order hs (trip_machine 8200 24576 8200 0 1) trip_all_accesses.
Proof. vm_compute. reflexivity. Qed.

(** Each failure cuts off the sequence before the operation
    whose check failed. The last case stores and reloads a
    null lower without dereferencing the untrusted address. *)
Example trip_before_store hs :
  trip_order hs (trip_machine 8208 24576 8200 0 1) [].
Proof. vm_compute. reflexivity. Qed.

Example trip_before_reload hs :
  trip_order hs (trip_machine 8200 24576 8193 0 1) (trip_writes 24576).
Proof. vm_compute. reflexivity. Qed.

Example trip_before_dereference hs :
  trip_order hs (trip_machine 8200 0 8200 12288 1) (trip_writes 0 ++ trip_reads 0).
Proof. vm_compute. reflexivity. Qed.

(** ## Displaying the trace

    Each row starts with the instruction index and the registers,
    flags and top frame shown for [read_back]. The remaining fields
    show the extra registers, the array address and the two words
    at the destination. We choose zero for undefined flags. *)

Definition trip_row (event : Z * machine) :=
  let '(i,s) := event in
  let r := fun g => get_reg S64 g s in
  let f := fun flag => if flags s flag then 1 else 0 in
  let '(aux,address,lower) := trip_contents s in
  [i; r RSP; r RBP; r RAX; r RCX; r RDX; r RDI; r RSI; r R10; r R11;
   f CF; f ZF; f SF; f OF; read_at S64 (bytes s) 32784;
   r R8; r R9; r RBX; r R12; r R13; aux; address; lower].

Definition trip_trace dst lower slot aux mark :=
  let s := trip_machine dst lower slot aux mark in
  match run_trip (fun _ _ => false) s with
  | Some (_,_,trace) => map trip_row trace
  | None => []
  end.

Definition trip_access_trace dst lower slot aux mark :=
  let s := trip_machine dst lower slot aux mark in
  match run_trip (fun _ _ => false) s with
  | Some (_,_,trace) =>
      match trip_accesses s trace with Some rows => rows | None => [] end
  | None => []
  end.

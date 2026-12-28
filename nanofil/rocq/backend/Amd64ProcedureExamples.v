(** The source of [read_back] contains two unchecked loads.
    We compile it, enter the function at its exported label
    and follow the actual emitted lines. A valid argument
    returns the first word. Moving the argument by one word
    in either direction sends a different address to the
    access reporter. *)

From Stdlib Require Import String ZArith List Bool.
From Backend Require Import Asm Checks Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Flow Amd64HalfReachExamples Amd64Compiled
  Amd64CompiledExamples Amd64Procedure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller and the linker

    The incoming stack pointer addresses the return word.
    The thread carries a stack limit and the previous frame
    link. We initialize the header and the two payload words
    separately from the fresh frame, which starts empty. *)

Definition read_back_code :=
  match compile_allocated_checks CMCombined unchecked_reads with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition read_back_entry := "pizlonatedFIP1066_read_back".

Definition read_back_linkage :=
  mkLinkage (fun name =>
    if String.eqb name ".Lread_back..origin_c" then Some 12288
    else if String.eqb name ".Lread_back..chk.8.0.1" then Some 12352
    else None) (fun _ _ => None) no_stops.

Definition read_back_bytes limit :=
  let heap := write_at S64 half_data 8176 8208 in
  let stack := write_at S64 heap 4104 16384 in
  let thread := write_at S64 stack 6144 limit in
  write_at S64 thread 6160 4624.

Definition read_back_mapped a :=
  ((4032 <=? a) && (a <? 4112)) || ((6144 <=? a) && (a <? 6168)) ||
  ((8176 <=? a) && (a <? 8208)).

Definition read_back_machine p limit :=
  mkMachine (fun r =>
    match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144 | RDX => p | RCX => 8192
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false) (read_back_bytes limit) read_back_mapped.

Definition run_read_back hs p limit :=
  run_procedure read_back_linkage hs read_back_entry read_back_code (read_back_machine p limit).

(** Each row gives the index of the executed instruction
    and the values after it ran. The display chooses zero
    for undefined flags. The proofs below allow every choice. *)
Definition read_back_row (event : Z * machine) :=
  let '(i,s) := event in
  let r := fun g => get_reg S64 g s in
  let f := fun flag => if flags s flag then 1 else 0 in
  [i; r RSP; r RBP; r RAX; r RCX; r RDX; r RDI; r RSI; r R10; r R11;
   f CF; f ZF; f SF; f OF; read_at S64 (bytes s) 6160].

Definition read_back_trace p limit :=
  match run_read_back (fun _ _ => false) p limit with
  | Some (_,_,trace) => map read_back_row trace
  | None => []
  end.

(** To observe the payload loads we inspect the emitted
    instruction at each trace index. A read through RAX
    uses its value before the instruction executes. *)
Fixpoint read_back_loads (s : machine) (trace : procedure_trace) : list Z :=
  match trace with
  | [] => []
  | (i,t) :: rest =>
      let more := read_back_loads t rest in
      match nth_error read_back_code (Z.to_nat i) with
      | Some (Ins "mov" (Some "q") [OMem (LInt 0) "rax"; OReg _]) =>
          get_reg S64 RAX s :: more
      | _ => more
      end
  end.

(** ## The normal return

    The first load reads the second word into a temporary.
    The second load supplies the result register. The return
    restores the caller's frame pointer and advances the stack
    past the saved return address. *)

Example read_back_returns hs :
  match run_read_back hs 8192 2048 with
  | Some (Returned address,t,trace) =>
      read_back_loads (read_back_machine 8192 2048) trace = [8200;8192] /\
      address = 16384 /\ get_reg S64 RSP t = 4112 /\ get_reg S64 RBP t = 4608 /\
      get_reg S64 R11 t = 95 /\ get_reg S64 RDX t = 37 /\ get_reg S64 RAX t = 0 /\
      map (fun g => get_reg S64 g t) [RBX; R12; R13; R14; R15] = [17;18;19;20;21] /\
      read_at S64 (bytes t) 6160 = 4624
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** ## Reaching a failure handler

    When the argument points into the header, the first load
    can still read the first payload word. Starting at the
    last word instead makes the first check fail. Both paths
    link a frame before calling the reporter. *)

Definition reports_address hs p bad loads :=
  match run_read_back hs p 2048 with
  | Some (AccessFailure,t,trace) =>
      read_back_loads (read_back_machine p 2048) trace = loads /\
      get_reg S64 RDI t = bad /\ get_reg S64 RSI t = 8192 /\ get_reg S64 RDX t = 12352 /\
      get_reg S64 RBP t = 4096 /\ get_reg S64 RSP t = 4032 /\
      read_at S64 (bytes t) 6160 = 4040 /\ read_at S64 (bytes t) 4040 = 4624 /\
      read_at S64 (bytes t) 4048 = 12288 /\ read_at S64 (bytes t) 4056 = 8192
  | _ => False
  end.

Example read_back_below hs : reports_address hs 8184 8184 [8192].
Proof. vm_compute. repeat split. Qed.

Example read_back_above hs : reports_address hs 8200 8208 [].
Proof. vm_compute. repeat split. Qed.

(** Equality with the stack limit already raises the alarm.
    The frame pointer has been saved at this point, but the
    thread still names the previous frame. *)
Example read_back_stack_alarm hs :
  match run_read_back hs 8192 4032 with
  | Some (StackOverflow,t,trace) =>
      read_back_loads (read_back_machine 8192 4032) trace = [] /\
      get_reg S64 RSP t = 4032 /\ get_reg S64 RBP t = 4096 /\
      get_reg S64 RDI t = 6144 /\ read_at S64 (bytes t) 4096 = 4608 /\
      read_at S64 (bytes t) 6160 = 4624
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** ## Faults in the calling convention

    A missing stack byte must stop the runner even on the
    ordinary return path. These examples remove one byte
    from the saved frame pointer or the return word. A
    malformed register width must also stop the runner. *)

Local Definition without_byte s a :=
  mkMachine (regs s) (flags s) (bytes s) (fun x => mapped s x && negb (x =? a)).

Example missing_stack_byte hs :
  let run := fun a => run_procedure read_back_linkage hs read_back_entry read_back_code
                        (without_byte (read_back_machine 8192 2048) a) in
  run 4103 = None /\ run 4111 = None.
Proof. vm_compute. now split. Qed.

Example wrong_push_width rt hs s :
  procedure_step rt hs (Ins "push" (Some "q") [OReg "ebp"]) s = None.
Proof. reflexivity. Qed.

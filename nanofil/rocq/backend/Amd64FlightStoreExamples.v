(** These functions use the second word of a two-word object.
    We compile them and run the emitted code from the frame link
    through the access. The helper arguments show whether the
    machine used the computed address and the original lower
    bound. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Origin Amd64Atomic
  Amd64AllocatedExamples Amd64PointerExamples Amd64FunctionStore Amd64FunctionStoreExamples
  Amd64FlightSeparate Amd64FlightAtomicLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module SecondWord.
Import IRNotation.

Definition write_second atomic :=
  ir_fn{ "export" "write_pointer"(P %"p", P %"v") -> (RClass P) {
    @"entry":
      %"d" = %"p" +p #8;
      %"q" : A = (Check 0 8 Write 8) %"d";
      (RawStorePointer 0 (Tmp (TAtom "v")) (Tmp (TAtom "q")) (store_protocol atomic))
      => ret %"v"
  } }.

Definition read_second :=
  ir_fn{ "export" "read_pointer"(P %"p") -> (RClass P) {
    @"entry":
      %"d" = %"p" +p #8;
      %"q" : A = (Check 0 8 Read 8) %"d";
      %"x" : P = (RawLoadPointer 0 Validate.atomic_load_effects) %"q"
      => ret %"x"
  } }.
End SecondWord.
Import SecondWord.

Definition add_choice := EPlain 0 (separate_add (TAtom "p") (TAtom "d") 8).

Example write_second_selected atomic :
  Validate.valid [IFunc (write_second atomic)] = Some true /\
  block_choices (write_second atomic) =
    [[add_choice; EPlain 1 (store_instruction atomic (TAtom "d") None 8 Write 8 (Tmp (TAtom "v")))]].
Proof. destruct atomic; vm_compute; split; reflexivity. Qed.

Example read_second_selected :
  Validate.valid [IFunc read_second] = Some true /\
  block_choices read_second =
    [[add_choice; EPlain 1 (atomic_read_instruction (TAtom "d") None 8 Read 8 (TAtom "x"))]].
Proof. vm_compute. split; reflexivity. Qed.

(** We take the lines between the first read of the thread's
    frame pointer and the instruction that tears down the
    machine frame. This includes the return moves and the
    operation that restores the parent frame. *)
Fixpoint linked_body (started : bool) (ls : list line) : list line :=
  match ls with
  | [] => []
  | Ins "leave" None [] :: _ => []
  | Ins "mov" (Some "q") [OMem (LInt 16) "rdi"; OReg "rax"] as l :: rest =>
      l :: linked_body true rest
  | l :: rest =>
      if started then l :: linked_body true rest else linked_body false rest
  end.

Definition second_runtime :=
  mkLinkage
    (fun name => if String.eqb name (origin_label "read_pointer" "c")
                 then Some 49152 else symbol_address write_runtime name)
    (fun name call =>
       if String.eqb name atomic_load_symbol then
         let dst := get_reg S64 RDI call in
         let base := get_reg S64 RSI call in
         let shadow := read_at S64 (bytes call) (base - 8) + (dst - base) in
         let s := set_reg S64 RAX (read_at S64 (bytes call) dst) (clobber_scratch call) in
         Some (set_reg S64 RDX (read_at S64 (bytes call) shadow) s)
       else call_helper write_runtime name call) no_stops.

Definition run_second f atomic p :=
  match allocated_function f with
  | Some ls => run_flow second_runtime (fun _ _ => true) (linked_body false ls)
                 (set_reg S64 RDX p (incoming_store atomic))
  | None => None
  end.

(** Both stores change the second word and its shadow entry.
    The ordinary store calls the allocator and the barrier.
    The atomic store passes the address and the original lower
    bound to one helper. Both paths return the stored pointer
    and restore the thread's previous frame. *)
Example write_second_result atomic :
  match run_second (write_second atomic) atomic 8192 with
  | Some (None,t,trace) =>
      Some (map (read_at S64 (bytes t)) [8200;12296;32784], get_reg S64 RDX t, get_reg S64 RCX t,
            map (fun '(name,s) => (name, map (fun g => get_reg S64 g s)
              (if atomic then [RDI; RSI; RDX; RCX; R8] else [RDI; RSI]))) trace)
  | _ => None
  end = Some ([24584;24576;65536],24584,24576,
    if atomic then [("filc_store_ptr_atomic_outline",[32768;8200;8192;24584;24576])]
    else [("filc_object_ensure_aux_ptr_outline",[32768;8176]);
          ("filc_store_barrier_for_lower_slow",[32768;24576])]).
Proof. destruct atomic; vm_compute; reflexivity. Qed.

(** The load adds eight in place and copies the lower bound
    to a new slot. Its helper clobbers the caller's scratch
    registers before returning the two words. *)
Example read_second_result :
  match run_second read_second true 8192 with
  | Some (None,t,[(name,call)]) =>
      Some (name, get_reg S64 RDI call, get_reg S64 RSI call,
            get_reg S64 RDX t, get_reg S64 RCX t, read_at S64 (bytes t) 32784)
  | _ => None
  end = Some (atomic_load_symbol,8200,8192,28680,28672,65536).
Proof. vm_compute. reflexivity. Qed.

(** Starting one word later puts the computed address exactly
    at the end of the object. The check branches before either
    store protocol makes a call. The frame remains linked. *)
Example write_past_end atomic :
  match run_second (write_second atomic) atomic 8200 with
  | Some (Some target,t,[]) =>
      Some (target, get_reg S64 RAX t, get_reg S64 RCX t, read_at S64 (bytes t) 32784)
  | _ => None
  end = Some (".Lwrite_pointer..fail.8.1.8",8208,8192,4024).
Proof. destruct atomic; vm_compute; reflexivity. Qed.

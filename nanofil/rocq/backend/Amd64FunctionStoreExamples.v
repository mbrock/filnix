(** These examples compile a function that stores an incoming
    pointer through another pointer. They run the emitted code
    starting at the frame link and inspect the helper arguments
    and the two words of the stored pointer. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Origin Amd64AllocatedOrigin
  Amd64PointerExamples Amd64AllocatedExamples Amd64FunctionStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module StoreIR.
Import IRNotation.

Definition write_pointer atomic :=
  ir_fn{ "export" "write_pointer"(P %"p", P %"v") -> (RClass P) {
    @"entry":
      %"q" : A = (Check 0 8 Write 8) %"p";
      (RawStorePointer 0 (Tmp (TAtom "v")) (Tmp (TAtom "q")) (store_protocol atomic))
      => ret %"v"
  } }.

End StoreIR.
Import StoreIR.

Definition write_choice atomic :=
  EPlain 0 (store_instruction atomic (TAtom "p") None 8 Write 8 (Tmp (TAtom "v"))).

(** The allocator keeps the addresses in `%r12` and `%rbx`.
    The context records only the homes that these lines use. *)
Definition write_context atomic :=
  let slots := nm_of_list [(key_term KThread,8); (key_term KAux,16);
                           (key_term (KLower (KTmp (TAtom "p"))),48);
                           (key_term (KLower (KTmp (TAtom "v"))),40)] in
  let cx := mkCtx "write_pointer" slots nm_empty 64 64 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR12); (TAtom "v",HRbx)] in
  mkRCtx cx homes nm_empty [] true (module_symbols [IFunc (write_pointer atomic)]).

Definition write_segment atomic :=
  let rc := write_context atomic in
  let cx := rc_cx rc in
  link_lines cx false ++
  [ins "mov" "q" [reg "rdx"; reg "r12"];
   ins "mov" "q" [reg "rcx"; mem (-48) "rbp"];
   ins "mov" "q" [reg "r8"; reg "rbx"];
   ins "mov" "q" [reg "r9"; mem (-40) "rbp"];
   label (block_label cx (TAtom "entry"))] ++
  reinst_lines rc (TAtom "entry") (write_choice atomic).

(** Both functions pass validation and allocation. The emitter
    selects one instruction in the entry block of each function.
    Its lines follow the frame link and the incoming moves. *)
Example selected_pointer_store atomic :
  Validate.valid [IFunc (write_pointer atomic)] = Some true /\
  block_choices (write_pointer atomic) = [[write_choice atomic]] /\
  exists pre post, allocated_function (write_pointer atomic) =
    Some (pre ++ write_segment atomic ++ post).
Proof.
  split; [destruct atomic; vm_compute; reflexivity|].
  split; [destruct atomic; vm_compute; reflexivity|].
  set (code := match allocated_function (write_pointer atomic) with Some ls => ls | _ => [] end).
  exists (firstn 13 code), (skipn (13 + List.length (write_segment atomic)) code).
  destruct atomic; vm_compute; reflexivity.
Qed.

(** The frame ends at 4096. The incoming destination addresses
    the second word of the object at 8192. We start just after the
    prologue has saved the thread and the callee-saved registers. *)
Definition incoming_store (atomic : bool) :=
  let s := pointer_state 8200 8192 (if atomic then 12288 else 0) 28672 1 in
  let b := write_at S64 (bytes s) 32784 65536 in
  let b := write_at S64 b 4088 32768 in
  mkMachine (fun r => match r with
                     | RDI => 32768 | RDX => 8200 | RCX => 8192
                     | R8 => 24584 | R9 => 24576 | _ => regs s r end)
    (flags s) b (fun a => mapped s a || ((32784 <=? a) && (a <? 32792))).

(** The model for the atomic helper writes both words using the
    arguments at the call. The ordinary helpers clobber every
    caller-saved register before the store reloads its operands. *)
Definition write_runtime :=
  mkLinkage
    (fun name => if String.eqb name (origin_label "write_pointer" "c")
                 then Some 49152 else symbol_address pointer_runtime name)
    (fun name call =>
       if String.eqb name "filc_store_ptr_atomic_outline" then
         let dst := get_reg S64 RSI call in
         let base := get_reg S64 RDX call in
         let shadow := read_at S64 (bytes call) (base - 8) + (dst - base) in
         let b := write_at S64 (bytes call) dst (get_reg S64 RCX call) in
         let b := write_at S64 b shadow (get_reg S64 R8 call) in
         Some (set_bytes b (clobber_scratch call))
       else call_helper pointer_runtime name call) no_stops.

Definition run_write atomic :=
  run_flow write_runtime (fun _ _ => true) (write_segment atomic) (incoming_store atomic).

(** We inspect the frame from the thread and read the parent,
    the origin, the published address and the new lower bound. *)
Definition observe_write s :=
  let b := bytes s in
  let top := read_at S64 b 32784 in
  (top, read_at S64 b top, read_at S64 b (top + 8), read_at S64 b 8200, read_at S64 b 12296).

Example ordinary_store_reloads :
  match run_write false with
  | Some (None,t,trace) =>
      Some (observe_write t,
            map (fun '(name,s) => (name, get_reg S64 RDI s, get_reg S64 RSI s)) trace)
  | _ => None
  end = Some ((4032,65536,49152,24584,24576),
              [("filc_object_ensure_aux_ptr_outline",32768,8176);
               ("filc_store_barrier_for_lower_slow",32768,24576)]).
Proof. vm_compute. reflexivity. Qed.

Example atomic_store_origin :
  match run_write true with
  | Some (None,t,[(name,call)]) =>
      Some (observe_write t, name,
            read_at S64 (bytes call) (read_at S64 (bytes call) 32784 + 8),
            map (fun g => get_reg S64 g call) [RDI; RSI; RDX; RCX; R8])
  | _ => None
  end = Some ((4032,65536,49152,24584,24576), "filc_store_ptr_atomic_outline",
              49152, [32768;8200;8192;24584;24576]).
Proof. vm_compute. reflexivity. Qed.

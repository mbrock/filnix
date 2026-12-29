(** These examples run a checked load through a pointer and a
    byte index. We identify the selected instruction and its
    lines in a compiled function. We also exercise each spill
    choice with the same two input words. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Semantics Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Access Amd64Flow
  Amd64AllocatedExamples Amd64FlightIndex.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module IndexIR.
Import IRNotation.

Definition at_index :=
  ir_fn{ "export" "at_index"(P %"p", L %"i") -> (RClass L) {
    @"entry":
      %"v" = %"p" +p %"i";
      %"r" : A = (Check 0 8 Read 8) %"v";
      %"y" : L = (RawLoad LdL 0) %"r"
      => ret %"y"
  } }.

End IndexIR.
Import IndexIR.

Definition index_choice :=
  EFlightFused 0 1 (TAtom "v") Add (offset_args (TAtom "p") (Tmp (TAtom "i")))
    (LowerOf (Tmp (TAtom "p"))) (mkKind 8 false 8)
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "v")))).

(** The allocator puts both inputs in registers and replaces
    the pointer with the loaded word. The other configurations
    below move one or both inputs to frame slots. *)
Definition index_context (spill_p spill_i : bool) :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),40);
                           (key_term (KTmp (TAtom "p")),24);
                           (key_term (KTmp (TAtom "i")),32)] in
  let cx := mkCtx "at_index" slots nm_empty 64 56 nm_empty in
  let homes := nm_of_list ([(TAtom "y",HR10)] ++
    (if spill_p then [] else [(TAtom "p",HR10)]) ++
    (if spill_i then [] else [(TAtom "i",HR11)])) in
  mkRCtx cx homes nm_empty [] false (module_symbols [IFunc at_index]).

Definition index_code sp si := reinst_lines (index_context sp si) (TAtom "entry") index_choice.

Example dynamic_index_selected :
  Validate.valid [IFunc at_index] = Some true /\
  block_choices at_index = [[index_choice]] /\
  exists pre post, allocated_function at_index = Some
    (pre ++ [label (block_label (rc_cx (index_context false false)) (TAtom "entry"))] ++
      index_code false false ++ post).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  set (code := match allocated_function at_index with Some ls => ls | _ => [] end).
  exists (firstn 14 code), (skipn (15 + List.length (index_code false false)) code).
  vm_compute. reflexivity.
Qed.

(** Each input lives in exactly one place. We put zero in the
    unused home so that reading the wrong one changes the result. *)
Definition index_input (sp si : bool) p i :=
  let s := set_reg S64 R10 (if sp then 0 else p) indexed_input in
  let s := set_reg S64 R11 (if si then 0 else i) s in
  let m := write_at S64 (bytes s) 4072 (if sp then p else 0) in
  set_bytes (write_at S64 m 4064 (if si then i else 0)) s.

(** A negative byte index moves back from the end of the object.
    All four placements agree with the IR on the loaded word. *)
Example negative_index ge cfg hs sp si :
  let e := [(TAtom "p",WPtr (mkPtr 8208 (Obj (global_id 8192)))); (TAtom "i",WInt (-8))] in
  let result := observe_native hs (index_code sp si) (index_input sp si 8208 (-8)) in
  observe_ir ge cfg at_index e = result /\
  result = Some (Some (WInt (34 * 256 + 17)),34 * 256 + 17).
Proof. destruct sp, si; vm_compute; split; reflexivity. Qed.

(** The address calculation does not dereference its result.
    Even when the sum wraps to an unmapped address, the check
    reaches the failure label with that sum and the original
    lower bound. *)
Example wrapped_index hs sp si :
  match run_flow no_helpers hs (index_code sp si) (index_input sp si 8192 (-8193)) with
  | Some (Some target,t,[]) =>
      target = failure_label_aligned (rc_cx (index_context sp si)) 8 Read 8 /\
      get_reg S64 RAX t = 2 ^ 64 - 1 /\ get_reg S64 RCX t = 8192
  | _ => False
  end.
Proof. destruct sp, si; vm_compute; repeat split. Qed.

(** The addition itself must be able to read a
    spilled index. Removing the last byte of the spill makes
    the execution stop before it reaches the check. *)
Example unreadable_index hs :
  let s := index_input false true 8192 8 in
  let hole := mkMachine (regs s) (flags s) (bytes s)
                (fun x => negb (x =? 4071) && mapped s x) in
  run_flow no_helpers hs (index_code false true) hole = None.
Proof. vm_compute. reflexivity. Qed.

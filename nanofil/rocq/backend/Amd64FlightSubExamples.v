(** We compile a pointer subtraction and a copy that each feed
    a checked load. We compare the word the IR returns with
    the one the machine loads, then try the signed limits of
    the immediate operands. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Semantics Validate IRNotation.
From Backend Require Import Asm Plan PlanTerm Layout Abi EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Access Amd64Flow
  Amd64AllocatedExamples Amd64FlightIndex Amd64FlightIndexExamples Amd64FlightSub.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module Backward.
Import IRNotation.

Definition read_through form :=
  ir_fn{ "export" "at_index"(P %"p", L %"i") -> (RClass L) {
    @"entry":
      (form_flight (TAtom "p") (TAtom "v") form);
      %"r" : A = (Check 0 8 Read 8) %"v";
      %"y" : L = (RawLoad LdL 0) %"r"
      => ret %"y"
  } }.

End Backward.
Import Backward.

Local Definition subtract_index := SubOffset (Tmp (TAtom "i")).

Local Definition choice form :=
  EFlightFused 0 1 (TAtom "v") (form_op form) (form_args (TAtom "p") form)
    (LowerOf (Tmp (TAtom "p"))) (mkKind 8 false 8)
    (ALoad (TAtom "y") L LdL 0 (AtValue (Tmp (TAtom "v")))).

(** Both functions receive the pointer in the same register.
    In the copy case the unused index occupies a frame slot,
    so the pointer's root moves down by one word. *)
Local Definition copy_context :=
  let slots := nm_of_list [(key_term (KLower (KTmp (TAtom "p"))),48)] in
  let cx := mkCtx "at_index" slots nm_empty 64 64 nm_empty in
  let homes := nm_of_list [(TAtom "p",HR10); (TAtom "y",HR10)] in
  mkRCtx cx homes nm_empty [] false (module_symbols [IFunc (read_through CopyPointer)]).

Local Definition lines form rc :=
  reinst_lines rc (TAtom "entry") (choice form).

Local Definition selected_read form rc :=
  let f := read_through form in
  let code := match allocated_function f with Some ls => ls | _ => [] end in
  let body := lines form rc in
  Validate.valid [IFunc f] = Some true /\ block_choices f = [[choice form]] /\
  firstn (1 + List.length body) (skipn 14 code) =
    label (block_label (rc_cx rc) (TAtom "entry")) :: body.

Example subtract_selected : selected_read subtract_index (index_context false false).
Proof. vm_compute. repeat split. Qed.

Example copy_selected : selected_read CopyPointer copy_context.
Proof. vm_compute. repeat split. Qed.

(** Subtracting eight from a pointer just past the object
    reaches its last word. The same result holds for all four
    placements of the two operands. *)
Example subtract_index_result ge cfg hs sp si :
  let e := [(TAtom "p",WPtr (mkPtr 8208 (Obj (global_id 8192)))); (TAtom "i",WInt 8)] in
  let result := observe_native hs (lines subtract_index (index_context sp si))
                  (index_input sp si 8208 8) in
  observe_ir ge cfg (read_through subtract_index) e = result /\
  result = Some (Some (WInt (34 * 256 + 17)),34 * 256 + 17).
Proof. destruct sp, si; vm_compute; split; reflexivity. Qed.

Example copy_result ge cfg hs :
  let e := [(TAtom "p",WPtr (mkPtr 8200 (Obj (global_id 8192)))); (TAtom "i",WInt 8)] in
  let s := index_input false true 8200 8 in
  let s := set_bytes (write_at S64 (bytes s) 4048 8192) s in
  let result := observe_native hs (lines CopyPointer copy_context) s in
  observe_ir ge cfg (read_through CopyPointer) e = result /\
  result = Some (Some (WInt (34 * 256 + 17)),34 * 256 + 17).
Proof. vm_compute. split; reflexivity. Qed.

(** Negating a positive offset of [2^31] gives a displacement
    for [lea]. Subtracting the negative offset instead takes
    an immediate [sub]. An even wider offset goes through the
    count register. We choose each input so that subtraction
    reaches the same word, including across wraparound. *)
Local Definition subtract_constant hs sp n :=
  let p := wrap S64 (8200 + n) in
  let code := lines (SubOffset (Const n)) (index_context sp false) in
  observe_native hs code (index_input sp false p 0).

Example immediate_limits hs sp :
  map (subtract_constant hs sp) [2^31; -(2^31); 2^33; 0] =
    repeat (Some (Some (WInt (34 * 256 + 17)),34 * 256 + 17)) 4.
Proof. destruct sp; vm_compute; reflexivity. Qed.

(** Subtracting one word at the base fails the lower check.
    The branch carries the rejected address and the original
    lower bound, even with both operands spilled. *)
Example subtract_before_object hs :
  let rc := index_context true true in
  match run_flow no_helpers hs (lines subtract_index rc) (index_input true true 8192 8) with
  | Some (Some target,t,[]) =>
      target = failure_label_aligned (rc_cx rc) 8 Read 8 /\
      get_reg S64 RAX t = 8184 /\ get_reg S64 RCX t = 8192
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** We start with an unchecked loop that reads a word
    at p and writes it at p plus a displacement. It can
    then write the same value again at either address.
    Both positions can overlap, including when a later
    store changes the next trip's input.

    A store back at p uses bounds from the read and
    write permission from the first store. This tests
    whether the backend can keep both parts of the
    justification through a [[half_check|half check]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64Patch Amd64Overlay Amd64TwinWords
  Amd64WordMoves Amd64CopyLoop.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_store to := UStore Wl (Tmp (TAtom "y")) (operand to).

Definition relay_input d ws :=
  ULoad (TAtom "y") L LdL (operand Base) :: UCore (derive d) ::
    relay_store Derived :: map relay_store ws ++ map UCore copy_count.

Definition relay_trip ins :=
  ir_blk{
    @"loop" [ %"i" : L = phi("entry" => %"count", "loop" => %"next") ]:
      code (ins ++ copy_count)
      => br %"more" ? poll "loop" : "exit"
  }.

Definition relay_function d ws :=
  mkUFunc (TAtom "copy_loop") (TAtom "export") RVoid [(P,TAtom "p"); (L,TAtom "count")]
    [mkUBlock (TAtom "entry") [] [] ir{ goto "loop" };
     mkUBlock (TAtom "loop") (b_phis (relay_trip []))
       (relay_input d ws) ir{ br %"more" ? "loop" : "exit" };
     mkUBlock (TAtom "exit") [] [] ir{ ret void }].

Definition relay_source d ws :=
  PizlonateProof.enc_umodule [UIFunc (relay_function d ws)].

(** ## How the checks change

    The backend inserts a check for every access
    and a poll on the backedge. The optimizer keeps
    the first check and shortens the second. It drops
    all the checks for subsequent stores. *)

Definition relay_loop ins :=
  ir_fn{ "export" "copy_loop"(P %"p", L %"count") -> RVoid {
    @"entry": => goto "loop";
    (relay_trip ins);
    @"exit": => ret void
  } }.

Definition relay_load d :=
  ir[ %"chk0" : A = (Check 0 8 Read 1) %"p";
      %"y" : L = (RawLoad LdL 0) %"chk0";
      %"a" = %"p" +p #d ].

Definition relay_use name := RawStore Wl 0 (Tmp (TAtom "y")) (Tmp name).

Definition relay_check i to := Let (numbered i) A (Check 0 8 Write 1) [operand to].

Fixpoint relay_checks i ws :=
  match ws with
  | [] => []
  | to :: rest => relay_check i to :: relay_use (numbered i) :: relay_checks (i+1) rest
  end.

Definition relay_inserted d ws :=
  [IFunc (relay_loop (relay_load d ++ relay_checks 1 (Derived :: ws)))].

Definition relay_proof d :=
  if d =? 0 then ir{ %"chk1" : A = (Renew 0 8 Write 1) %"chk0", %"a" }
  else second_check (Some (other_bound d)).

Definition relay_at d to := if d =? 0 then Derived else to.

Definition relay_write to := relay_use (twin_name to).

Definition relay_body d ws :=
  relay_load d ++ relay_proof d :: relay_write Derived :: map relay_write ws.

Definition relay_module d ws := [IFunc (relay_loop (relay_body d ws))].

Definition relay_final d ws := relay_module d (map (relay_at d) ws).

Example relay_examples :
  final_module CMCombined (relay_source 1 [Base]) = Some (relay_final 1 [Base]) /\
  final_module CMCombined (relay_source (-8) [Base;Derived]) =
    Some (relay_final (-8) [Base;Derived]) /\
  final_module CMCombined (relay_source 0 [Base]) = Some (relay_module 0 [Derived]) /\
  valid (relay_module (-8) [Base]) = Some true.
Proof. vm_compute. repeat split. Qed.

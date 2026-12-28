(** We put the word moves inside a counted loop. Each
    trip checks the buffer and then copies words within
    it. The [[phi]] selects the initial count at entry
    and the decremented count on the backedge. A poll
    on that edge can call the runtime. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Import IRNotation.
From Backend Require Import Amd64Patch Amd64WordMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_count :=
  ir[ %"next" : L = Sub %"i", #1;
      %"more" : W = (Cmp Ne L) %"next", #0 ].

Definition copy_trip n s d ms :=
  ir_blk{
    @"loop" [ %"i" : L = phi("entry" => %"count", "loop" => %"next") ]:
      code (move_insts n s d ms ++ copy_count)
      => br %"more" ? poll "loop" : "exit"
  }.

Definition copy_loop n s d ms :=
  ir_fn{ "export" "copy_loop"(P %"p", L %"count") -> RVoid {
    @"entry": => goto "loop";
    (copy_trip n s d ms);
    @"exit": => ret void
  } }.

Definition loop_module n s d ms := [IFunc (copy_loop n s d ms)].

Definition copy_loops md :=
  exists n s d ms, n <= 2147483647 /\ md = loop_module n s d ms.

Example loop_boundaries :
  valid (loop_module 16 0 1 slide) = Some false /\
  valid (loop_module 16 0 1 [Move Write 8]) = Some true /\
  valid (loop_module 16 0 8 []) = Some true /\
  valid (loop_module 15 0 1 slide) = Some false /\
  valid (loop_module 16 9 1 []) = Some false.
Proof. vm_compute. repeat split. Qed.

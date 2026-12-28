(** This function writes two words through related pointers.
    The second word may overlap the first or lie far from it.
    Later stores can write either word in any order. If the
    first store succeeds, the sign of the offset tells the
    optimizer which bound still needs a test at the second.

    An empty tail leaves only the second pointer live at
    the addition. A long run of stores through that pointer
    can make it more valuable to the allocator than the
    argument. We let the compiler make both decisions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64Patch Amd64Overlay.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition write_to := (destination * Z)%type.

Definition whole (w : write_to) :=
  ChangeAt (fst w) LongField (snd w).

Definition twin_changes y ws := changes LongField y (map whole ws).

Definition twin_source x d y ws := ordinary_source x d (twin_changes y ws).

Definition second_check (side : option bound) :=
  match side with
  | None => ir{ %"chk1" : A = (Check 0 8 Write 1) %"a" }
  | Some b => ir{ %"chk1" : A = (HalfCheck b 0 8 Write 1) %"chk0", %"a" }
  end.

Definition twin_name to :=
  match to with Base => TAtom "chk0" | Derived => TAtom "chk1" end.

Definition twin_store (w : write_to) :=
  RawStore Wl 0 (Const (snd w)) (Tmp (twin_name (fst w))).

Definition twin_insts x d y side ws :=
  ir[ %"chk0" : A = (Check 0 8 Write 1) %"p";
      store Wl [%"chk0" + 0] <- #x ] ++
  flight d :: second_check side :: ir{ store Wl [%"chk1" + 0] <- #y } ::
  map twin_store ws.

Definition twin_function x d y side ws :=
  ir_fn{ "export" "patch"(P %"p") -> RVoid {
    @"entry": code (twin_insts x d y side ws) => ret void
  } }.

Definition twin_module x d y side ws := [IFunc (twin_function x d y side ws)].

Definition twin_words md :=
  exists x d y side ws, -2147483648 <= d <= 2147483647 /\ d <> 0 /\
    md = twin_module x d y side ws.

Definition other_bound d := if d <? 0 then Lower else Upper.

Definition alternate_words := [(Base,3); (Derived,4); (Base,5)].

Example across_word :
  final_module CMCombined (twin_source 1 4 2 alternate_words) =
    Some (twin_module 1 4 2 (Some Upper) alternate_words) /\
  valid (twin_module 1 4 2 (Some Lower) alternate_words) <> Some true.
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

Example earlier_word :
  final_module CMCombined (twin_source 1 (-8) 2 []) =
    Some (twin_module 1 (-8) 2 (Some Lower) []) /\
  valid (twin_module 1 (-8) 2 (Some Upper) []) <> Some true.
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

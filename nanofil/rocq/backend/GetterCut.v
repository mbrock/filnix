(** A call through the linkage table can enter a compiled getter.
    The caller must leave room for its return address and supply the
    provider's memory contract unless a packet visit covers the call. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  Layout SelectRep SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin DirectManifest NextChoice DirectProvider PacketVisit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Cut.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Definition physical i D j q (_:BufferedOrigin.binding) c p x u :=
  forall key, helper_form x = ins0 "call" [plt key] ->
  (exists accept, PacketVisit.visit files locate relocate V i D c p x u accept) \/
  exists n m, x = ins0 "call" [plt (DirectProvider.sym_of n)] /\
    DirectProvider.check files locate relocate V i n = true /\
    (value_only_import (program (files i)) n \/ outside_name (program (files i)) n) /\
    getter_route files locate i j q n /\ represents_memory (active_world V i D) u m /\
    limit u = limit (call_machine c) /\ limit u - stack_slack <= stack u - 8 /\
    stack u <= stack (call_machine c) /\
    DirectProvider.contract files locate relocate V i D (BufferedOrigin.lender c).
End Cut.

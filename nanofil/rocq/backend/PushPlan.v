(** A call across files suspends one caller. We choose that caller once,
    then check every way the linked program can explain the step. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File Gimso
  SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin DirectManifest NextChoice Push Spine SharedExit SelectReturn ImagePolicy.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Plan.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Local Abbreviation binding := BufferedOrigin.binding.
Local Abbreviation stack := (list (@suspended count * binding)).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Definition actual (_ : @suspended count) (_ : binding) (i caller : id) D c (_ : binding) v :=
  caller = i -> exists o m, SharedExit.at_label (extra:=extra) raw V providers i D c c
    (Returned (SelectReturn.caller_pc (call_machine c))) v o m.
Definition return_to (rest:stack) c :=
  match rest with
  | [] => c = first
  | (f,_)::_ => SelectReturn.caller_pc (call_machine c) = address_of (addr (files (FunctionImage.owner f))) (resume f)
  end.
Definition body_point rest i c how p u :=
  tied c how /\ return_to rest c /\ ImagePolicy.prefix files locate relocate i c p u.
Variable body : stack -> id -> footprint -> function_call -> binding -> nat -> machine -> Prop.
Variable visit : stack -> id -> id -> footprint -> function_call -> binding -> nat -> machine -> Prop.
Definition invariant rest i caller D c how p u :=
  (caller = i /\ body_point rest i c how p u /\ body rest i D c how p u) \/
  (caller <> i /\ visit rest i caller D c how p u).
Let crossing := Push.crossing files locate relocate start first (BufferedOrigin.lender first).
Let why := explains_extended_roots (extra:=extra) files locate units relocate V L start first.
Definition Every := forall log i p u j q v rest D c how,
  crossing log i p u j q v -> why log rest i i D c how -> invariant rest i i D c how p u ->
  Push.handlers (extra:=extra) files locate units relocate V L first invariant i p u j q v rest D c how.
Definition Choose := forall log i p u j q v, crossing log i p u j q v ->
  Spine.covers (extra:=extra) files locate units relocate V L start first invariant log i p u ->
  Spine.suspend (extra:=extra) files locate units relocate V L start first (BufferedOrigin.lender first) invariant actual log i p u j q.
End Plan.
End PrivateRoots.

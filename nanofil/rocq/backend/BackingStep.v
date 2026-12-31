(** A packet caller lends the next function its stack and thread header.
    The next [[frame]] starts lower on the same stack. Its loan therefore
    fits even when the packet caller has no incoming stack arguments.
    No top-level theorem uses this stack proof yet. *)
From Stdlib Require Import List ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Values Syntax Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64File SelectTerms SelectRep SelectRuntime SelectContext
  SelectIndirectLink SelectRetained SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin BufferedEvent FastEvent GenericMiss Refusal Amd64AuditWorld PacketRoot
  SelectCrossMap SelectLibrary LinkedIR.
Import ListNotations.
Local Open Scope Z_scope.
Definition stack_backed c := let s := call_machine c in
  backing (limit s - stack_slack) (Amd64AuditWorld.World s (call_memory c) (fun _ => false) (fun _ => CNone)).

(** The fixed entry contract maps the stack and the thread header. *)
Lemma initial w md c : ready w md c -> stack_backed c.
Proof.
  intro R. destruct (proj2 (proj1 (initial_call _ _ _ R))) as
    (spec & env & _ & _ & _ & Init & (_ & _ & _ & Back) & _).
  unfold stack_backed. rewrite Init. exact Back.
Qed.

(** The child moves down the stack without moving the thread header.
    Its required bytes therefore lie inside the parent's loan. *)
Lemma core parent child F : stack_backed parent -> outer F = call_machine parent ->
  (forall x, loan F x -> mapped (call_machine child) x = mapped (outer F) x) ->
  limit (call_machine child) = limit (outer F) -> tls (call_machine child) = tls (outer F) ->
  stack (call_machine child) <= stack (outer F) ->
  (forall x, limit (call_machine parent) - stack_slack <= x < stack (call_machine parent) + 8 \/
     tls (call_machine parent) <= x < tls (call_machine parent) + 24 -> loan F x) ->
  stack_backed child.
Proof.
  intros (Low & Sep & Map) Base Keep Lim Thread Below Lent.
  rewrite Base in Keep,Lim,Thread,Below.
  set (s := call_machine parent) in *. set (t := call_machine child) in *.
  change (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) in Sep.
  change (0 <= limit t - stack_slack /\
    (tls t + 24 <= limit t - stack_slack \/ stack t + 8 <= tls t) /\
    forall x, limit t - stack_slack <= x < stack t + 8 \/ tls t <= x < tls t + 24 -> mapped t x = true).
  split; [now rewrite Lim|]. split; [lia|]. intros x X.
  assert (Old : limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24) by lia.
  rewrite Keep; [exact (Map x Old)|exact (Lent x Old)].
Qed.

(** A fixed caller lends the whole range, even with no stack arguments. *)
Lemma fixed_loan o x : limit (call_machine o) - stack_slack <= x < stack (call_machine o) + 8 \/
  tls (call_machine o) <= x < tls (call_machine o) + 24 -> lent o x.
Proof. intros [A|B]; [now apply lent_stack|right; now left]. Qed.

(** Converting the arguments leaves the physical lender unchanged. *)
Lemma any_loan o x : limit (call_machine o) - stack_slack <= x < stack (call_machine o) + 8 \/
  tls (call_machine o) <= x < tls (call_machine o) + 24 -> BufferedOrigin.lent o x.
Proof.
  intro Old. apply (proj1 (BufferedOrigin.lender_loan o x)). unfold BufferedOrigin.lender.
  destruct (BufferedOrigin.buffered o); destruct Old; [apply lent_stack|right; left|apply lent_stack|right; left]; assumption.
Qed.

(** A fixed caller can enter a fast function directly. *)
Lemma push_fixed w md parent F child : stack_backed parent ->
  SelectCrossMap.provenance w md parent F child -> entered F w child -> stack_backed child.
Proof.
  intros Space (_ & _ & Base & Loan & _) (_ & _ & _ & Keep & _ & Lim & Thread & Below & _).
  refine (core parent child F Space Base Keep Lim Thread Below _). rewrite Loan. apply fixed_loan.
Qed.

(** Either binding can supply the loan for a fast call. *)
Lemma push_fast w md parent how F child : stack_backed parent ->
  BufferedOrigin.fast w md parent how F child -> entered F w child -> stack_backed child.
Proof.
  intros Space [(_ & _ & Base & Loan & _) _] (_ & _ & _ & Keep & _ & Lim & Thread & Below & _).
  refine (core parent child F Space Base Keep Lim Thread Below _). rewrite Loan. apply any_loan.
Qed.

(** A named variadic call keeps the fixed caller's loan. *)
Lemma push_named w md parent F child args : stack_backed parent ->
  generic_provenance w md parent F child args -> entered_generic F w child args -> stack_backed child.
Proof.
  intros Space (_ & _ & Base & Loan & _) (_ & _ & _ & Keep & Lim & Thread & Below & _).
  refine (core parent child F Space Base Keep Lim Thread Below _). rewrite Loan. apply fixed_loan.
Qed.

(** The adapter's own entry contract suffices at a variadic root. *)
Lemma initial_generic w md c : PacketRoot.Generic.ready w md c -> stack_backed c.
Proof.
  intro R. destruct (PacketRoot.Generic.initial_call _ _ _ R) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & Back & _).
  exact Back.
Qed.

(** The buffer supplies the arguments while the parent lends the stack. *)
Lemma push w md parent how F child args : stack_backed parent ->
  BufferedOrigin.generic w md parent how F child args -> entered_generic F w child args -> stack_backed child.
Proof.
  intros Space [(_ & _ & Base & Loan & _) _]
    (_ & _ & _ & Keep & Lim & Thread & Below & _).
  refine (core parent child F Space Base Keep Lim Thread Below _). rewrite Loan. apply any_loan.
Qed.

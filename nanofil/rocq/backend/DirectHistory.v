(** Several IR calls may explain the same machine registers. We keep
    every explanation until the callee returns. If each one accepts
    the result, the caller recovers exactly the explanations it had
    before it made the call. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics.
From Backend Require ImageViews.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File Gimso SelectRuntime
  SelectCrossEdge FunctionImage.
From Backend Require LinkedIR SelectReturn ImageHistory.
From Backend Require ReturnCut StackWindow.
Import ListNotations.

Section History.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Let account := explains files locate units V L start first.
Local Abbreviation seen := (ImageHistory.seen files locate units V L start first).
Local Abbreviation same := (ImageHistory.same files locate units V L start first).
Definition actual i D c v := exists o m, ReturnCut.result L (ImageViews.active_world V i D) (env (files i)) c
  (Returned (SelectReturn.caller_pc (call_machine c))) v o m.
(** A getter runs in the provider's file on behalf of the caller. It
    satisfies the saved frame without returning from an IR function. *)
Definition accepts_all log i j q v := forall rest caller D c, account log rest i caller D c ->
  exists frame tail, rest = frame :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v /\
    (caller = i -> actual i D c v) /\ StackWindow.full first v.

Local Abbreviation replay := (ImageHistory.replay files locate relocate).
Local Abbreviation returning := (ImageHistory.returning files locate relocate).

Variable holds : list (@suspended count) -> id -> id -> footprint -> function_call -> nat -> machine -> Prop.
Local Abbreviation covers := (ImageHistory.covers files locate units V L start first holds).

Local Unset Elimination Schemes.
(** A function can call other functions before returning to its caller.
    Those calls add events to the log. Once they return, the same
    callers are waiting for the same results as before. *)
Inductive stack : list event -> id -> nat -> machine -> Prop :=
| layer log i p u : seen log i -> covers log i p u ->
    (forall later j q v, same log later i -> accepts_all log i j q v -> returning i p u j q v ->
      stack (back i j q v :: later) j q v) -> stack log i p u.

Lemma advance log i p u q v : stack log i p u -> replay i p u i q v -> covers log i q v -> stack log i q v.
Proof.
  intros Stack Steps Now. inversion Stack as [???? Seen _ Resume]; subst.
  constructor; [exact Seen|exact Now|]. intros later j r t Same All Return.
  apply Resume; [exact Same|exact All|]. intros s a history n Run Depth.
  destruct (Steps _ _ _ _ Run Depth) as (more & Next & Size). exact (Return _ _ _ _ Next Size).
Qed.

Definition suspend log i p u j q := forall rest caller D c, account log rest i caller D c ->
  caller = i /\ exists frame owner' D' child,
    account (into i p u j q :: log) (frame :: rest) j owner' D' child /\
    owner frame = i /\ resume frame = S p /\ saved frame = D /\ parent frame = c /\
    forall v, accepts frame v -> (owner' = j -> actual j D' child v) -> StackWindow.full first v ->
      replay i p u i (S p) v -> holds rest i i D c (S p) v.

Lemma enter log i p u op suf args h j q v :
  stack log i p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  suspend log i p u j q -> covers (into i p u j q :: log) j q v -> stack (into i p u j q :: log) j q v.
Proof.
  intros Stack At Step Push Cover. inversion Stack as [???? Seen _ Resume]; subst.
  destruct Seen as (r & a & d & f & Old).
  destruct (Push _ _ _ _ Old) as (_ & frame & owner' & D' & child & New & Owner & Pc & _).
  constructor; [now exists (frame :: r),owner',D',child|exact Cover|].
  intros later k b t Same All Return.
  destruct (All _ _ _ _ New) as (fr & tail & Eq & K & B & _). injection Eq as Eq _; subst fr. rewrite Owner in K. rewrite Pc in B. subst k b.
  assert (Replay : replay i p u i (S p) t).
  { intros s z history n Run Depth. apply (Return s z (into i p u j q :: history) n).
    - exact (execute files locate relocate s z history i p u op suf args h j q (Some (into i p u j q)) v Run At Step).
    - now apply deeper. }
  assert (Restore : forall rest caller D c, account log rest i caller D c ->
    account (back j i (S p) t :: later) rest i caller D c /\ holds rest i caller D c (S p) t).
  { intros rest caller D c Before. destruct (Push _ _ _ _ Before) as (-> & g & e & R & z & InChild & G & Q & Saved & Parent & Continue).
    destruct (All _ _ _ _ InChild) as (g' & rest' & Eq & _ & _ & Accept & Actual & Full). injection Eq as Eq _; subst g'.
    split; [|now apply Continue]. pose proof (pop _ _ _ _ _ _ _ later rest g j e R z t (proj1 (Same _ _ _ _) InChild) Accept) as After.
    now rewrite G,Q,Saved,Parent in After. }
  assert (Before : forall rest caller D c, account (back j i (S p) t :: later) rest i caller D c -> account log rest i caller D c).
  { intros rest caller D c After. unfold account in After. inversion After; subst.
    match goal with H : explains _ _ _ _ _ _ _ later _ _ _ _ _ |- _ =>
      pose proof (proj2 (Same _ _ _ _) H) as Earlier end.
    unfold account in Earlier. inversion Earlier; subst; assumption. }
  constructor.
  - exists r,a,d,f. exact (proj1 (Restore _ _ _ _ Old)).
  - intros rest caller D c Done. exact (proj2 (Restore _ _ _ _ (Before _ _ _ _ Done))).
  - intros final dest pc y More Accepted Back. apply Resume.
    + intros rest caller D c. split.
      * intro E. exact (proj1 (More _ _ _ _) (proj1 (Restore _ _ _ _ E))).
      * intro E. exact (Before _ _ _ _ (proj2 (More _ _ _ _) E)).
    + intros rest caller D c E. exact (Accepted _ _ _ _ (proj1 (Restore _ _ _ _ E))).
    + intros s z history n Run Depth. destruct (Replay _ _ _ _ Run Depth) as (more & Next & Size). exact (Back _ _ _ _ Next Size).
Qed.
End History.

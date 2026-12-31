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
From Backend Require LinkedIR.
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
Let run := reaches files locate relocate.

Definition seen log i := exists rest caller D c, account log rest i caller D c.
Definition same log later i := forall rest caller D c,
  account log rest i caller D c <-> account later rest i caller D c.
Definition accepts_all log i j q v := forall rest caller D c, account log rest i caller D c ->
  exists frame tail, rest = frame :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v.

(** The caller needs the actual execution from its own entry. We can
    append a completed call to that execution at any nesting depth. *)
Definition replay i p u j q v := forall s a log n, run s a log i p u -> depth log n ->
  exists later, run s a later j q v /\ depth later n.
Definition returning i p u j q v := forall s a log n, run s a log i p u -> depth log (S n) ->
  exists later, run s a later j q v /\ depth later n.

(** ## How a call restores its callers *)

(** A function may call other functions before it returns. Whatever
    information we save with the return address, we must restore all
    the callers that were waiting and no others. *)
Section RoundTrip.
Context {R C : Type}.
Variable why : list (@event count) -> R -> id -> id -> footprint -> C -> Prop.
Variable valid : R -> id -> id -> footprint -> C -> nat -> machine -> Prop.
Variable receipt : R -> id -> id -> footprint -> C -> id -> nat -> machine -> Prop.
Variable live : list (@event count) -> id -> nat -> machine -> Prop.
Let present log i := exists r a d c, why log r i a d c.
Let unchanged log later i := forall r a d c, why log r i a d c <-> why later r i a d c.
Let ready_at log i p u := forall r a d c, why log r i a d c -> valid r i a d c p u.
Let resume_from log i p u := forall later k b t, unchanged log later i ->
  (forall r a d c, why log r i a d c -> receipt r i a d c k b t) ->
  returning i p u k b t -> live (back i k b t :: later) k b t.

(** Each caller selects a child. Its receipt fixes the return address
    and gives the caller enough evidence to continue there. Conversely,
    every restored frame must come from a caller that made this call. *)
Lemma enter_with log i p u op suf args h j q v :
  (forall l k b t, present l k -> ready_at l k b t -> resume_from l k b t -> live l k b t) ->
  present log i -> resume_from log i p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  let pushed := into i p u j q :: log in
  ready_at pushed j q v ->
  (forall r a d c, why log r i a d c -> exists s e f x, why pushed s j e f x /\
    forall later k b t, why later s j e f x -> receipt s j e f x k b t ->
      k = i /\ b = S p /\ (replay i p u i (S p) t ->
        why (back j i (S p) t :: later) r i a d c /\ valid r i a d c (S p) t)) ->
  (forall later t, unchanged pushed later j -> forall r a d c,
    why (back j i (S p) t :: later) r i a d c -> why log r i a d c) -> live pushed j q v.
Proof.
  intros Build (r & a & d & c & Old) Resume At Step pushed Cover Choose Before.
  destruct (Choose _ _ _ _ Old) as (s & e & f & x & Child & Continue).
  apply Build; [now exists s,e,f,x|exact Cover|]. intros later k b t Same All Return.
  destruct (Continue later k b t (proj1 (Same _ _ _ _) Child) (All _ _ _ _ Child)) as (-> & -> & _).
  assert (Replay : replay i p u i (S p) t).
  { intros src z history n Run Depth. apply (Return src z (into i p u j q :: history) n).
    - exact (execute files locate relocate src z history i p u op suf args h j q (Some (into i p u j q)) v Run At Step).
    - now apply deeper. }
  assert (Restore : forall rest caller D call, why log rest i caller D call ->
    why (back j i (S p) t :: later) rest i caller D call /\ valid rest i caller D call (S p) t).
  { intros rest caller D call Was. destruct (Choose _ _ _ _ Was) as (g & w & m & y & In & K).
    exact (proj2 (proj2 (K later _ _ _ (proj1 (Same _ _ _ _) In) (All _ _ _ _ In))) Replay). }
  specialize (Before later t Same). apply Build.
  - exists r,a,d,c. exact (proj1 (Restore _ _ _ _ Old)).
  - intros rest caller D call Done. exact (proj2 (Restore _ _ _ _ (Before _ _ _ _ Done))).
  - intros final dest pc y More Accepted Back. apply Resume.
    + intros rest caller D call. split.
      * intro E. exact (proj1 (More _ _ _ _) (proj1 (Restore _ _ _ _ E))).
      * intro E. exact (Before _ _ _ _ (proj2 (More _ _ _ _) E)).
    + intros rest caller D call E. exact (Accepted _ _ _ _ (proj1 (Restore _ _ _ _ E))).
    + intros src z history n Run Depth. destruct (Replay _ _ _ _ Run Depth) as (more & Next & Size).
      exact (Back _ _ _ _ Next Size).
Qed.
End RoundTrip.

Lemma before_call log i p u j q later t : same (into i p u j q :: log) later j ->
  forall rest caller D c, account (back j i (S p) t :: later) rest i caller D c -> account log rest i caller D c.
Proof.
  intros Same rest caller D c After. unfold account in After. inversion After; subst.
  match goal with H : explains _ _ _ _ _ _ _ later _ _ _ _ _ |- _ =>
    pose proof (proj2 (Same _ _ _ _) H) as Earlier end.
  unfold account in Earlier. inversion Earlier; subst; assumption.
Qed.

Variable holds : list (@suspended count) -> id -> id -> footprint -> function_call -> nat -> machine -> Prop.
Definition covers log i p u := forall rest caller D c, account log rest i caller D c -> holds rest i caller D c p u.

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
    forall v, accepts frame v -> replay i p u i (S p) v -> holds rest i i D c (S p) v.

Lemma enter log i p u op suf args h j q v :
  stack log i p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  suspend log i p u j q -> covers (into i p u j q :: log) j q v -> stack (into i p u j q :: log) j q v.
Proof.
  intros Stack At Step Push Cover. inversion Stack as [???? Seen _ Resume]; subst.
  refine (enter_with account holds _ stack log i p u op suf args h j q v
    layer Seen Resume At Step Cover _ (before_call log i p u j q)).
  intros rest caller D c Old.
  destruct (Push _ _ _ _ Old) as (-> & g & e & R & z & Child & G & Q & Saved & Parent & Continue).
  exists (g :: rest),e,R,z. split; [exact Child|].
  intros later k b t New (fr & tail & Eq & K & B & Accept). injection Eq as Eq _; subst fr.
  split; [congruence|]. split; [congruence|]. intro Replay. split; [|now apply Continue].
  pose proof (pop _ _ _ _ _ _ _ later rest g j e R z t New Accept) as After.
  now rewrite G,Q,Saved,Parent in After.
Qed.
End History.

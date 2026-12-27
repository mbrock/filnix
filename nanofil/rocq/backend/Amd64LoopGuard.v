(** An access in a loop can execute many times with different
    pointers. We recover the preceding guard for a particular
    visit to the access. The caller supplies the trace of the
    procedure, including backward branches and the processor's
    choices of undefined flags on each visit.

    An instruction immediately after another instruction has
    only one possible predecessor. A jump targets a label, and
    a label occupies a line of its own. We use this fact once
    for each instruction of the [[check]]. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Machine
  Amd64Flow Amd64Access Amd64Guarded Amd64Gimso Amd64Procedure
  Amd64ProcedureFlow Amd64ProcedureLoop Amd64LoopPredecessor.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Recovering a straight run of instructions

    A trace event gives the index of the executed line and the
    resulting state. The trace prefix preceding an event
    therefore determines the input to that instruction. *)

Definition at_event s tr n := state_after s (firstn n tr).

Definition instruction_only l :=
  match l with Ins _ _ _ => True | _ => False end.

Lemma guard_instructions cx side n rights al :
  Forall instruction_only (guard_lines cx side n rights al).
Proof.
  unfold guard_lines. destruct side as [[]|]; cbn [aligned_check heap_check].
  all: cbv beta iota zeta delta
    [access_check upper_check write_check align_check ck_align ck_write ck_size].
  all: repeat match goal with
       | |- context [if ?c then _ else _] => destruct c
       end; repeat constructor.
Qed.

Local Lemma continued_shared rt h l s u :
  shared_line l -> procedure_step rt h l s = Some (Continue None,u) ->
  flow_step rt h l s = Some (None,u,[]).
Proof.
  intros Shared Step. rewrite Shared in Step.
  destruct (flow_step rt h l s) as [[[dst t] [|c calls]]|]; try discriminate.
  injection Step as -> ->. reflexivity.
Qed.

Definition placed_at (code : list line) pc (body : list line) :=
  forall k l, nth_error body k = Some l -> nth_error code (pc+k) = Some l.

Lemma placed_in_piece pre body post :
  placed_at (pre ++ body ++ post) (List.length pre) body.
Proof.
  intros k l Line. rewrite nth_error_app2 by lia.
  rewrite Nat.add_sub_swap by lia. rewrite Nat.sub_diag, Nat.add_0_l.
  rewrite nth_error_app1; [exact Line|]. apply nth_error_Some. now rewrite Line.
Qed.

Fixpoint flags_from (hs : nat -> nat -> havoc) tick pc i :=
  match i with O => hs tick pc | S j => flags_from hs (S tick) (S pc) j end.

Lemma preceding_instructions fuel rt hs entry code s why t tr pc body n out :
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  placed_at code pc body ->
  Forall instruction_only body -> Forall shared_line body ->
  nth_error tr n = Some (Z.of_nat (pc + List.length body),out) ->
  exists k first,
    n = k + List.length body /\
    nth_error tr k = Some (Z.of_nat pc,first) /\
    run_flow rt (flags_from hs k pc) body (at_event s tr k) =
      Some (None,at_event s tr n,[]).
Proof.
  intros Run Here Inst. revert pc Here.
  induction Inst as [|l body Insn Rest IH]; intros pc Here Shared Seen.
  - rewrite Nat.add_0_r in Seen. exists n,out.
    split; [now rewrite Nat.add_0_r|]. exact (conj Seen eq_refl).
  - apply Forall_cons_iff in Shared as [Shared More].
    assert (Suffix : placed_at code (S pc) body).
    { intros j m Line. rewrite Nat.add_succ_l, <- Nat.add_succ_r.
      exact (Here (S j) _ Line). }
    cbn [List.length] in Seen. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Seen.
    destruct (IH _ Suffix More Seen) as (k & first & Count & At & Flow).
    destruct l as [| |op suffix args|]; try contradiction.
    pose proof (Here O _ eq_refl) as Line. rewrite Nat.add_0_r in Line.
    destruct (loop_predecessor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run At Line)
      as (j & input & -> & Prior & Step).
    exists j,input. split; [cbn [List.length]; lia|]. split; [exact Prior|].
    unfold run_flow, at_event. cbn [forward flags_from].
    rewrite (continued_shared _ _ _ _ _ Shared Step), record_empty.
    unfold at_event in Flow. rewrite (state_after_event _ _ _ _ _ Prior) in Flow.
    exact Flow.
Qed.

(** ## The guard on this visit

    Let the event at position n be the first instruction of
    the raw sequence. Subtracting the length of the guard
    selects its first event. This works even if a back edge
    led to an earlier visit with a different address. *)

Definition guard_start n (prefix : list line) := n - List.length prefix.

Theorem visit_guard fuel rt hs entry pre prefix rest s why t tr n out :
  let pc := List.length pre in
  let k := guard_start n prefix in
  Forall instruction_only prefix -> Forall shared_line prefix ->
  run_loop fuel rt hs entry (pre ++ prefix ++ rest) s = Some (why,t,tr) ->
  nth_error tr n = Some (Z.of_nat (pc + List.length prefix),out) ->
  List.length prefix <= n /\
  (exists first, nth_error tr k = Some (Z.of_nat pc,first)) /\
  run_flow rt (flags_from hs k pc) prefix (at_event s tr k) =
    Some (None,at_event s tr n,[]).
Proof.
  intros pc k Inst Shared Run At.
  destruct (preceding_instructions fuel rt hs entry _ s why t tr pc prefix n out
    Run (placed_in_piece pre prefix rest) Inst Shared At)
    as (start & first & Count & Seen & Flow).
  assert (Index : k = start) by (unfold k, guard_start; lia).
  rewrite Index. split; [lia|]. split; [exists first; exact Seen|exact Flow].
Qed.

Theorem visit_authorized fuel rt hs entry pre cx side size rights al raw post s why t tr n out
    failure m a base c x need :
  let prefix := guard_lines cx side size rights al in
  let pc := List.length pre in
  let k := guard_start n prefix in
  let u := at_event s tr k in
  let v := at_event s tr n in
  run_loop fuel rt hs entry (pre ++ prefix ++ raw ++ post) s = Some (why,t,tr) ->
  nth_error tr n = Some (Z.of_nat (pc + List.length prefix),out) ->
  guarded rt (flags_from hs k pc) u prefix raw failure m a base c size rights al x need ->
  List.length prefix <= n /\
  (exists first, nth_error tr k = Some (Z.of_nat pc,first)) /\
  access_res m a c size rights al = Some ok /\
  get_reg S64 RAX v = a /\ get_reg S64 RCX v = base /\
  bytes v = bytes u /\ authorized m c x need v.
Proof.
  intros prefix pc k u v Run Seen Guard.
  destruct (visit_guard fuel rt hs entry pre prefix (raw ++ post) s why t tr n out
    (guard_instructions _ _ _ _ _) (shared_guard _ _ _ _ _) Run Seen)
    as (Length & First & Fall).
  split; [exact Length|]. split; [exact First|].
  destruct (fallthrough_authorized rt _ u prefix raw failure m a base c size rights al x need v [] Guard Fall)
    as (_ & Address & Lower & Pass & Auth).
  split; [exact Pass|]. split; [exact Address|]. split; [exact Lower|].
  split; [|exact Auth].
  destruct Guard as (z & Keep & Bytes & A & B & Branch).
  rewrite Pass in Branch. fold k pc u v in Fall.
  rewrite (proj1 Branch) in Fall. now injection Fall as <-.
Qed.

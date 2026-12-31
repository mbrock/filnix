(** The instruction at line 33 receives the state after nineteen
    steps. We keep the processor's choices of undefined flags in
    reverse order, so each step can add its choice at the front. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Backend Require Import Asm Amd64Flow Amd64Machine Amd64ProcedureLoop Amd64File
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossExample
  SelectCrossPair FunctionImage OverrideExample Gimso.
From Backend Require SelectCrossEdge SelectDriver ImageBinding.
Import ListNotations.

Fixpoint replay (n : nat) (hs : list havoc) : Fin.t 2 * nat * machine := match n with
  | O => (source_id,5%nat,input)
  | S k => let '(i,p,u) := replay k (tl hs) in
    match nth_error (SelectCrossEdge.code (pair i)) p with
    | Some (Label (LSym _)) => (i,S p,u)
    | Some (Ins _ _ _ as l) => match step pair locate relocate i p (hd (quiet 0 0) hs) l u with
      | Some (next j q _,v) => (j,q,v)
      | _ => (i,p,u) end
    | _ => (i,p,u) end end.

Definition early (p : nat) := match p with 5 | 19 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 => true | _ => false end.
Definition count (p : nat) := match p with 19 => 14 | 30 => 16 | 31 => 17 | 32 => 18 | 33 => 19
  | 34 => 32 | 35 => 33 | 36 => 34 | 37 => 35 | _ => 0 end.
Fixpoint path (fuel n : nat) i p u : Prop := match fuel with
  | O => False
  | S k => (if Fin.eq_dec i source_id then if early p then n = count p else True else True) /\
    match nth_error (SelectCrossEdge.code (pair i)) p with
    | Some (Label (LSym _)) => path k (S n) i (S p) u
    | Some (Ins _ _ _ as l) => forall h, match step pair locate relocate i p h l u with
      | Some (next j q e,v) => (if (n <? 19)%nat then e = None else True) /\ path k (S n) j q v
      | _ => True end
    | _ => False end end.

Lemma states log i p u : reaches pair locate relocate source_id call log i p u ->
  exists k n hs, path (S k) n i p u /\ replay n hs = (i,p,u) /\ ((n <= 19)%nat -> log = []).
Proof.
  intro Run. induction Run as [p At|log i p u name Run (k & n & hs & Tail & Hist & Log) At|
    log i p u op suf args h j q e v Run (k & n & hs & Tail & Hist & Log) At Step].
  - change (Some 5%nat = Some p) in At. injection At as <-. exists 41%nat,O,[]. split; [vm_compute; repeat constructor|auto].
  - cbn [path] in Tail. rewrite At in Tail. destruct k; [contradiction (proj2 Tail)|].
    exists k,(S n),(quiet 0 0 :: hs). split; [exact (proj2 Tail)|]. split; [|intro; apply Log; lia].
    cbn [replay tl]. now rewrite Hist,At.
  - cbn [path] in Tail. rewrite At in Tail. specialize (proj2 Tail h) as Rest. rewrite Step in Rest.
    destruct Rest as [Local Rest]. destruct k; [contradiction|]. exists k,(S n),(h :: hs). split; [exact Rest|]. split.
    2: { intro Small. rewrite (proj2 (Nat.ltb_lt _ _) Small) in Local. subst e. apply Log. lia. }
    cbn [replay tl hd]. rewrite Hist,At. cbn [hd]. now rewrite Step.
Qed.

Lemma checkpoint log p u : reaches pair locate relocate source_id call log source_id p u -> early p = true ->
  exists hs, replay (count p) hs = (source_id,p,u) /\ ((count p <= 19)%nat -> log = []).
Proof.
  intros Run Early. destruct (states _ _ _ _ Run) as (k & n & hs & [N _] & R).
  destruct (Fin.eq_dec source_id source_id); [|contradiction]. rewrite Early in N. subst n. now exists hs.
Qed.

Lemma local_prefix log i p u : reaches pair locate relocate source_id call log i p u ->
  log = [] -> i = source_id /\ amd64_reaches caller call p u.
Proof.
  intro Run. induction Run as [p At|log i p u name Run IH At|log i p u op suf args h j q e v Run IH At Step]; intro Empty.
  - split; [reflexivity|]. exists quiet,O. now apply at_entry.
  - destruct (IH Empty) as [-> [hs [k Arr]]]. split; [reflexivity|]. exists hs,k. eapply at_label; eassumption.
  - destruct e; [discriminate|]. destruct (IH Empty) as [-> Reach].
    unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[a b]|].
    { destruct (enter_local _ _ _ _) as [[[|] t]|]; discriminate. }
    destruct (file_step _ _ _ _ _) as [[[z|[[y| |]| | | | |y]] t]|] eqn:Go; try discriminate.
    + injection Step as <- <- <-. split; [reflexivity|].
      rewrite (ImageBinding.conservative _ _ _ _ _ _ original_pair) in Go.
      exact (SelectDriver.reaches_step caller call p u op suf args h z t Reach At Go).
    + destruct (locate y) as [[a b]|]; discriminate.
    + destruct (locate y); discriminate.
Qed.

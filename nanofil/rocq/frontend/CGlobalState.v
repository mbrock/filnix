(** The C lowerer builds a function one block at a time. We track
    global references in the finished blocks, in the block under
    construction and in the allocations that will precede the first
    instruction. A computed goto can also save a slot for later use. *)
From Stdlib Require Import List ZArith.
From Frontend Require Import CLowerState CLower CGlobalTerms CLowerGlobals.
Import ListNotations.

Definition closed (b : closed_block) :=
  let '(_,phis,insts,(_,jump)) := b in
  Forall clean (map snd phis) /\ Forall clean (map snd insts) /\ clean jump.

Definition built s :=
  Forall closed (fs_blocks s) /\
  pending s /\
  (match fs_cur s with Some (_,phis) => Forall clean (map snd phis) | None => True end) /\
  Forall clean (map snd (bs_rev_allocs (fs_build s))) /\
  match fs_computed_goto s with Some (_,slot,_) => clean slot | None => True end.

(** The lowerer reverses its list of blocks and inserts every local
    allocation at the start of the entry block. A function that
    returns data can also replace a void return with a zero. *)
Lemma blocks s (data : bool) : built s ->
  let bs := if data then map data_return_block (fs_blocks s) else fs_blocks s in
  Forall closed (match rev bs with
    | (l,ph,ins,j) :: rest => (l,ph,rev (bs_rev_allocs (fs_build s)) ++ ins,j) :: rest
    | [] => [] end).
Proof.
  intros (Done & _ & _ & Allocs & _) bs.
  assert (B : Forall closed (rev bs)).
  { apply Forall_rev. unfold bs. destruct data; [|exact Done].
    apply Forall_map. eapply Forall_impl; [|exact Done].
    intros [[[l ph] ins] [os j]] (P & I & J). unfold data_return_block.
    destruct (Term.term_eqb _ _); cbn [closed]; repeat split; try assumption. assemble. }
  destruct (rev bs) as [|[[[l ph] ins] j] rest]; [constructor|].
  inversion B as [|? ? Head Tail]; subst. constructor; [|exact Tail].
  destruct j as [os j]. destruct Head as (P & I & J). split; [exact P|]. split; [|exact J].
  rewrite map_app,map_rev. apply Forall_app. split; [now apply Forall_rev|exact I].
Qed.

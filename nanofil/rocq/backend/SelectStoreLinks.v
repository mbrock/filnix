(** A store can change memory above the outer return address. The
    frame links there belong to the caller. We follow the old links
    to show that each new link still points to the same frame. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Located SelectTerms SelectRuntime SelectRep SelectReturn SelectStack SelectFragment SelectInv.
Local Open Scope Z_scope.

Lemma store_links w md c s u v K m arrays : ready w md c ->
  limit (call_machine c) <= stack s -> callers_linked w (call_machine c) s u ->
  (forall x, protected_word w (call_machine c) K m arrays u x -> bytes v x = bytes u x) ->
  callers_linked w (call_machine c) s v.
Proof.
  intros Ready Low Old Same. unfold callers_linked in *. set (head := top_link s s) in *.
  assert (Word : forall p o, frame_chain u head (word_at u (head+8)) p o ->
    forall x, p <= x <= p+8 -> word_at v x = word_at u x).
  { intros p o Link x Range. apply read_at_agree. intros i I. cbn in I. apply Same.
    destruct (Old _ _ Link) as (High & _ & _ & [Inside|Outside] & _).
    - apply protect_reserved. unfold reserved,stack_slack. lia.
    - destruct (initial_call _ _ _ Ready) as
        [[_ (spec & world & _ & _ & _ & _ & (_ & (keep & _ & _ & _ & (_ & Links & _) & _) & _) & _)] _].
      destruct (Links p o Outside) as (_ & _ & _ & _ & _ & Above & _).
      apply protect_frame. exists p,o. split; [exact Outside|]. split; [exact Above|left; lia]. }
  assert (Lift : forall p o, frame_chain v head (word_at v (head+8)) p o ->
    frame_chain u head (word_at u (head+8)) p o).
  { intros p o C. induction C as [Nonzero|p o C IH Nonzero].
    - pose proof (current u head (word_at u (head+8)) Nonzero) as First.
      rewrite (Word _ _ First (head+8) ltac:(lia)). exact First.
    - rewrite (Word _ _ IH p ltac:(lia)) in Nonzero.
      pose proof (parent _ _ _ _ _ IH Nonzero) as Next.
      rewrite (Word _ _ IH p ltac:(lia)), (Word _ _ Next (word_at u p+8) ltac:(lia)). exact Next. }
  intros p o C. destruct (Old _ _ (Lift _ _ C)) as (Above & Sep & Listed & Node).
  split; [exact Above|]. split; [exact Sep|]. split; [|rewrite (Word _ _ (Lift _ _ C) p ltac:(lia)); exact Node].
  replace (word_at v o) with (word_at u o); [exact Listed|].
  symmetry. apply read_at_agree. intros i I. cbn in I. apply Same, protect_metadata.
  right. left. exists o,(word_at u o). split; [exact Listed|left; lia].
Qed.

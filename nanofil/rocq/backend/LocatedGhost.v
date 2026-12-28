(** Giving each [[temporary]] two private ghost cells lets us keep
    every name live. No instruction or call can destroy a ghost cell,
    and a write cannot touch another name's cells. *)

From Nanofil Require Import Syntax Semantics.
From Backend Require Import Located LocatedAllocation LocatedLive.

Lemma ghost_live md : live_layout md ghost_layout (fun _ _ _ => True).
Proof.
  constructor.
  - reflexivity.
  - intros f D pt M Ready. split; [auto|].
    destruct pt as [| |l [|i rest] j]; try exact I.
    + intros b B p d k ps n E Ph L. exact I.
    + destruct i; try exact I. destruct k; try exact I. destruct o; exact I.
  - intros f D pt n M Ready Live k K h O. destruct pt as [| |l [|i rest] j]; intros [].
  - intros f D pt dst ds n M Ready Path Live k K h O.
    destruct pt as [|l [p|]|]; try solve [intros []].
    unfold lost_after. destruct (polls_into _ _ _); intros [].
  - intros f D pt dst ds n M Ready Path Live Old. split; [exact I|]. split.
    + intros k K h O. destruct pt as [| |l [|i rest] j]; intros [].
    + intros d e Def Seen k j h K J [H|[_ H]] [G|[_ G]];
        simpl in H, G; exfalso; apply Old; congruence.
  - intros f D l i rest j n M Ready Call Live Old k K h O [].
Qed.

Theorem ghost_sound : ghost_statement.
Proof. intros md V. apply live_sound; [exact V|exists (fun _ _ _ => True); apply ghost_live]. Qed.

(** The sender passes nine pointers to a variadic function in another
    file. We use [safe_on_packets] to check the memory accesses in
    both files. The two files agree on the names of the objects. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Flow Amd64File Amd64Machine Amd64ProcedureLoop
  SelectCrossEdge FunctionImage PacketFixture PacketImage PacketHeap PacketPlacement PacketLinks
  PacketFirst PacketIR PacketCuts ImageSafety.
From Backend Require PacketAsk.
Import ListNotations.
Local Open Scope string_scope.

From Backend Require LeafServices.
Lemma services : direct_services pair locate (ImageViews.constant shared).
Proof. exact LeafServices.services. Qed.

Theorem pair_safe : safe_execution pair locate units relocate (ImageViews.constant shared) lookup src first.
Proof.
  destruct pair_links as (Build & Place & Link & Rows & Entry & Outside).
  apply (safe_on_packets pair locate units relocate (ImageViews.constant shared) lookup src first (fun _ => true)).
  - intros until c. intros InScope A w _ Called _. right. now apply leaf_cuts.
  - intros until c. intros _ w _ Called _. now apply leaf_cuts.
  - split; [reflexivity|intros; split; reflexivity].
  - intros i _. apply Build.
  - intros i _. destruct (either_file i) as [->| ->]; reflexivity.
  - exact environments.
  - exact Place.
  - exact Link.
  - intros i _. unfold free_at. cbn zeta. intros (_ & _ & _ & _ & f & block & a & Member & Block & Inst & _).
    destruct (either_file i) as [->| ->]; destruct Member as [Eq|[]]; injection Eq as <-;
      destruct Block as [<-|[]]; destruct Inst as [Bad|[]]; discriminate.
  - intros i _ n [Bad _]. contradiction (nocopy i n).
  - intros i _. apply services.
  - intros i _. apply Rows.
  - exact Entry.
  - exact Outside.
Qed.

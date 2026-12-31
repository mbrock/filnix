(** The sender passes nine pointers across files. The adapter promotes
    them into a [[snapshot]] and calls the private body. [PacketSpace.stack_laws]
    supplies the stack space and [ImagePolicy.lender_sites] supplies the
    runtime services. The body proof follows the selected instructions
    through the return to the adapter. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Flow Amd64File Amd64Machine Amd64ProcedureLoop
  SelectCrossEdge FunctionImage PacketFixture PacketImage PacketHeap PacketPlacement PacketLinks
  PacketFirst PacketIR PacketCuts ImageSafety.
From Backend Require PacketAsk.
Import ListNotations.
Local Open Scope string_scope.


From Backend Require Import LeafServices.
From Backend Require LeafCuts RootPacket.

(** Both files use the same loader and the same initial machine. *)
Theorem pair_safe : safe_execution pair locate units relocate (ImageViews.constant shared) lookup src first.
Proof.
  destruct pair_links as (Build & Place & Link & Rows & Entry & Outside).
  apply (safe_on_packets pair locate units relocate (ImageViews.constant shared) lookup src first (fun _ => true)).
  - intros until c. intros InScope A w _ Called _. right. now apply leaf_cuts.
  - intros until c. intros _ w Start _ Generic.
    destruct (RootPacket.provider _ _ _ Start Generic) as [-> P]. now apply LeafCuts.cuts.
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

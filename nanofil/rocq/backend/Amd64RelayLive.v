(** We compute [[live|liveness]] for the relay loop.
    The values that cross the backedge are the base
    pointer and the next count. Neither the loaded
    word nor the derived pointer has to survive a
    trip through the runtime. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64MovesPlan
  Amd64EmitSort Amd64CopyLoop Amd64CopyEvidence Amd64CopyFuse Amd64CopyLive
  Amd64Overlay Amd64OverlayValid Amd64TwinWords Amd64Relay Amd64RelayFuse.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_temps := (TAtom "a",P) :: copy_temps.

Lemma relay_temps_sorted d side ws :
  Order.sort temp_compare (frame_temps copy_params (relay_fblocks d side ws)) = relay_temps.
Proof.
  unfold frame_temps.
  cbn [relay_fblocks relay_fused flat_map fb_insts fb_phis app].
  rewrite flat_map_app, mapped_empty; reflexivity.
Qed.

Definition relay_defined :=
  nm_add (TAtom "a") tt (nm_add (TAtom "y") tt (nm_add (TAtom "i") tt nm_empty)).

Definition relay_def_events := [TAtom "a";TAtom "y";TAtom "i"].

Lemma relay_events ws reads :
  exists gs, Forall (eq (TAtom "p")) gs /\
  fold_left record_uses (map repeat_word ws) (mkEvents relay_defined reads relay_def_events) =
    mkEvents relay_defined (gs ++ reads) relay_def_events.
Proof.
  revert reads. induction ws as [|[] ws IH]; intro reads.
  - exists []. split; [constructor|reflexivity].
  - destruct (IH (TAtom "p" :: reads)) as (gs & Uses & Events).
    exists (gs ++ [TAtom "p"]). split.
    + apply Forall_app. split; [exact Uses|now repeat constructor].
    + rewrite <- app_assoc. exact Events.
  - exact (IH reads).
Qed.

Definition relay_kill := [TAtom "a";TAtom "i";TAtom "more";TAtom "next";TAtom "y"].

Lemma relay_gen_kill d side ws :
  block_gen_kill (mkFBlock (TAtom "loop") copy_phi (relay_fused d side ws) copy_branch) =
    (trip_reads,relay_kill).
Proof.
  unfold block_gen_kill.
  set (gen := [TAtom "p";TAtom "p";TAtom "p"]).
  set (ev := fold_left record_uses (map repeat_word ws)
    (mkEvents relay_defined gen relay_def_events)).
  cbn [fb_insts relay_fused fold_left]. rewrite fold_left_app.
  change ((nsort (ev_gen (fold_left use_event (jump_uses copy_branch)
                (fold_left record_uses (map FPlain copy_count) ev))),
           nsort (ev_kill (fold_left use_event (jump_uses copy_branch)
                (fold_left record_uses (map FPlain copy_count) ev)))) =
          (trip_reads,relay_kill)).
  unfold ev. destruct (relay_events ws gen) as (gs & Uses & Events).
  assert (Defined : trip_defs relay_defined) by now repeat split.
  rewrite Events, (after_count _ _ _ Defined).
  f_equal. cbn [ev_gen].
  apply sort_support; [repeat constructor| |].
  - intros t Member. apply in_app_or in Member as [Head|Last].
    + left. now apply Forall_forall with (x := t) in Uses.
    + cbn [gen trip_reads In] in *. tauto.
  - intros t [<-|[]]. apply in_or_app. right. now left.
Qed.

Theorem relay_liveness d side ws :
  temp_liveness (relay_fblocks d side ws) = Some copy_live.
Proof.
  unfold temp_liveness.
  cbn [relay_fblocks map]. rewrite relay_gen_kill. vm_compute. reflexivity.
Qed.

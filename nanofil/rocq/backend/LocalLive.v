(** The collector needs to find every live pointer when the function
    starts. We account for the named arguments, the pointer to the
    [[snapshot]] and the pointers that earlier callers saved. *)

From Stdlib Require Import List ZArith Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld
  Amd64File Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectInv SelectMap SelectDriver
  SelectRuntime SelectRetained SelectPacket SelectGenericWords SelectHomes SelectWire SelectPromotion
  SelectPromotionRoots SelectSnapshotReceive SelectReservation SelectSnapshotLayout.
From Backend Require SelectPointerDemand LocatedNeed SelectSuspended SelectForwardWindow.
From Backend Require BufferedBase BufferedLoan LocalOlder.
Import ListNotations.
Local Open Scope Z_scope.

Lemma live w md rt public c l entry u v t cs ls g first bs st fuel m K ro more flags arr (final : tracked) :
  let s := call_machine c in let fr := mkLFrame g st (SelectLocalStart.pending g) None (Enter (b_label first) None) in
  let next := mkLConfig fr cs m fuel in
  BufferedBase.setup w md public c -> cs <> [] -> fn_blocks g = first::bs ->
  chain md s cs entry entry ls -> Forall2 (SelectSuspended.caller md rt entry) cs ls ->
  waiting_all w md K (lc_mem l) ro entry cs ls -> metadata_kept w (call_machine public) entry ->
  chain md s cs t t ls -> (forall p, stack entry <= p < stack s+8 -> bytes t p = bytes entry p) ->
  extends K (lc_mem l) ro more m flags -> (forall d, more d -> final d) ->
  (forall k i, handles more k i -> handles final k i) ->
  keeps_rows K (lc_mem l) m -> (forall b e, object_region b (m_regions (lc_mem l)) = Some (mkRegion b e Stack Live) -> final b -> K b) ->
  retained_on w md public next v final flags arr -> incoming_roots w md final m flags t fr ->
  tls u = tls s -> stack t <= stack u <= stack s -> top_link s v = top_link s u -> top_link s t = top_link s v ->
  callers_linked w s u v -> mapped_slots w (call_machine public) more m v -> lock_state w (bytes v) (tls s) = released ->
  mapped t = mapped v -> private_change s v t -> (forall p, stack u <= p -> bytes t p = bytes v p) ->
  resident w md public next t /\ Forall2 (SelectSuspended.caller md rt t) cs ls /\ callers_linked w s t t.
Proof.
  intros s fr next Ready Nonempty Blocks Chain Parents Wait Old Child Same Ext Grow Handles Rows Prior Held Incoming
    Thread Low Head Top Links Slots Lock Map Change High.
  pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) as TLS.
  destruct (LocalOlder.below public _ _ _ _ _ _ _ _ _ Ready Thread TLS Low Head Top Links Slots Grow Handles Map Change High) as [Linked Scan].
  pose proof (BufferedBase.preserve _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Pres.
  pose proof (BufferedLoan.private _ _ _ _ (BufferedBase.private_root _ _ _ _ Ready) Change) as Spill.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Pres Held Map Spill) as New.
  assert (Meta : metadata_kept w entry t).
  { intros x X. destruct (Old _ X) as [A B], (metadata_at _ _ _ _ _ _ _ _ New _ X) as [C D]. now rewrite A,B,C,D. }
  split; [|split; [now apply (SelectSuspended.keep_callers _ _ _ _ _ _ _ _ Chain Parents)|exact Linked]].
  exists final,flags,arr. split; [exact New|]. split.
  { split; [intros x n d Member Eq|intros pl rc P C F x n d o r Member Eq];
      change (lookup x (SelectLocalStart.pending g) = Some (Some d)) in Eq;
      rewrite (SelectLocalStart.undeclared g x n Member) in Eq; discriminate. }
  split.
  - apply at_cut; [exact (SelectForwardWindow.arrival _ _ _ _ Blocks)|].
    unfold active_demands,next,fr. cbn [lc_frame lf_at lc_callers lc_mem]. destruct cs; [contradiction|exact Incoming].
  - split.
    + exists ls. split.
      * refine (SelectPointerDemand.waiting_move w md K final (lc_mem l) m ro flags t cs ls s t ls Child Rows _ Prior _).
        { intros lw cap Home. eapply (old_home w K (lc_mem l) ro final m flags t t); [|intros; now split|exact Home].
          split; [intros; apply Grow; now apply (proj1 Ext)|]. split; [|exact (proj2 (proj2 Ext))].
          intros; apply Handles; now apply (proj1 (proj2 Ext)). }
        eapply waiting_change; [exact Chain|exact Wait|reflexivity|apply same_rows|exact Meta|intros; apply Same; lia].
      * pose proof (chain_links _ _ _ _ _ _ Child) as Prefix.
        destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & Thread0 & _ & Saved & _).
        unfold top_link in Prefix,Saved |- *. fold s in Thread0,Saved. rewrite TLS,Thread0,Saved in Prefix. exact Prefix.
    + split; [exact Scan|]. unfold s in Lock. rewrite (proj1 (proj2 (proj2 (BufferedBase.private_root _ _ _ _ Ready)))) in Lock. rewrite <- Lock. exact (proj2 (entry_stable _ _ _ Pres _ _ _ (history_at _ _ _ _ _ _ _ _ Held) Spill)).
Qed.

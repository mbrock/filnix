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
Import ListNotations.
Local Open Scope Z_scope.

Lemma slots c inner R ys zs k : let f := call_function inner in let t := call_machine inner in
  SelectGenericWords.delivered R (fn_params f) ys zs -> length zs = (k+2)%nat ->
  limit t - stack_slack <= stack t -> stack t + 8 + pop k <= stack (call_machine c) ->
  borrowed c inner /\ forall i, In (LocStack i) (inputs f) -> 0 <= i.
Proof.
  intros f t Given Size Low High. destruct (expanded _ _ _ _ Given) as [Len Types].
  apply Forall_map in Types. destruct (reservation_size _ Types) as (Bytes & _ & _ & Bounds).
  replace (length (Abi.fast_params (fn_params f)) - 4)%nat with (spills k) in Bytes by (unfold spills; lia).
  replace (reservation (Abi.fast_params (fn_params f))) with (pop k) in Bounds by (rewrite Bytes,Z.mul_comm; reflexivity).
  split; [right|]; fold f t; intros i I; specialize (Bounds i I); lia.
Qed.

Lemma roots w md g first st ys m ro t K h :
  let f := private_body g in let fr := mkLFrame g st (SelectLocalStart.pending g) None (Enter first None) in
  variadic_func g = true -> loaded (lo_place (layout_of md) g) (bindings f ys) st ->
  metadata_kept w h t ->
  (forall world, initial world = t -> paired_at world (home_lower w K m ro h) (fn_params f) [] (args_of f) (bindings f ys)) ->
  SelectCall.packet f ys t /\ incoming_roots w md K m ro t fr.
Proof.
  intros f fr Var Load Meta Pair. split; [intros world Eq; exact (packet_pair _ _ _ _ (Pair world Eq))|].
  unfold incoming_roots. cbn [fr lf_fn lf_store]. rewrite Var. intros n Param.
  assert (Temp : In (n,P) (pm_temps (lo_place (layout_of md) g))).
  { unfold layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps. apply in_or_app. left.
    apply in_map_iff. now exists (P,n). }
  destruct (packet_root f ys _ _ n (Pair (Amd64AuditWorld.World t m ro (fun _ => CNone)) eq_refl) Param)
    as (addr & low & p & lw & Src & Val & Word & Root).
  exists addr,low,p,lw. split; [exact Src|]. split; [exact (Load n P _ Temp Val)|]. split; [exact Word|].
  eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
Qed.

Lemma live w md rt c l entry u v t cs ls g first bs st fuel m K ro more flags arr (final : tracked) :
  let s := call_machine c in let fr := mkLFrame g st (SelectLocalStart.pending g) None (Enter (b_label first) None) in
  let next := mkLConfig fr cs m fuel in
  ready w md c -> cs <> [] -> fn_blocks g = first::bs ->
  chain md s cs entry entry ls -> Forall2 (SelectSuspended.caller md rt entry) cs ls ->
  waiting_all w md K (lc_mem l) ro entry cs ls -> metadata_kept w s entry ->
  chain md s cs t t ls -> (forall p, stack entry <= p < stack s+8 -> bytes t p = bytes entry p) ->
  extends K (lc_mem l) ro more m flags -> (forall d, more d -> final d) ->
  (forall k i, handles more k i -> handles final k i) ->
  keeps_rows K (lc_mem l) m -> (forall b e, object_region b (m_regions (lc_mem l)) = Some (mkRegion b e Stack Live) -> final b -> K b) ->
  retained_on w md c next v final flags arr -> incoming_roots w md final m flags t fr ->
  tls u = tls s -> stack t <= stack u <= stack s -> top_link s v = top_link s u -> top_link s t = top_link s v ->
  callers_linked w s u v -> mapped_slots w s more m v -> lock_state w (bytes v) (tls s) = released ->
  mapped t = mapped v -> private_change s v t -> (forall p, stack u <= p -> bytes t p = bytes v p) ->
  resident w md c next t /\ Forall2 (SelectSuspended.caller md rt t) cs ls /\ callers_linked w s t t.
Proof.
  intros s fr next Ready Nonempty Blocks Chain Parents Wait Old Child Same Ext Grow Handles Rows Prior Held Incoming
    Thread Low Head Top Links Slots Lock Map Change High.
  pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) as TLS.
  destruct (below _ _ _ _ _ _ _ _ _ Ready Thread TLS Low Head Top Links Slots Grow Handles Map Change High) as [Linked Scan].
  pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Held Map Change) as New.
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
      * pose proof (chain_links _ _ _ _ _ _ Child) as Prefix. unfold top_link in Prefix |- *. now rewrite TLS in Prefix.
    + split; [exact Scan|]. rewrite <- Lock. exact (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Held) Change)).
Qed.

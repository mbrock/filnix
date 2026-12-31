(** The [[fugc|collector]] must find the caller's pointers throughout the
    public adapter. Saving registers and copying arguments leave the
    older frames alone. Promotion may change which pages are mapped. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import SelectFootprint Amd64Word Amd64Memory Amd64Machine SelectTerms SelectRep SelectRuntime
  SelectRetained SelectInv SelectMap SelectMapLocal SelectMapOuter SelectPromotion SelectPromotionRoots.
From Backend Require SelectFreeExit SelectAuxOrigin SelectAuxCut ProviderOuter.
Local Open Scope Z_scope.

Lemma original w K s m : caller_roots w K s m -> callers_linked w s s s.
Proof.
  intros (_ & Links & _) p o C.
  change (frame_chain s (top s) (word_at s (top s+8)) p o) in C.
  assert (NZ : top s <> 0) by (induction C; assumption).
  unfold saved_origin in *. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Links |- *.
  destruct (Links p o C) as (_ & _ & _ & _ & Listed & Above & [[Sep _] _] & _).
  split; [exact Above|]. split; [exact Sep|]. split; [exact Listed|]. split; [now right|].
  intro Next. right. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Links _ _ (SelectRuntime.parent _ _ _ _ _ C Next)))))))).
Qed.

Lemma copy w c v t K m : let s := call_machine c in
  scan_shape w v (tls s) (stack s+8) (top s) (word_at v (top s+8)) ->
  callers_linked w s s v -> mapped_slots w s K m v -> top_link s v = top s -> top_link s t = top s ->
  mapped t = mapped v -> metadata_kept w v t -> (forall x, stack s <= x -> bytes t x = bytes v x) ->
  callers_linked w s s t /\ mapped_slots w s K m t.
Proof.
  intros s Shape Links (Outer & Words & Aux) Head New Map Meta Same.
  rewrite Head in Words,Aux. split.
  - refine (keep_nodes_metadata w c s v t Meta Links _). intros p o x Node X.
    pose proof (proj1 (Links p o Node)). apply Same. lia.
  - unfold mapped_slots. rewrite New. split; [unfold outer_mapped; now rewrite Map|]. split.
    + exact (saved_map w K m s v t (conj Shape Words) Meta (fun x X _ _ => Same x ltac:(lia))).
    + exact (private_aux w K m s v t _ _ (Z.le_refl _) Shape Aux Meta Map (fun x X _ _ => Same x ltac:(lia))).
Qed.

Lemma narrow w s u K m xs : top_link s u = top u ->
  scan_shape w u (tls s) (stack s+8) (top u) (word_at u (top u+8)) ->
  mapped_slots w s K m u -> mapped_slots w s (small w K u m xs) m u.
Proof.
  intros Head Shape Old. destruct (Z.eq_dec (top u) 0) as [Zero|NZ].
  - unfold mapped_slots in *. rewrite Head,Zero in *. destruct Old as (Outer & Words & Rows & Cover).
    split; [exact Outer|]. split; [|split; [|exact Cover]]; intros p o Link; exfalso; clear -Link; induction Link; auto.
  - assert (Eq : saved_origin u = word_at u (top u+8)) by (unfold saved_origin; now rewrite (proj2 (Z.eqb_neq _ _) NZ)).
    refine (SelectAuxCut.grow w s u (scanned w K u (saved_origin u) m) m _ _ _ _ _).
    + unfold mapped_slots in *. rewrite Head,Eq in *. destruct Old as (Outer & Words & Rows & Cover).
      split; [exact Outer|]. split; [exact (proj2 (scan_small _ _ _ _ _ _ _ (conj Shape Words)))|].
      split; [|exact Cover]. eapply SelectAuxOrigin.scan_aux; [|reflexivity|reflexivity|reflexivity|exact Shape|exact Rows].
      unfold stack. pose proof (get_reg_range S64 RSP s). lia.
    + intros b obj [B Traced] Found. split; [split; [exact B|now left]|now exists obj].
    + intros k i [Held Seen]. split; [exact Held|now left].
Qed.

Lemma after w c u v K m more next ro flags : let s := call_machine c in
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s) ->
  surviving s u -> metadata_kept w s u -> stack u <= stack s -> tls u = tls s -> top_link s u = top s ->
  callers_linked w s s u -> mapped_slots w s K m u -> lock_state w (bytes u) (tls s) = released ->
  borrowed_storage w c helper u v -> thread_call 0 None u v -> extends K m ro more next flags ->
  callers_linked w s s v /\ mapped_slots w s more next v /\ top_link s v = top s /\ lock_state w (bytes v) (tls s) = released.
Proof.
  intros s Shape Held Meta SP TLS Head Links (Outer & Rows) Lock (_ & _ & _ & Free & Change & Storage & _) [_ Top] (Grow & Handles & Regions).
  assert (Eq : top_link u u = top_link s s) by (unfold top_link at 1; rewrite TLS; exact Head).
  assert (Same : top_link s v = top s).
  { change (top_link u v = top_link u u) in Top. rewrite Eq in Top. unfold top_link at 1 in Top. now rewrite TLS in Top. }
  assert (More : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    more b /\ exists r, object_region b (m_regions next) = Some r).
  { intros b obj Keep At. split; [now apply Grow|exists obj; exact (proj1 (Regions _ _ At (or_introl Keep)))]. }
  rewrite Head in Rows. change (top_link u u = top s) in Eq. rewrite <- Eq in Rows.
  destruct (SelectFreeExit.helper_callers w c s u v K more m next helper TLS ltac:(lia) Eq Links Storage Change
    (no_hole _ _) More Handles ltac:(fold s;lia) Rows) as [New Slots].
  split; [exact New|]. split.
  - unfold mapped_slots. rewrite Same. split; [exact (ProviderOuter.original w c u v Shape Held Outer Meta SP Head Storage)|now rewrite Eq in Slots].
  - split; [exact Same|]. rewrite <- Lock. apply Free. cbn. intuition discriminate.
Qed.

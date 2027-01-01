(** Which pointers can the collector find after a load? Several names
    may share the destination's [[root]] slot. They all read the new
    [[lower]], while each other live slot keeps its old word. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Located
  LocatedAllocation LocatedNeed SelectRep SelectDriver SelectRuntime SelectRetained.
From Backend Require LocatedLive.
Import ListNotations.
Local Open Scope Z_scope.

(** Adding a header to the retained set cannot invalidate a pointer
    in a suspended caller. Its slot still contains the same word. *)
Lemma waiting_move w md (K : SelectFootprint.tracked) (more : SelectFootprint.tracked) m t ro ro' u cs ls outer s links :
  chain md outer cs s u links ->
  keeps_rows K m t ->
  (forall lw cap, home_lower w K m ro u lw cap -> home_lower w more t ro' u lw cap) ->
  (forall b e, object_region b (m_regions m) = Some (mkRegion b e Stack Live) -> more b -> K b) ->
  waiting_all w md K m ro u cs ls -> waiting_all w md more t ro' u cs ls.
Proof.
  intros Chain Rows Move Old. revert ls.
  induction Chain as [v|lf pd cs parent before u pc v links pl rc sy f Chain IH Plan Context];
    intros [|link ls] All; try contradiction; [exact I|].
  destruct All as [[Head [Done Cases]] Tail]. split; [|now apply IH]. split.
  - intros q r P C n p Class Need Skip Read e Slot.
    exact (Move _ _ (Head q r P C n p Class Need Skip Read e Slot)).
  - split; [exact Done|]. intro Ne. destruct (Cases Ne) as (Once & Unique & Out & Lo & Hi & Layout).
    split; [exact Once|]. split; [exact Unique|]. split.
    + intros x n b Member At New. apply (Out x n b Member At).
      destruct (Layout pl rc Plan Context x n Member) as [_ Case].
      destruct (existsb _ _) in Case; [destruct Case; congruence|].
      destruct Case as (base & obj & root & Get & Installed & _).
      rewrite At in Get. injection Get as <-. destruct Installed as (_ & _ & _ & Row & _). eapply Old; eassumption.
    + split; [exact Lo|]. split; [exact Hi|]. intros q r P C bp x n Member.
      destruct (Layout q r P C x n Member) as [Test Case]. split; [exact Test|].
      destruct (existsb _ _); [exact Case|]. destruct Case as (b & obj & root & At & Installed & S & Homes).
      exists b,obj,root. split; [exact At|].
      destruct (saved_cell _ _ _ _ _ _ _ _ v _ _ _ r bp _ _ _ _ _ Test S (Out x n b Member At)
        Rows Move ltac:(intros; reflexivity) Installed Homes) as [New Aux]. auto.
Qed.

Lemma written_rows (K : SelectFootprint.tracked) m t b r : K b -> object_region b (m_regions m) = Some r ->
  m_regions t = m_regions m ->
  (forall a, ~ Values.addr b <= a < r_end r -> m_bytes t a = m_bytes m a /\ m_aux t a = m_aux m a) ->
  keeps_rows K m t.
Proof.
  intros Kept Found Regions Away d n Out Row Own. split; [now rewrite Regions|].
  intros i I. split.
  - unfold SelectLocalFrame.exclusive, Runtime.in_object. rewrite Regions. exact (Own i I).
  - apply Away. intro Inside. apply Out. now rewrite <- (proj2 (Own i I) b r Found Inside).
Qed.

(** The address may go to a second slot. That slot contains an integer
    after the move, so no pointer can read it as a [[lower]]. *)
Definition lower_update rc entry u v (st out : store) off lw cap :=
  contents entry v off = lw /\ out (HSlot off) = CCap cap /\
  (forall e, e <> off -> e mod 8 = 0 -> (forall n, slot (rc_cx rc) (KTmp n) <> Some e) ->
    contents entry v e = contents entry u e) /\
  forall e k, e <> off -> e mod 8 = 0 -> out (HSlot e) = CCap k ->
    st (HSlot e) = CCap k /\ contents entry v e = contents entry u e.

(** A later read can use the same slot under a different name.
    We identify the new lower by its offset, even if the name that
    supplied the checked address is no longer live. *)
Lemma held_update w md K m ro entry u v f st out off lw cap rc d next :
  let pm := lo_place (layout_of md) f in
  frame rc entry u -> SelectRep.active md entry next v -> lf_fn (lc_frame next) = f ->
  lf_store (lc_frame next) = out -> pm_lower pm d = HSlot off ->
  home_lower w K m ro u lw cap -> lower_update rc entry u v st out off lw cap ->
  forall p ptr e, In (p,P) (function_temps f) -> pm_lower pm p = HSlot e ->
    read_temp pm out p P = Some (WPtr ptr) ->
    let b := word_at v (get_reg S64 RBP v - e) in
    (~ In p [d] /\ b = word_at u (get_reg S64 RBP u - e)) \/ home_lower w K m ro u b (ptr_cap ptr).
Proof.
  intros pm [BP _] (pl & rc' & _ & _ & Body) Fn St Dest New (Bits & Cell & _ & Other) p [a k] e Class Slot Read.
  rewrite Fn,St in Body. cbn [ptr_cap]. cbn zeta. rewrite BP,(proj1 (body_frame _ _ _ _ _ Body)).
  pose proof (LocatedLive.lower_read _ _ _ _ _ Read) as Value. rewrite Slot in Value.
  destruct (Z.eq_dec e off) as [->|Ne].
  - right. change (home_lower w K m ro u (contents entry v off) k). rewrite Bits. congruence.
  - left. split; [intros [Eq|[]]; congruence|].
    assert (Member : In (p,P) (pm_temps pm)) by (unfold pm,layout_of; now rewrite allocated_inventory).
    destruct (body_homes _ _ _ _ _ Body p P (HSlot e) Member (or_intror (conj eq_refl (eq_sym Slot)))) as (_ & _ & Al & _).
    exact (proj2 (Other e k Ne Al Value)).
Qed.

Theorem pointer_demands w md (K : SelectFootprint.tracked) (more : SelectFootprint.tracked) m ro u v f st out locals before after entry rc off lw cap :
  let pm := lo_place (layout_of md) f in
  let first := mkLFrame f st locals None before in let last := mkLFrame f out locals None after in
  demands w md K m ro u first (get_reg S64 RBP u) [] ->
  (forall b, K b -> more b) -> (forall k i, handles K k i -> handles more k i) ->
  metadata_kept w u v -> home_lower w more m ro u lw cap ->
  frame rc entry u -> body pm rc entry out v -> lower_update rc entry u v st out off lw cap ->
  (forall n e, In (n,P) (function_temps f) -> needed f after n -> pm_lower pm n = HSlot e -> e <> off ->
    needed f before n /\ exists p, read_temp pm st n P = Some (WPtr p)) ->
  demands w md more m ro v last (get_reg S64 RBP v) [].
Proof.
  intros pm first last Old Grow Handles Meta Root Frame Body (Word & Cell & _ & Same) Prior n [a k] Class Need _ Read e Slot.
  change (pm_lower pm n = HSlot e) in Slot.
  pose proof (LocatedLive.lower_read pm out n a k Read) as Lower. rewrite Slot in Lower.
  rewrite (proj1 (body_frame _ _ _ _ _ Body)). change (home_lower w more m ro v (contents entry v e) k).
  destruct (Z.eq_dec e off) as [->|Ne].
  - rewrite Cell in Lower. injection Lower as <-. rewrite Word.
    eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - destruct (Prior n e Class Need Slot Ne) as [Live [[x c] Value]].
    pose proof (LocatedLive.lower_read pm st n x c Value) as Previous. rewrite Slot in Previous.
    assert (Member : In (n,P) (pm_temps pm)) by (unfold pm,layout_of; now rewrite allocated_inventory).
    destruct (body_homes _ _ _ _ _ Body n P (HSlot e) Member (or_intror (conj eq_refl (eq_sym Slot))))
      as (_ & _ & Aligned & _).
    destruct (Same e k Ne Aligned Lower) as [Kept Equal]. rewrite Previous in Kept. injection Kept as <-.
    specialize (Old n (mkPtr x c) Class Live ltac:(easy) Value e Slot).
    rewrite (proj1 Frame) in Old. rewrite Equal.
    eapply home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta].
Qed.

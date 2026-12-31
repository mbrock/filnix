(** The adapter has saved three registers but has not linked a new
    frame. The snapshot helper sees exactly the chain at entry, which
    can be empty. It leaves every saved origin and auxiliary array intact. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Located Gimso SelectRep SelectStack SelectRuntime SelectRetained SelectMapKeep SelectPromotion.
From Backend Require SelectPromotionRoots ColdOrigin ImageOrigin PacketRoot.
Local Open Scope Z_scope.

Lemma visible s v : surviving s v -> top_link s v = top s ->
  forall p o, linked_frame s (saved_origin s) p o ->
  frame_chain v (top_link s v) (word_at v (top_link s v + 8)) p o.
Proof.
  intros Old Head p o Link. rewrite Head. induction Link as [NZ|p o Link IH NZ].
  - rewrite (proj1 (proj2 (Old _ _ (current _ _ _ NZ)))).
    unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) NZ). now apply current.
  - pose proof (proj1 (Old _ _ Link)) as Eq.
    pose proof (SelectRuntime.parent _ _ _ _ _ IH ltac:(congruence)) as Next.
    rewrite Eq,(proj1 (proj2 (Old _ _ (SelectRuntime.parent _ _ _ _ _ Link NZ)))) in Next. exact Next.
Qed.

Lemma survives w md c v t : let s := call_machine c in
  preservation w md c -> surviving s v -> stack v <= stack s -> top_link s v = top s ->
  frame_storage w c helper v t -> metadata_kept w s v -> surviving s t.
Proof.
  intros s Ready Old SP Head Keep Meta p o Link.
  destruct (entry_frames _ _ _ Ready) as (K & _ & Links & _ & Rows & _).
  destruct (Links p o Link) as (_ & _ & _ & _ & List & Range & _). fold s in Range,List.
  pose proof (visible _ _ Old Head p o Link) as Seen.
  destruct (proj1 Keep _ p o Seen ltac:(lia)) as [[A _] [B _]].
  destruct (Old p o Link) as (C & D & Arrays).
  assert (No : hole_at w helper v <> Some (top_link s v+8)) by (rewrite SelectPromotionRoots.no_hole; discriminate).
  rewrite A,(proj1 (B (or_intror No))).
  split; [exact C|]. split; [exact D|]. intros q Q. pose proof (Arrays _ Q) as [X Y].
  assert (Same : same_word v t q).
  { apply (proj2 Keep p o Seen ltac:(lia)).
    - now rewrite (proj1 (counts_kept _ _ _ _ Meta List)).
    - eapply surviving_storage; [exact Old|exact Meta|exact Link|exact List|lia|exact Q].
    - destruct Q as (i & I & _ & Loc). exact (proj1 (proj2 (proj2 (Rows _ _ Link) i I)) q Loc). }
  destruct Same. split; congruence.
Qed.

From Backend Require Import SelectHeap SelectFootprint SelectGetter SelectHelper.
Lemma retain w md rt c l v t K ro arrays more next flags arr :
  let m := lc_mem l in let s := call_machine c in let physical := ImageOrigin.lender c in
  ImageOrigin.source w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  stack v <= stack s -> top_link s v = top s -> valid_call w helper v -> loans w helper v physical ->
  call_helper rt helper v = Some t ->
  borrowed_storage w physical helper v t -> represents_memory w t next -> extends K m ro more next flags ->
  (forall d e, object_region d (m_regions m) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions next) = Some (mkRegion d e Stack Live) /\ (more d -> K d)) ->
  keeps_heap w K (loans w helper v) v t m ro arrays more next flags arr ->
  forall cfg, lc_mem cfg = next -> retained_on w md c cfg t more flags arr.
Proof.
  intros m s physical R H [_ Lock Apart Heap Cache Protect Rules Meta Held Hidden] SP Head Valid Loan Run
    (_ & _ & Locks & _ & Saved & Frames & _ & Caches) History Extension Stacks (_ & _ & _ & Shadow & Safe & Space & Private) cfg Eq.
  assert (Same : call_machine physical = s) by (unfold physical,ImageOrigin.lender; destruct (PacketRoot.adapter c); reflexivity).
  rewrite Same in Locks. destruct (Locks Lock Apart) as [Lock' Apart']. constructor; try assumption; try rewrite Eq.
  - exact History.
  - unfold s in Same. rewrite <- Same in Heap |- *. exact (Private physical Loan Heap).
  - pose proof (cache_unchanged _ _ _ _ v t Cache Caches) as Old.
    intros n g flag Row a b. destruct (Old _ _ _ Row) as (A & B & Hit).
    split; [exact A|]. split; [exact B|]. intros X Y.
    destruct (Hit X Y) as (Addr & Lower & Keep & Flag & obj & Found & Kind & Life).
    destruct (proj2 (proj2 Extension) _ _ Found (or_introl Keep)) as [At Flag']. unfold b. rewrite Flag'. split; [exact Addr|].
    split; [exact Lower|]. split; [now apply Extension|]. split; [exact Flag|]. exists obj. tauto.
  - unfold s in Same. rewrite <- Same in Protect |- *. exact (Safe physical Loan Protect).
  - unfold s in Same. rewrite <- Same in Rules |- *. exact (Shadow physical Loan Rules).
  - eapply keep_metadata; eassumption.
  - pose proof (ColdOrigin.source_preservation _ _ _ R) as Facts.
    eapply held_change_by; [exact Facts|exact Held| | |apply (Space physical Loan); exact (space_held _ _ _ _ _ _ _ _ Held)| |].
    + eapply (registered_ok _ _ H physical helper v t Valid Loan Run). exact (ColdOrigin.private_outside _ _ _ R).
    + eapply survives; [exact Facts|exact (links_held _ _ _ _ _ _ _ _ Held)|exact SP|exact Head| |exact Meta].
      unfold frame_storage in Frames. rewrite Same in Frames. exact Frames.
    + intros d D. destruct (Hidden d D) as [e F]. exact (proj2 (Stacks d e F)).
    + intros lw tag. now apply old_home.
  - intros d D. destruct (Hidden d D) as [e F]. exists e. exact (proj1 (Stacks d e F)).
Qed.

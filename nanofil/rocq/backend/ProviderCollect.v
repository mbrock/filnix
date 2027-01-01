(** Before the adapter copies the arguments, the collector can find
    every registered pointer in an older frame or an auxiliary array.
    The adapter has not yet changed the thread's top link. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64NativeHeap Located Gimso SelectRep SelectStack SelectRuntime SelectRetained SelectMapKeep
  SelectAuxKeep SelectPromotion SelectHeap SelectFootprint.
From Backend Require SelectCold ColdOrigin ImageOrigin PacketRoot ProviderFrames.
Local Open Scope Z_scope.

Lemma lift s v : surviving s v -> top v = top s -> tls v = tls s ->
  forall p o, linked_frame s (saved_origin s) p o -> linked_frame v (saved_origin v) p o.
Proof.
  intros Old Top TLS p o Link.
  assert (Head : top_link s v = top v) by (change (top_link s v = top_link v v); unfold top_link; now rewrite TLS).
  pose proof (ProviderFrames.visible _ _ Old (eq_trans Head Top) p o Link) as Seen.
  rewrite Head in Seen. unfold linked_frame,saved_origin.
  assert (NZ : top v <> 0) by (clear - Seen; induction Seen; assumption).
  now rewrite (proj2 (Z.eqb_neq _ _) NZ).
Qed.

(** The collector needs the saved roots, not a match between the
    caller's argument classes and the callee's parameter classes. *)
Lemma reduce_by w md c l v K ro arrays xs B : let s := call_machine c in
  caller_roots w B s (call_memory c) -> origin_tables w md s ->
  numbered_roots (registered_frame w) w s ->
  (forall i, pins (registered_frame w) i -> frozen (private (registered_frame w)) s (addr i)) ->
  (forall k i, handle_pins (registered_frame w) k i -> frozen (private (registered_frame w)) s (addr i)) ->
  retained_on w md c l v K ro arrays ->
  top v = top s -> tls v = tls s ->
  retained_on w md c l v (small w K v (lc_mem l) xs) ro arrays.
Proof.
  intros s Roots Origins Number Pins HPins State Top TLS.
  destruct (outside_at _ _ _ _ _ _ _ _ State) as [Same _ _ Older Held _ Handles].
  pose proof (metadata_at _ _ _ _ _ _ _ _ State) as Meta.
  pose proof (lift s v Older Top TLS) as Lift.
  refine (narrow_retained w md c l v K ro arrays (saved_origin v) (visible w K v (lc_mem l) xs)
    (SelectRuntime.promoted w K v (lc_mem l) xs) _ (fun _ t => or_introl t) (fun _ _ t => or_introl t) State _ _ _).
  - split.
    { intros b obj a k i Path Ki Found Pos Cap.
      assert (Life : r_life obj = Memory.Live).
      { destruct (r_life obj) eqn:Life; [reflexivity|].
        pose proof (Amd64Checks.freed_end _ _ _ _ (headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ State) _ _ Ki Found) Life).
        unfold Amd64Published.pointer_position in Pos. lia. }
      destruct Path; [left;right;right|right;right]; exists b,obj,a; auto 8. }
    intros b obj a d target [Trace|Carry] Ki Found Pos Cap Target Life;
      [left; eapply through_shadow|right; eapply packet_edge]; eassumption.
  - intros p cap Root NZ. destruct (Number p cap Root) as (Span & Access & Find).
    assert (Word : word_at v p = word_at s p).
    { apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same,Span. lia. }
    fold s in Find. destruct (Find ltac:(congruence)) as
      [(a & o & i & Link & Listed & Index & Eq)|(a & o & i & j & Link & Listed & I & Nonzero & J & At)].
    + left. destruct (SelectCold.slot_counts _ _ _ _ _ Meta Listed Index) as [Info Now].
      exists a,o. split; [exact (Lift _ _ Link)|]. split; [exact (proj1 (proj1 (proj2 Origins) _ _ Listed))|].
      split; [now rewrite Info|]. exists i. split; [exact Now|]. rewrite <- Eq. split; [|reflexivity].
      apply all_mapped_spec. intros j J. rewrite (proj2 (Same _ (Span (p+j) ltac:(change (0 <= j < 8) in J; lia)))).
      exact (proj1 (all_mapped_spec _ _ _) Access j J).
    + right. destruct Roots as (_ & _ & _ & Rows & _).
      pose proof (proj1 (proj2 (Rows _ _ Link) i I)) as Valid. fold s in Valid.
      assert (Keep : forall q, aux_locations s (a+16+8*i) q -> same_word s v q).
      { intros q Q. apply (proj2 (proj2 (Older _ _ Link))). exists i. auto. }
      destruct (counts_kept _ _ _ _ Meta Listed) as (Eq & _ & Counts).
      exists a,o. split; [exact (Lift _ _ Link)|]. split; [exact (proj1 (proj1 (proj2 Origins) _ _ Listed))|].
      rewrite Eq. split; [exact Listed|]. exists i. split.
      * unfold aux_index. now rewrite (proj1 (Counts 16 ltac:(auto))),
          (proj1 (Counts 36 ltac:(auto))), (proj1 (Counts 40 ltac:(auto))).
      * split.
        -- apply (lower_floor _ (stack s+8)); [unfold stack; pose proof (get_reg_range S64 RSP s); lia|].
           exact (proj1 (array_kept _ _ _ _ _ _ (proj1 (Counts 16 ltac:(auto))) Valid Keep)).
        -- cbn zeta. rewrite (proj1 (Keep _ (or_introl eq_refl))). split; [exact Nonzero|]. exists j.
           rewrite (proj1 (Keep _ (or_intror (conj Nonzero (or_introl eq_refl))))). rewrite At in NZ |- *. auto.
  - intros i P. destruct (Held i P) as [Ki [obj F]].
    pose proof (Amd64Checks.lower_range _ _ _ _ (headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ State) _ _ Ki F)).
    exact (proj1 (frozen_trace _ _ _ _ _ K (lc_mem l) _ _ i Roots Meta Older Same Lift (Pins i P)) ltac:(lia)).
  - intros k i P.
    destruct (special_headers _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ State) k i (Handles k i P)) as [[Range _] _].
    destruct (proj1 (frozen_source _ _ _ _ _ (saved_origin v) _ i Roots Meta Older Same Lift (HPins k i P)) ltac:(lia))
      as [Slot|Array]; [now left|right; now left].
Qed.

Lemma reduce w md c l v K ro arrays xs : let s := call_machine c in
  PacketRoot.Generic.ready w md c -> retained_on w md c l v K ro arrays ->
  top v = top s -> tls v = tls s ->
  retained_on w md c l v (small w K v (lc_mem l) xs) ro arrays.
Proof.
  intros s Ready.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & B & flags &
      _ & _ & _ & _ & _ & _ & _ & Roots & _ & _ & Origins & _ & _ & _ & Number & _ & _ & Pins & HPins & _).
  exact (reduce_by w md c l v K ro arrays xs B Roots Origins Number
    (fun i P => proj1 (Pins i P)) (fun k i P => proj1 (HPins k i P))).
Qed.

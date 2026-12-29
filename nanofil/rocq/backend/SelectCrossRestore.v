(** When the callee returns, the caller recovers the stack space that
    it lent to the call. The registered bytes account for the rest of
    the caller's frame, including its links to older frames. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectStack
  SelectRuntime SelectRetained SelectMap SelectContext SelectFramed SelectFramedSafety SelectImport SelectAdmission
  SelectRebind SelectCrossProtect SelectFileExit SelectMapKeep SelectAuxKeep.
Import ListNotations.
Local Open Scope Z_scope.

Lemma retained_rebind w D s m v K ro arr : retained w s m v K ro arr <-> retained (rebind w D) s m v K ro arr.
Proof.
  split; intros [Hist Locks Caches Heap Data Apart Rules Meta]; constructor; try assumption.
  - now apply apart_same.
  - now apply rules_same.
  - exact (proj2 (apart_same w D _ _ _ _ _) Apart).
  - exact (proj2 (rules_same w D _ _ _ _ _) Rules).
Qed.

(** The compiler classifies each word in the returned arrays. The
    unchanged links and counts let us find each caller entry there. *)
Lemma compiled_entries w base s v K m K' m' : let h := top s in
  tls s = tls base -> stack s <= stack base -> surviving s v -> metadata_kept w s v ->
  context_slots w base K m s (stack s+8) -> top_link s v = top_link s s ->
  context_slots w s K' m' v (stack v) ->
  all_slots w K' m' v (tls base) (stack v) (top_link base v) (word_at v (top_link base v+8)) /\
  kept_entries w base s K m v K' m'.
Proof.
  intros h TLS Low Kept Meta Before Head After. unfold context_slots in *. unfold kept_entries.
  replace (top_link base s) with h in Before |- * by (change (top_link s s = top_link base s); unfold top_link; now rewrite TLS).
  replace (top_link base v) with (top_link s v) by (unfold top_link; now rewrite TLS).
  rewrite Head in After |- *. change (top_link s s) with h in After |- *.
  destruct Before as (((ls & End) & Frames) & _ & Rows & Cover).
  destruct After as (Shape & Words & Cells & _). split; [rewrite <- TLS; now split|].
  assert (Same : forall p o, frame_chain s h (word_at s (h+8)) p o -> linked_frame s (saved_origin s) p o).
  { intros p o L. assert (NZ : h <> 0) by (clear -L; induction L; assumption).
    unfold saved_origin. fold h. now rewrite (proj2 (Z.eqb_neq _ _) NZ). }
  assert (Forward : forall p o, frame_chain s h (word_at s (h+8)) p o -> frame_chain v h (word_at v (h+8)) p o).
  { intros p o L. induction L as [NZ|q r Path IH NZ].
    - rewrite (proj1 (proj2 (Kept _ _ (Same _ _ (current _ _ _ NZ))))). now constructor.
    - pose proof (parent _ _ _ _ _ Path NZ) as Next.
      pose proof (proj1 (Kept _ _ (Same _ _ Path))) as Eq.
      pose proof (parent _ _ _ _ _ IH ltac:(now rewrite Eq)) as New.
      now rewrite Eq,(proj1 (proj2 (Kept _ _ (Same _ _ Next)))) in New. }
  intros p o L i I. destruct (Frames _ _ L) as (_ & _ & _ & _ & _ & _ & List & _).
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C).
  assert (J : aux_index v (word_at v o) i).
  { unfold aux_index. now rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))). }
  pose proof (proj2 (proj2 (proj2 (Cells _ _ (Forward _ _ L)) i J))) as Items.
  assert (Keep : forall q, aux_locations s (p+16+8*i) q -> same_word s v q).
  { intros q Q. apply (proj2 (proj2 (Kept _ _ (Same _ _ L)))). exists i. split; [exact I|].
    split; [eapply lower_floor; [|exact (proj1 (proj2 (Rows _ _ L) i I))]; lia|exact Q]. }
  cbn zeta in Items |- *. rewrite (proj1 (Keep _ (or_introl eq_refl))) in Items. intros NZ j Range id EqId _ obj _.
  rewrite (proj1 (Keep _ (or_intror (conj NZ (or_introl eq_refl))))) in Items.
  specialize (Items NZ j Range). rewrite (proj1 (Keep _ (or_intror (conj NZ (or_intror (ex_intro _ j (conj Range eq_refl))))))) in Items.
  exact Items.
Qed.

Theorem restore E w md origin c F thread D ge pc v o m :
  let a := call_machine origin in let s := call_machine c in
  ready w md origin -> stack_space w origin -> overflow_backed w origin -> outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered F w c -> surviving a s -> registered_at w thread c F D ->
  compiled_delivery E (rebind w D) ge c pc v o m ->
  delivered_open_with E F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _)
    (fr & fuel & ir & K & ro & arr & Start & Neg & Run & Empty & Done & Exit & Free & Out & _ &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held).
  pose proof Entry as (Addr & _ & _ & _ & _ & Limit & Thread & High & _).
  assert (State : retained w s m v K ro arr) by (apply (proj2 (retained_rebind w D _ _ _ _ _ _)); exact Small).
  exists fr,fuel,ir,K,ro,arr. split; [exact Start|]. split; [exact Neg|]. split; [exact Run|].
  split; [exact Empty|]. split; [exact Done|]. split; [exact Exit|]. split; [exact Free|]. split; [exact Out|].
  split; [exact (eq_trans (proj1 Restore) Addr)|]. split; [exact Restore|]. split.
  - exact (returned_links w F c v Valid Parents (fun p t L => proj1 (links_held _ _ _ _ _ _ _ _ Held p t L))).
  - split; [exact Words|]. split.
    + rewrite Base. apply retained_rebind. exact (wide_retained w md origin c F Ready Base Entry Links Space v m K ro arr State Lock).
    + split; [rewrite <- Thread; exact Lock|]. split.
      * rewrite Loan,Base. refine (wide_backed w origin c F Base Entry v m K ro arr State D Overflow Loan Back _ (bytes_held _ _ _ _ _ _ _ _ Held)).
        intros x Range Miss. apply Complete. right. rewrite Base. now split.
      * split; [rewrite <- Thread,<- Limit; exact End|]. split; [|exact Held].
        eapply (compiled_entries w (outer F) s v (SelectContext.kept F) (call_memory c));
          [exact Thread|exact High|exact (links_held _ _ _ _ _ _ _ _ Held)|exact (metadata_intact _ _ _ _ _ _ _ State)|
           exact (proj2 (proj2 (proj2 Valid)))|exact (proj2 (proj2 (proj2 (proj2 Restore))))|exact Slots].
Qed.

(** The return helper may replace both call buffers, but it never
    polls the collector. Every object in the caller's map survives
    until the epilogue pops the current frame. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Located Gimso SelectRep SelectStack SelectReturn SelectInv SelectRuntime SelectRetained
  SelectPoll SelectCold SelectGetterFrame SelectMap SelectMapKeep SelectMapOuter SelectMapChain SelectStoreHelper.
From Backend Require SelectAuxKeep.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition helper := "filc_prepare_to_return_with_data".

Record returning w md c l rc K ro arr v : Prop := {
  heap : retained_on w md c l v K ro arr;
  registers : frame rc (call_machine c) v;
  area : exit_area rc (call_machine c) v;
  pages : mapped_slots w (call_machine c) K (lc_mem l) v;
  links : callers_linked w (call_machine c) (call_machine c) v;
  bound : word_at v (tls (call_machine c)) = limit (call_machine c);
  free : lock_state w (bytes v) (tls (call_machine c)) = released;
  mapping : backed c v
}.

(** The helper leaves the origin word alone. The same frame map
    therefore describes both the ordinary slots and the local arrays. *)
Lemma preserved_map w md c l v t K ro arr :
  let s := call_machine c in let h := top_link s v in let o := word_at v (h+8) in
  ready w md c -> retained_on w md c l v K ro arr -> helper_prefix c v ->
  scan_shape w v (tls s) (stack v) h o -> mapped_slots w s K (lc_mem l) v ->
  top_link s t = h -> metadata_kept w v t -> frame_storage w c helper v t ->
  mapped_slots w s K (lc_mem l) t.
Proof.
  intros s h o Ready Held (Range & NZ & Low & ls & Prefix) Shape (Outer & Words & Arrays) Top Meta [Frames Aux].
  assert (Rows : row_storage w v t h o).
  { intros p origin Link. destruct (Frames _ _ _ Link (proj1 (proj2 Shape _ _ Link))) as (A & B & C).
    split; [exact A|]. split; [intros; apply B; now left|exact C]. }
  assert (Head : same_word v t (h+8)).
  { pose proof (current v h o NZ) as Link. apply (proj1 (proj2 (Frames _ _ _ Link (proj1 (proj2 Shape _ _ Link))))).
    right. discriminate. }
  unfold mapped_slots. cbn zeta. rewrite Top,(proj1 Head). split.
  - eapply helper_outer; [exact (initial_shape _ _ _ Ready)|exact (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Held))|
      exact Outer|exact (metadata_at _ _ _ _ _ _ _ _ Held)|exact Range|exact NZ|exact Low|exact Prefix|exact Rows].
  - split.
    + refine (proj2 (helper_map w c v t K K _ (lc_mem l) o (conj Shape Words) Meta Rows _ _ (fun _ _ H => H))).
      * intros _. exact (eq_trans (proj2 Head) (proj1 (proj2 (proj2 (proj2 Shape _ _ (current v h o NZ)))))).
      * intros x obj Member At. split; [exact Member|now exists obj].
    + eapply SelectAuxKeep.keep_rows; [exact Shape|exact Arrays|exact Meta|exact Rows| | |auto].
      * intros p origin Link Above Listed q (i & I & Good & Q) Away.
        refine (Aux _ _ Link Above Listed q _ Away). exists i. split; [exact I|]. split; [|exact Q].
        eapply SelectAuxKeep.lower_floor; [|exact Good]. unfold s in *. lia.
      * intros x obj Member At. split; [exact Member|now exists obj].
Qed.

Lemma after_call w md rt c l rc K ro arr v t :
  let s := call_machine c in let h := top_link s v in
  ready w md c -> honest w rt -> returning w md c l rc K ro arr v -> rc_framed rc = true ->
  tls v = tls s -> scan_shape w v (tls s) (stack v) h (word_at v (h+8)) ->
  checked_input w helper v -> borrows w c helper v -> call_helper rt helper v = Some t ->
  borrowed_storage w c helper v t -> returning w md c l rc K ro arr t.
Proof.
  intros s h Ready H [Held Frame Area Pages Links Limit Lock Map] Framed Thread Shape Input Loan Call Storage.
  pose proof (return_ok _ _ H v t Input Call) as [Conv [Unchanged _]].
  pose proof (frame_stack c rc s v (conj (Z.le_refl _) eq_refl) Frame Area) as Range.
  destruct (exit_link _ _ _ Area Framed) as (Base & d & Slot & D).
  pose proof (exit_low _ _ _ Area) as Depth.
  assert (Bounds : top v <> 0 /\ stack v <= top v /\ top v + 16 <= stack s).
  { rewrite (proj1 (previous _ _ _ Frame Framed Thread)),(proj1 (proj2 Frame)). unfold frame_link,at_slot,s in *. lia. }
  destruct Bounds as (NZ & Low & High).
  assert (Prefix : helper_prefix c v).
  { eapply active_prefix; [exact (chain_nil md s v)|exact Frame|exact Framed|exact Thread|exact (proj2 Range)|exact NZ|unfold s in *; lia]. }
  destruct (store_intact w c v t helper (or_intror (conj eq_refl (conj (initial_cc _ _ _ Ready) (proj1 Range)))) Thread Low NZ Storage Conv) as [Keep _].
  destruct (Unchanged K _ ro arr (history_at _ _ _ _ _ _ _ _ Held)
    (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ Held))))) (retained_heap _ _ _ _ _ _ _ _ Held)) as [Hist Stable].
  destruct (store_retained w md c l v t helper K ro arr arr rt (or_intror eq_refl) Ready H Input Call Prefix Held Loan Storage Hist Stable) as [After Same].
  assert (Back : backed c t) by (intros x L; rewrite (intact_maps _ _ _ _ Keep _ L); now apply Map).
  pose proof (intact_meta _ _ _ _ Keep) as Meta.
  assert (Top : top_link s t = h).
  { etransitivity; [exact (intact_top _ _ _ _ Keep)|unfold h,top_link; rewrite <- Thread; reflexivity]. }
  constructor.
  - exact After.
  - destruct Frame as (BP & SP & Slot' & Rest & Words). destruct Conv as [[Regs Stack] _].
    split; [rewrite Regs by (simpl; intuition discriminate); exact BP|].
    split; [now rewrite (intact_sp _ _ _ _ Keep)|]. split; [exact Slot'|]. split.
    + intros r R Miss. rewrite <- (Rest r R Miss). destruct r; simpl in R; try solve [intuition discriminate]; apply Regs; simpl; intuition discriminate.
    + intros a x Saved. rewrite <- (Words a x Saved). destruct (Z.eq_dec a (tls s+16)) as [->|Other]; [exact Top|].
      refine (proj1 (Stack a _)). unfold stack_word,reg64_at. fold (stack v). rewrite BP,SP. fold s.
      assert (Range' : at_slot s (depth rc) <= a <= stack s).
      { unfold saved in Saved. rewrite Framed in Saved. fold s in Saved. pose proof (exit_nonneg _ _ _ Area).
        destruct Saved as [[-> _]|[[-> _]|[(off & At & -> & _)|[(r & off & InR & -> & _)|[(off & _ & Bound & -> & _)|[[-> _]|[-> _]]]]]]];
          try rewrite Slot in At; try injection At as <-; try pose proof (exit_saves _ _ _ Area _ _ InR); unfold at_slot,s in *; lia. }
      intuition lia.
  - exact (proj1 (frame_mapping c s v t rc Map Back (Z.le_refl _) eq_refl eq_refl Area)).
  - exact (preserved_map w md c l v t K ro arr Ready Held Prefix Shape Pages Top Meta (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Storage))))))).
  - exact (linked_after w c s v t rc Links (Z.le_refl _) Frame Framed Thread NZ Low High Keep Meta).
  - exact (eq_trans (intact_limit _ _ _ _ Keep) Limit).
  - exact (eq_trans Same Lock).
  - exact Back.
Qed.

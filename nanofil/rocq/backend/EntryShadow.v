(** Each nonzero [[lower]] in a fresh data shadow names a retained
    object, a handle or an unnamed function. This accounts for headers that
    the collector protects after a private stack write. *)
From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64NativeHeap
  Amd64Aux Amd64Published SelectHeap SelectFootprint SelectRep SelectRuntime.
From Backend Require Import EntryHeap.
Local Open Scope Z_scope.
Section Capture.
Variable w : world.
Variable K : tracked.
Variable m : mem.
Variable flag : oid -> bool.
Variable v : machine.
Let ar := arrays_of v.
Hypothesis H : heap_on K m flag ar v.
Hypothesis F : fresh m.
Hypothesis Clear : forall x, owns K m ar x -> ~ protected_word w v (plain (fun _ => False)) m ar v x.
Hypothesis Pin : forall lw b, shadow_ref K m ar v lw (OpaqueFn b) -> lw = b /\ outside_function w b.

Lemma target lw c : shadow_ref K m ar v lw c ->
  (lw = 0 /\ c = CNone) \/
  (exists b r, K b /\ object_region b (m_regions m) = Some r /\ lw = addr b /\ c = object_cap b (flag b)) \/
  c = OpaqueFn lw \/ exists k i, c = Special k i /\ lw = addr i /\ handles K k i.
Proof.
  intros (b & obj & a & B & O & P & NZ & Read & <-).
  pose proof (shadows_on _ _ _ _ _ H b obj B O a P) as S.
  unfold shadow_on in S. rewrite (proj2 (Z.eqb_neq _ _) NZ) in S.
  destruct S as (_ & _ & _ & _ & _ & Root). rewrite Read in Root.
  destruct Root as [[[Native Cap]|(d & r & R & Dead & _)]|[(n & Bad & _)|[(q & Eq & L & _)|Handle]]].
  - inversion Native as [|d r R E C].
    + left. auto.
    + right. left. exists d,r. rewrite <- C in Cap. unfold object_cap in Cap.
      destruct Cap as [Bad|(i & Eq & I)]; [destruct (flag d); discriminate|].
      assert (d = i) by (destruct (flag d),(flag i); congruence). subst i. auto.
  - rewrite (proj1 F _ _ R) in Dead. discriminate.
  - contradiction (proj1 (proj2 F) _ _ Bad).
  - right. right. left. congruence.
  - right. right. now right.
Qed.

Lemma original lw b f : shadow_ref K m ar v lw (object_cap b f) ->
  lw = addr b /\ K b /\ exists r, object_region b (m_regions m) = Some r.
Proof.
  intros Ref. destruct (target _ _ Ref) as [[_ Bad]|[(d & r & D & R & E & C)|[Bad|(k & i & Bad & _)]]];
    unfold object_cap in *; destruct f; try discriminate;
    assert (b = d) by (destruct (flag d); congruence); subst d; eauto.
Qed.

Lemma handle_gap b r k i : K b -> object_region b (m_regions m) = Some r -> handles K k i ->
  addr b <= addr i-16 \/ addr i <= addr b-16.
Proof.
  intros B R I. set (x := Z.max (addr b-16) (addr i-16)).
  destruct (Z_lt_ge_dec x (addr i)); [|unfold x in *; lia].
  assert (X : handle_word K x) by (exists k,i; split; [exact I|unfold x; lia]).
  pose proof (proj1 (special_space _ _ _ _ _ H x X _ _ B R)). unfold x in *. lia.
Qed.

Theorem rules : authorized w K -> shadow_rules w v K m ar v.
Proof.
  intro Auth. split.
  - intros lw b f Ref. destruct (original _ _ _ Ref) as [-> [B [r R]]].
    split; [contradiction|]. intros _. split; [exact (proj1 (array_on _ _ _ _ _ H _ _ B R))|].
    split.
    + intros x X. apply Clear. right. exists b,r. split; [exact B|]. split; [exact R|left; lia].
    + split.
      * intros x X W. pose proof (proj1 (special_space _ _ _ _ _ H _ W _ _ B R)). lia.
      * split.
        -- intros d cap S Ne. destruct (target _ _ S) as [[-> _]|[(j & u & J & U & -> & _)|[Eq|(k & i & _ & -> & I)]]].
           ++ pose proof (headers_on _ _ _ _ _ H _ _ B R) as A. destruct A. lia.
           ++ pose proof (disjoint_on _ _ _ _ _ H _ _ _ _ B J R U ltac:(congruence)). lia.
           ++ subst cap. destruct (Pin _ _ S) as [_ Registered].
              destruct (Z_le_gt_dec (addr b) (d-16)); [now left|]. right.
              destruct (Z_le_gt_dec d (addr b-16)); [assumption|]. exfalso.
              apply (Clear (Z.min d (addr b)-1)).
              ** right. exists b,r. split; [exact B|]. split; [exact R|]. left. lia.
              ** apply protect_metadata. right. right. right. exists d. split; [exact Registered|lia].
           ++ exact (handle_gap _ _ _ _ B R I).
        -- assert (Unique : forall d obj, K d -> object_region d (m_regions m) = Some obj -> addr d = addr b -> d = b).
           { intros d obj D O Eq. destruct (oid_eqb d b) eqn:E; [now apply oid_eqb_eq|].
             apply oid_eqb_neq in E. pose proof (disjoint_on _ _ _ _ _ H _ _ _ _ D B O R E). lia. }
           split; [exact Unique|]. intros d g S Eq. destruct (original _ _ _ S) as [_ [D [u U]]]. exact (Unique _ _ D U Eq).
  - split.
    + intros lw n (b & r & a & _ & _ & _ & _ & _ & Bad). contradiction (proj1 (proj2 F) _ _ Bad).
    + split; [exact Pin|]. split; [exact Auth|]. intros x X. apply Clear. now left.
Qed.

Theorem protected : protected_apart w v K m ar v.
Proof.
  intros x W b r B R.
  assert (Away : ~ owns K m ar x -> (x < addr b-16 \/ Z.max (addr b) (r_end r) <= x) /\ ~ in_array ar b r x /\
    forall a q, box_at m ar v b a q -> x < q \/ q+16 <= x).
  { intro N. assert (Out : ~ (addr b-16 <= x < Z.max (addr b) (r_end r) \/ in_array ar b r x)).
    { intro X. apply N. right. now exists b,r. }
    split; [lia|]. split; [tauto|]. intros a q Q. contradiction (no_box _ _ _ _ _ H F _ _ _ B Q). }
  destruct W as [Res|Meta|Frame|n g f At Range|g Pending Range|t d u a lw Change D U P NZ Read Missing Range].
  - apply Away. intro X. apply (Clear _ X). now constructor.
  - apply Away. intro X. apply (Clear _ X). now apply protect_metadata.
  - apply Away. intro X. apply (Clear _ X). now apply protect_frame.
  - apply Away. intro X. apply (Clear _ X). eapply protect_data; eassumption.
  - apply Away. intro X. apply (Clear _ X). eapply protect_pending; eassumption.
  - assert (Same : forall y, in_array ar d u y -> bytes t y = bytes v y).
    { intros y Y. apply (intact K m ar v t Change).
      - intros z Z0 Res. apply (Clear _ Z0). now constructor.
      - right. exists d,u. auto. }
    rewrite (same_tag ar v t d u a P NZ Same) in Read.
    pose proof (proj1 (direct_slot _ _ _ _ _ H F _ _ _ D U P NZ)) as Even.
    unfold resolved in Read. rewrite Even,Z.eqb_refl in Read.
    assert (Ref : shadow_ref K m ar v lw (aux_at m a)).
    { exists d,u,a. unfold resolved. rewrite Even,Z.eqb_refl. intuition. }
    destruct (target _ _ Ref) as [[E _]|[(i & obj & I & O & E & _)|[Eq|(k & i & _ & E & I)]]].
    + pose proof (headers_on _ _ _ _ _ H _ _ B R) as A. destruct A. split; [lia|]. split.
      * intros [_ X]. unfold ar,arrays_of,aux_address in X. pose proof (Z.mod_pos_bound (read_at S64 (bytes v) (addr b-8)) (2^48) ltac:(lia)). lia.
      * intros p q Q. contradiction (no_box _ _ _ _ _ H F _ _ _ B Q).
    + exfalso. apply Missing. exists i,obj. auto.
    + rewrite Eq in Ref. apply Away. intro X. apply (Clear _ X),protect_metadata.
      right. right. right. exists lw. split; [exact (proj2 (Pin _ _ Ref))|exact Range].
    + refine (special_space _ _ _ _ _ H x _ b r B R). exists k,i. subst lw. split; [exact I|lia].
Qed.
End Capture.

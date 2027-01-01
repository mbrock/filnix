(** A successful free changes the lifetime of one object without
    deleting its [[region]]. Saved pointers can still name it. A
    pointer that already names the free singleton keeps that lower. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64NativeHeap Amd64Checks
  Amd64Published Located SelectTerms SelectRep SelectFootprint SelectRuntime SelectRetained SelectFree.
Local Open Scope Z_scope.

(** Freeing an object sets its end address to its start address.
    We check that this address fits in 48 bits and that all other
    objects keep their bounds. *)
Lemma bounds_after w K m m' ro arrays v lw p : home_lower w K m ro v lw (ptr_cap p) ->
  heap_on K m ro arrays v -> free_res (WPtr p) m = Some (ok,m') ->
  objects_fit (m_regions m) -> freed_empty (m_regions m) ->
  objects_fit (m_regions m') /\ freed_empty (m_regions m').
Proof.
  intros Home Image Free Fit Empty. cbn [free_res] in Free.
  assert (Obj : forall b obj, object_region b (m_regions m) = Some obj ->
    (r_life obj = Freed \/ K b) -> object_free_res b (ptr_addr p) m = Some (ok,m') ->
    objects_fit (m_regions m') /\ freed_empty (m_regions m')).
  { intros b obj Found Keep. unfold object_free_res. destruct (ptr_addr p =? 0); [now intros [= ->]|].
    rewrite Found. destruct (negb (kind_eqb (r_kind obj) Heap)); [discriminate|].
    destruct (negb (ptr_addr p =? addr b)); [discriminate|].
    destruct (r_life obj) eqn:Life; try discriminate.
    destruct (replace_region _ _ _) as [rs|] eqn:Change; [|discriminate]. intros [= <-].
    destruct Keep as [Bad|Keep]; [congruence|].
    pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Image b obj Keep Found)) as Range.
    split; intros d r At; cbn [m_regions] in At; rewrite (object_region_replace _ _ _ _ d Change eq_refl) in At;
      destruct (oid_eqb d b) eqn:E; try (apply oid_eqb_eq in E; subst d); try solve [exact (Fit _ _ At)|exact (Empty _ _ At)].
    - injection At as <-. cbn [r_end]. lia.
    - injection At as <-. reflexivity. }
  destruct Home as [[[Root Keep]|(b & obj & Found & Life & _ & E & _)]|[(n & E & _)|[(x & E & _)|(k & i & E & _)]]].
  - remember (ptr_cap p) as cap. destruct Root as [|b obj Found].
    + cbn [cap_free_res] in Free. destruct (_ =? _) in Free; [injection Free as <-; auto|discriminate].
    + destruct Keep as [Bad|(i & Eq & Ki)]; [destruct (ro b); discriminate|]. assert (i = b) by (unfold object_cap in Eq; destruct (ro b), (ro i); congruence). subst i. apply (Obj b obj Found); destruct (ro b); simpl in *; intuition discriminate.
  - rewrite E in Free. apply (Obj b obj Found); [now left|now destruct (ro b)].
  - rewrite E in Free. cbn [cap_free_res] in Free. destruct (_ =? _) in Free; [injection Free as <-; auto|discriminate].
  - rewrite E in Free. cbn [cap_free_res] in Free. destruct (_ =? _) in Free; [injection Free as <-; auto|discriminate].
  - rewrite E in Free. cbn [cap_free_res] in Free. destruct (_ =? _) in Free; [injection Free as <-; auto|discriminate].
Qed.

Lemma region_after p m m' b obj : free_res (WPtr p) m = Some (ok,m') ->
  object_region b (m_regions m) = Some obj -> object_region b (m_regions m') = Some obj \/
  (r_kind obj = Heap /\ r_life obj = Live /\ object_region b (m_regions m') = Some (mkRegion b (addr b) Heap Freed)).
Proof.
  intros Free Found. destruct (free_res_frees _ _ _ _ Free) as [->|(d & r & At & Kind & Life & Change & _)].
  - now left.
  - rewrite (object_region_replace _ _ _ _ b Change eq_refl). destruct (oid_eqb b d) eqn:E; [|now left].
    apply oid_eqb_eq in E. subst d. rewrite Found in At. injection At as <-. now right.
Qed.

Lemma lower_after w K m m' ro v t lw cap p : free_res (WPtr p) m = Some (ok,m') ->
  metadata_kept w v t -> home_lower w K m ro v lw cap -> home_lower w K m' ro t lw cap.
Proof.
  intros Free Meta Root.
  pose proof (home_change w K K m m ro ro v t lw cap Root eq_refl ltac:(auto) ltac:(auto) ltac:(auto) Meta) as Next.
  destruct Next as [[[Native Keep]|(b & obj & Found & Life & Rest)]|Fn]; [| |now right].
  - left. left. split; [|exact Keep]. destruct Native as [|b obj Found]; [constructor|].
    destruct (region_after _ _ _ _ _ Free Found) as [Same|(_ & _ & Same)]; econstructor; eassumption.
  - left. right. exists b,obj. destruct (region_after _ _ _ _ _ Free Found) as [Same|(_ & Bad & _)];
      [split; [exact Same|now split]|congruence].
Qed.

Lemma cache_effect_after w c K m m' ro v t p : free_res (WPtr p) m = Some (ok,m') ->
  cache_effect w c implementation v t -> cache_state w K m ro v -> cache_state w K m' ro t.
Proof.
  intros Free Caches Data n g flag Entry a b.
  destruct (cache_unchanged _ _ _ _ _ _ Data Caches n g flag Entry) as (A & B & Get).
  split; [exact A|]. split; [exact B|]. intros X Y.
  destruct (Get X Y) as (U & V & Keep & Read & obj & Found & Kind & Life).
  refine (conj U (conj V (conj Keep (conj Read (ex_intro _ obj _))))).
  destruct (region_after _ _ _ _ _ Free Found) as [Same|[Bad _]]; [split; [exact Same|now split]|congruence].
Qed.

(** An adapter receives arguments in a buffer, so it lends no argument
    words on the stack to free. The loan and the public roots describe
    the same entry machine even when the argument lists differ. *)
Lemma retained_after_by w md c lender l next K ro arrays v t p :
  preservation w md c -> call_machine lender = call_machine c ->
  retained_on w md c l v K ro arrays -> helper_prefix c v ->
  free_res (WPtr p) (lc_mem l) = Some (ok,lc_mem next) ->
  borrowed_storage w lender implementation v t -> frame_unchanged (registered_frame w) v t ->
  represents_memory w t (lc_mem next) ->
  keeps_heap w K (fun d => d = lender) v t (lc_mem l) ro arrays K (lc_mem next) ro arrays ->
  retained_on w md c next t K ro arrays /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros Ready Base [_ Lock Apart Storage Data Safe Rules Info Held Hidden] (SP & NZ & Low & ls & Prefix)
    Free Loan Saved Hist (_ & _ & NewHandles & Shadows & Protect & Space & Private).
  destruct Loan as (_ & _ & Coherent & Same & Meta & Frames & _ & Caches).
  specialize (Shadows lender eq_refl). specialize (Protect lender eq_refl). specialize (Private lender eq_refl).
  unfold frame_storage in Frames. rewrite Base in Coherent,Same,Frames,Shadows,Protect,Private.
  destruct (Coherent Lock Apart) as [Lock' Apart'].
  split; [|apply Same; cbn; intuition discriminate].
  constructor; try assumption.
  - exact (Private Storage).
  - exact (cache_effect_after _ _ _ _ _ _ _ _ _ Free Caches Data).
  - exact (Protect Safe).
  - exact (Shadows Rules).
  - exact (keep_metadata _ _ _ _ Info Meta).
  - eapply held_change_by; [exact Ready|exact Held|exact Saved| | |auto|].
    + eapply helper_surviving_by; [exact Ready|exact (links_held _ _ _ _ _ _ _ _ Held)|eassumption..].
    + exact (Space lender eq_refl (space_held _ _ _ _ _ _ _ _ Held)).
    + intros lw cap. eapply lower_after; eassumption.
  - intros b B. destruct (Hidden b B) as [e F]. exists e.
    destruct (region_after _ _ _ _ _ Free F) as [At|[Bad _]]; [exact At|discriminate].
Qed.

(** A caller can keep a pointer to an object after freeing it. We
    show that the collector can still find the pointer on the stack
    and that its [[capability]] still names the same object. *)
Lemma retained_after w md c l next K ro arrays v t p :
  ready w md c -> retained_on w md c l v K ro arrays -> helper_prefix c v ->
  free_res (WPtr p) (lc_mem l) = Some (ok,lc_mem next) ->
  borrowed_storage w c implementation v t -> frame_unchanged (registered_frame w) v t ->
  represents_memory w t (lc_mem next) ->
  keeps_heap w K (fun d => d = c) v t (lc_mem l) ro arrays K (lc_mem next) ro arrays ->
  retained_on w md c next t K ro arrays /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intro Ready. exact (retained_after_by w md c c l next K ro arrays v t p (fixed_preservation _ _ _ Ready) eq_refl).
Qed.

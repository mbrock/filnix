(** The collector must never mistake a stack address for a heap object.
    We remove the new local's address from the set of objects to keep
    alive. No existing [[root]] needs that address. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64NativeHeap SelectLocalFrame SelectLocalSpace
  Amd64Aux Amd64Published Located Gimso SelectHeap SelectRep SelectFootprint SelectRuntime SelectRetained SelectStoreHeap.
Local Open Scope Z_scope.

Section Local.
Context (m : mem) (base n : Z) (Free : object_region (new_id m base) (m_regions m) = None) (K : SelectFootprint.tracked).
Let t := allocated m (local_req n) base.
Let kept := Track (fun b => K b /\ b <> new_id m base) (handles K).

Lemma old_region b obj : object_region b (m_regions m) = Some obj ->
  object_region b (m_regions t) = Some obj /\ b <> new_id m base.
Proof. intro At. split; [exact (lookup_old m (local_req n) base b obj At)|congruence]. Qed.

Lemma known b obj : kept b -> object_region b (m_regions t) = Some obj ->
  object_region b (m_regions m) = Some obj.
Proof.
  intros [_ Ne]. cbn [t allocated m_regions object_region r_id].
  rewrite (proj2 (oid_eqb_neq _ _) (not_eq_sym Ne)), lookup_retire.
  destruct (object_region b _) as [r|]; [exact (fun H => H)|discriminate].
Qed.

Lemma old_root ro lw cap : native_root m ro lw cap -> (cap = CNone \/ exists i, cap = object_cap i (ro i) /\ K i) ->
  native_root t ro lw cap /\ (cap = CNone \/ exists i, cap = object_cap i (ro i) /\ kept i).
Proof.
  intros [|b obj At] Keep; [split; [constructor|auto]|].
  destruct (old_region _ _ At) as [New Ne]. split; [econstructor; eassumption|].
  destruct Keep as [Null|(i & Eq & D)]; [now left|]. right. exists i. split; [exact Eq|]. split; [exact D|]. unfold object_cap in Eq. destruct (ro i), (ro b); congruence.
Qed.

Lemma old_lower ro v lw cap : lower_on K m ro v lw cap -> lower_on kept t ro v lw cap.
Proof.
  intros [[[Root Keep]|(b & obj & At & Rest)]|Fn]; [left; left; now apply old_root| |now right].
  left. right. exists b,obj. split; [now apply old_region|exact Rest].
Qed.

Lemma old_home w ro v lw cap : home_lower w K m ro v lw cap -> home_lower w kept t ro v lw cap.
Proof.
  intros [[[Root Keep]|(b & obj & At & Rest)]|Fn]; [left; left; now apply old_root| |now right].
  left. right. exists b,obj. split; [now apply old_region|exact Rest].
Qed.

Lemma old_box arrays v b a q : kept b -> box_at t arrays v b a q -> box_at m arrays v b a q.
Proof. intros B (r & F & Rest). exists r. split; [exact (known _ _ B F)|exact Rest]. Qed.

Context (Fresh : fresh m (local_req n) base) (Empty : Runtime.freed_empty (m_regions m)).

Lemma outside_local b obj x : object_region b (m_regions m) = Some obj -> addr b <= x < r_end obj ->
  m_bytes t x = m_bytes m x /\ aux_at t x = aux_at m x.
Proof.
  intros F Range. destruct (r_life obj) eqn:L; [|specialize (Empty _ _ F L); lia].
  cbn [t allocated m_bytes aux_at m_aux].
  rewrite (outside_grant _ _ _ _ _ _ Fresh F L (or_introl eq_refl) Range). now split.
Qed.

Lemma old_heap ro arrays v : heap_on K m ro arrays v -> heap_on kept t ro arrays v.
Proof.
  intros [Header Separate Data Map Array Space Shadow Ends Boxes Heads UniqueHandles Away]. constructor.
  10: exact Heads.
  10: exact UniqueHandles.
  10: { intros x Word b obj B At. destruct (Away x Word b obj (proj1 B) (known _ _ B At)) as (Out & ArrayAway & BoxAway).
        split; [exact Out|]. split; [exact ArrayAway|]. intros a q Box. apply (BoxAway a q). now apply old_box. }
  2: { intros b obj d other B D At There. exact (Separate _ _ _ _ (proj1 B) (proj1 D)
         (known _ _ B At) (known _ _ D There)). }
  8: { intros b a q B Box. destruct (Boxes b a q (proj1 B) (old_box _ _ _ _ _ B Box)) as [Out Unique]. split.
       - intros d obj x D F. exact (Out d obj x (proj1 D) (known _ _ D F)).
       - intros d p y D Y. exact (Unique d p y (proj1 D) (old_box _ _ _ _ _ D Y)). }
  all: intros b obj B At; apply (known _ _ B) in At; destruct B as [B _].
  - now apply Header.
  - intros x Range. rewrite (proj1 (outside_local _ _ _ At Range)). exact (Data _ _ B At x Range).
  - exact (Map _ _ B At).
  - exact (Array _ _ B At).
  - intros x InA d other D There. exact (Space _ _ B At x InA _ _ (proj1 D) (known _ _ D There)).
  - intros a Pos. specialize (Shadow _ _ B At a Pos). unfold shadow_on in *.
    rewrite (proj2 (outside_local _ _ a At ltac:(unfold pointer_position in Pos; lia))).
    assert (Same : atomic_address t a = atomic_address m a).
    { destruct (r_life obj) eqn:L; [|specialize (Empty _ _ At L); unfold pointer_position in Pos; lia].
      cbn [t allocated atomic_address]. rewrite (outside_grant _ _ _ _ _ a Fresh At L (or_introl eq_refl) ltac:(unfold pointer_position in Pos; lia)). reflexivity. }
    unfold pair_entry. rewrite Same. destruct (arrays b =? 0); [exact Shadow|]. destruct Shadow as (Low & High & Acc & Pair & Even & Root).
    split; [exact Low|]. split; [exact High|]. split; [exact Acc|]. split; [exact Pair|]. split; [exact Even|now apply old_lower].
  - exact (Ends b obj B At).
Qed.

Lemma old_cache w ro v : cache_state w K m ro v -> cache_state w kept t ro v.
Proof.
  intros Cache id g flag Lookup. destruct (Cache _ _ _ Lookup) as (A & B & Published).
  split; [exact A|]. split; [exact B|]. intros P Q.
  destruct (Published P Q) as (Addr & Lower & Keep & Flag & obj & At & Rest).
  destruct (old_region _ _ At). split; [exact Addr|]. split; [exact Lower|].
  split; [now split|]. split; [exact Flag|]. now exists obj.
Qed.

Lemma old_protected w s arrays v : protected_apart w s K m arrays v -> protected_apart w s kept t arrays v.
Proof.
  intros Apart x Word b obj B At. enough (Old : protected_word w s K m arrays v x).
  { destruct (Apart x Old b obj (proj1 B) (known _ _ B At)) as (Out & Array & Boxes).
    split; [exact Out|]. split; [exact Array|]. intros a q Box. apply (Boxes a q). now apply old_box. }
  destruct Word as [R|M|F|id g flag Data Range|g Pending Range|u d r a lw Change D Found Pos NZ Read Out Range];
    [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|]; eauto.
  eapply protect_shadow with (u:=u) (b:=d) (obj:=r) (a:=a) (lw:=lw); try eassumption.
  - exact (proj1 D).
  - exact (known _ _ D Found).
  - intros (i & other & Eq & Keep & Old). destruct (old_region _ _ Old) as [New Ne]. apply Out. exists i,other. unfold kept. cbn [plain members]. auto.
Qed.

Lemma old_ref arrays v lw cap : shadow_ref kept t arrays v lw cap -> shadow_ref K m arrays v lw cap.
Proof.
  intros (b & obj & a & B & At & Pos & NZ & Word & Slot). exists b,obj,a. split; [exact (proj1 B)|].
  apply (known _ _ B) in At. rewrite (proj2 (outside_local _ _ a At ltac:(unfold pointer_position in Pos; lia))) in Slot.
  auto 6.
Qed.

Lemma old_shadows w s arrays v : shadow_rules w s K m arrays v -> shadow_rules w s kept t arrays v.
Proof.
  intros (Object & Fn & Opaque & Auth & Away). split.
  2: { split; [intros; apply Fn; now apply old_ref|]. split; [intros; apply Opaque; now apply old_ref|]. split; [exact Auth|].
       intros x Held Word. apply (Away x Held). destruct Word;
         [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto. }
  intros lw b flag Ref. destruct (Object lw b flag (old_ref _ _ _ _ Ref)) as [Singleton Same].
  split; [exact Singleton|]. intro Eq. destruct (Same Eq) as (Access & Apart & Others).
  split; [exact Access|]. split.
  - intros x Range Word. apply (Apart x Range). destruct Word;
      [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto.
  - destruct Others as (Handles & Sep & Unique & SameRef). split; [exact Handles|].
    split; [intros d cap Other; apply (Sep d cap); now apply old_ref|].
    split.
    + intros d obj D R. exact (Unique d obj (proj1 D) (known _ _ D R)).
    + intros d f H. apply (SameRef d f). now apply old_ref.
Qed.
End Local.

(** The caller may have asked the collector to keep some pointers alive.
    They still point to the same objects after the function allocates
    a local. *)
Lemma retain_local w md c l next v K ro arrays base n :
  ready w md c -> local_objects (call_function c) <> nil \/ nested md ->
  SelectLocalSpace.local_change (local_space w) (lc_mem l) (lc_mem next) ->
  lc_mem next = allocated (lc_mem l) (local_req n) base ->
  object_region (new_id (lc_mem l) base) (m_regions (lc_mem l)) = None ->
  fresh (lc_mem l) (local_req n) base -> Runtime.freed_empty (m_regions (lc_mem l)) ->
  retained_on w md c l v K ro arrays ->
  retained_on w md c next v (Track (fun b => K b /\ b <> new_id (lc_mem l) base) (handles K)) ro arrays.
Proof.
  intros Ready Locals Change Eq Free Fresh Empty [History Lock Cache Heap Data Apart Shadows Meta Outside Hidden].
  constructor; try assumption.
  - exact (local_stable _ _ _ (initial_locals _ _ _ Ready) Locals v _ _ History Change).
  - rewrite Eq. intros t Map Private. eapply old_heap; [exact Free|exact Fresh|exact Empty|now apply Heap].
  - rewrite Eq. now apply old_cache.
  - rewrite Eq. now apply old_protected.
  - rewrite Eq. now apply old_shadows.
  - destruct Outside as [Bytes Slots Sep Links Pins Rows]. rewrite Eq. constructor; try assumption.
    + intros p cap At. apply old_home; [exact Free|now apply Slots].
    + intros x X. split; [exact (proj1 (Sep x X))|]. intros b obj B Found.
      destruct (proj2 (Sep x X) b obj (proj1 B) (known _ _ n K b obj B Found)) as (Out & Array & Boxes).
      split; [exact Out|]. split; [exact Array|]. intros a q Box. apply (Boxes a q). exact (old_box _ _ n K _ _ _ _ _ B Box).
    + intros i Pin. destruct (Pins _ Pin) as [I [obj At]]. split; [split; [exact I|congruence]|].
      exists obj. exact (lookup_old _ (local_req n) base _ _ At).
    + intros b B [Old _]. exact (Rows b B Old).
  - rewrite Eq. intros b B. destruct (Hidden _ B) as [e F]. exists e. exact (lookup_old _ (local_req n) base _ _ F).
Qed.

(** A local write can change the payload and the [[aux]] array.
    Neither range belongs to an object the collector must retain. *)
Lemma retain_write w md c l next v (K : tracked) ro arrays base n off width val aux boxes :
  let m := lc_mem l in let space := local_space w in
  ready w md c -> local_objects (call_function c) <> nil \/ nested md ->
  fst space <= addr base -> addr base+n <= snd space ->
  object_region base (m_regions m) = Some (mkRegion base (addr base+n) Stack Live) ->
  (forall i, 0 <= i < n -> exclusive m base (addr base+i)) -> ~ K base ->
  0 <= off -> off+width <= n ->
  (forall x, ~ addr base <= x < addr base+n -> aux x = m_aux m x /\ boxes x = atomic_address m x) ->
  lc_mem next = mkMem (m_bytes (store_bytes m (addr base+off) width val)) (m_regions m) aux boxes ->
  retained_on w md c l v K ro arrays -> retained_on w md c next v K ro arrays.
Proof.
  intros m space Ready Locals Low High At Own Out Start End Same Eq [History Lock Cache Heap Data Apart Shadows Meta Outside Hidden].
  assert (Unchanged : forall b obj x, K b -> object_region b (m_regions m) = Some obj ->
    pointer_position (addr b) obj x -> aux x = m_aux m x /\ boxes x = atomic_address m x).
  { intros b obj x B Found Inside. apply Same. intro I. unfold pointer_position in Inside.
    destruct (Own (x-addr base) ltac:(lia)) as [_ Only]. apply Out. rewrite <- (Only b obj Found ltac:(lia)). exact B. }
  constructor; try assumption; rewrite Eq.
  - apply (local_stable _ _ _ (initial_locals _ _ _ Ready) Locals v _ _ History).
    eapply local_write; [exact Low|exact High|exact At|reflexivity|].
    intros x Away. split; [|exact (Same x Away)]. cbn [store_bytes m_bytes].
    destruct (_ && _) eqn:E; [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E; lia|reflexivity].
  - intros t Map Private. destruct (Heap t Map Private) as [Header Separate Bytes Mapped Array Space Shadow Ends Plain].
    constructor; try assumption.
    + intros b obj B Found x Inside. cbn [store_bytes m_bytes]. destruct (_ && _) eqn:E; [|now apply Bytes with b obj].
      rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E.
      destruct (Own (x-addr base) ltac:(lia)) as [_ Only]. exfalso. apply Out. rewrite <- (Only b obj Found ltac:(lia)). exact B.
    + intros b obj B Found x Inside. specialize (Shadow _ _ B Found x Inside).
      unfold shadow_on,aux_at in *. unfold pair_entry. cbn [m_aux atomic_address].
      rewrite (proj1 (Unchanged _ _ _ B Found Inside)),(proj2 (Unchanged _ _ _ B Found Inside)). destruct (arrays b =? 0); [exact Shadow|].
      destruct Shadow as (Lo & Hi & Acc & Pair & Even & Root).
      split; [exact Lo|]. split; [exact Hi|]. split; [exact Acc|]. split; [exact Pair|]. split; [exact Even|].
      eapply (lower_same _ m _ t); [reflexivity|reflexivity|intros; reflexivity|exact Root].
  - exact Data.
  - eapply protected_transport; [exact Apart|apply Heap; [reflexivity|intros; now split]|reflexivity|reflexivity|intros; reflexivity].
  - set (t := mkMem _ _ aux boxes).
    assert (Old : forall lw cap, shadow_ref K t arrays v lw cap -> shadow_ref K m arrays v lw cap).
    { intros lw cap (b & obj & x & B & Found & Pos & NZ & Read & Cap).
      exists b,obj,x. split; [exact B|]. split; [exact Found|]. split; [exact Pos|]. split; [exact NZ|]. split; [exact Read|].
      unfold aux_at. rewrite <- (proj1 (Unchanged _ _ _ B Found Pos)). exact Cap. }
    destruct Shadows as (Object & Fn & Opaque & Auth & ApartHandles). split.
    2: { split; [intros; apply Fn; now apply Old|]. split; [intros; apply Opaque; now apply Old|]. split; [exact Auth|].
         intros x Held Word. apply (ApartHandles x Held). destruct Word;
           [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto. }
    intros lw b flag Ref. destruct (Object lw b flag (Old _ _ Ref)) as [Singleton Rules].
    split; [exact Singleton|]. intro E. destruct (Rules E) as (Access & Away & Others).
    split; [exact Access|]. split.
    + intros x Range Word. apply (Away x Range). destruct Word;
        [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto.
    + destruct Others as (Handles & Sep & Unique & SameRef). split; [exact Handles|]. split; [intros d cap Other; apply (Sep d cap); now apply Old|].
      split; [exact Unique|]. intros d f H. apply (SameRef d f). now apply Old.
  - destruct Outside as [Bytes Slots Sep Links Pins Rows]. constructor; try assumption.
    intros p cap Root. eapply home_change; [exact (Slots _ _ Root)|reflexivity|auto|auto|auto|intros; now split].
  - exact Hidden.
Qed.

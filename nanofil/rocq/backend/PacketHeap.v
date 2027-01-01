(** The promotion helper copies the argument buffer into a fresh heap
    object. We check that the copy leaves the sender's frame and the runtime
    tables intact. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Checks Amd64Published Amd64NativeHeap SelectFootprint
  Amd64Aux SelectTerms SelectHeap SelectRuntime SelectRep PacketImage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition id := Oid 16 O.
Definition obj := mkRegion id 96 Heap Live.
Definition low v := forall x, 0 <= x < 128 -> mapped v x = true.
Definition header v := forall x, 0 <= x < 16 -> bytes v x = grant x.
(** Linking the sender and the leaf together moves the sender's origin
    records. Promotion must preserve the bytes of either layout. *)
Definition fixed_at data hi v := forall x, 2048 <= x < hi -> bytes v x = data x /\ mapped v x = true.
Definition history_at data hi v t := low v /\ fixed_at data hi v /\
  ((m_regions t = [] /\ bytes v 0 = 0) \/ (m_regions t = [obj] /\ header v)).
Definition fixed := fixed_at image 45000.
Definition history := history_at image 45000.
Definition above s := 128 + stack_slack <= limit s /\ 96 <= tls s /\ 128 <= stack s.
Definition valid name (_ : machine) := name = promote_name \/ reporter name.
Definition world_at data hi rows := SelectRuntime.World valid (fun c _ _ => above (call_machine c)) (history_at data hi)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) rows 2064
  (fun n => if name_eqb n (TAtom "leaf") then Some 41040 else None)
  (fun _ => False) (fun _ _ => False) (fun _ => None) (fun n => name_eqb n (TAtom "leaf")) [] empty_frame (0,0).
Definition shared := world_at image 45000 origins.
Definition high D := forall x, private D x -> 96 <= x.
Lemma metadata_range D x : metadata (rebind shared D) x -> 2048 <= x < 45000.
Proof.
  intros [Free|[(o & info & (key & [E|[E|[E|[E|[]]]]]) & Range)|[(n & b & Pin & Range)|(? & BadOpaque & _)]]]; try contradiction.
  1: { change (2064-16 <= x < 2064) in Free. lia. }
  all: try (injection E as A B C; subst; lia).
  all: cbn [shared world_at rebind function_lower] in Pin; destruct (name_eqb _ _) in Pin; [|discriminate];
    injection Pin as <-; unfold function_bytes in Range; lia.
Qed.
Lemma only b r : object_region b [obj] = Some r -> b = id /\ r = obj.
Proof.
  cbn [object_region obj r_id]. destruct (oid_eqb id b) eqn:E; [|discriminate].
  apply oid_eqb_eq in E. intros [= <-]. now split.
Qed.
Lemma slot v : low v -> header v -> header_at (set_reg S64 RCX 16 v) 16 obj true /\
    accessible S64 8 v = true /\ aux_address (bytes v) 16 = 0.
Proof.
  intros M H.
  assert (Read : forall z a, 0 <= a -> a + Z.of_nat (size_bytes z) <= 16 ->
    read_at z (bytes v) a = read_at z grant a).
  { intros z a Lo Hi. apply read_at_agree. intros i Bound. apply H. lia. }
  assert (Map : forall z a, 0 <= a -> a + Z.of_nat (size_bytes z) <= 16 -> accessible z a v = true).
  { intros z a Lo Hi. apply all_mapped_spec. intros i Bound. apply M. lia. }
  unfold aux_address. split; [constructor|split]; cbn [bytes mapped set_reg r_life obj]; try reflexivity; try discriminate;
    try (apply Map; vm_compute; easy); try (rewrite Read; vm_compute; easy); vm_compute; easy.
Qed.
Lemma stored_at {data hi} v t K ro arrays b r : history_at data hi v t -> heap_on K t ro arrays v -> K b ->
    object_region b (m_regions t) = Some r -> b = id /\ r = obj /\ arrays b = 0.
Proof.
  intros (M & _ & [[E _]|[E H]]) Heap Keep Found; [rewrite E in Found; discriminate|].
  pose proof (proj2 (array_on _ _ _ _ _ Heap b r Keep Found)) as Arr.
  rewrite E in Found. destruct (only _ _ Found) as [-> ->]. rewrite <- Arr. exact (conj eq_refl (conj eq_refl (proj2 (proj2 (slot _ M H))))).
Qed.
Lemma stored v t K ro arrays b r : history v t -> heap_on K t ro arrays v -> K b ->
    object_region b (m_regions t) = Some r -> b = id /\ r = obj /\ arrays b = 0.
Proof. exact (@stored_at image 45000 v t K ro arrays b r). Qed.
Definition blank t := m_regions t = [obj] /\ forall x, 16 <= x < 96 ->
  m_bytes t x = 0 /\ m_aux t x = CNone /\ atomic_address t x = None.
Lemma blank_store t a : blank t -> blank (store_bytes t a 8 0).
Proof.
  intros [E Data]. split; [exact E|]. intros x I. destruct (Data x I) as (Z & C & A).
  cbn [store_bytes m_bytes m_aux atomic_address]. rewrite Z. split; [|auto].
  destruct (_ && _) eqn:T; [|reflexivity]. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in T.
  unfold byte_of. rewrite Z.div_0_l by (apply Z.pow_nonzero; lia). reflexivity.
Qed.
Lemma blank_snap vs t a : Forall (fun x => x = WInt 0 \/ x = null) vs -> blank t -> blank (snapshot_values vs a t).
Proof.
  intro All. revert t a. induction All as [|x l [->| ->] Tail IH]; intros t a Data; [exact Data|apply IH,blank_store,Data|].
  apply IH. destruct (blank_store t a Data) as [E Cells]. split; [exact E|].
  intros y I. destruct (Cells y I) as (B & C & A). split; [exact B|]. cbn [store_aux m_aux atomic_address].
  destruct (y =? a); [now split|exact (conj C A)].
Qed.
Lemma blank_alloc t : m_regions t = [] -> blank (allocated t (heap_req 16 72) 16).
Proof.
  intro E. split.
  - cbn [allocated m_regions new_id]. unfold new_id. rewrite E. reflexivity.
  - intros x I. cbn [allocated m_bytes m_aux atomic_address].
    change (16 + req_extent (heap_req 16 72)) with 96. rewrite (proj2 (Z.leb_le 16 x)) by lia.
    rewrite (proj2 (Z.ltb_lt x 96)) by lia. auto.
Qed.
Lemma blank_heap v t (K : SelectFootprint.tracked) ro arrays : authorized shared K -> blank t -> low v -> header v ->
  (forall x, 16 <= x < 96 -> bytes v x = 0) -> ro id = true -> arrays id = 0 -> heap_on K t ro arrays v.
Proof.
  intros NoneIssued [E Data] M H Zero R A. constructor.
  10: { intros k i Held. contradiction (NoneIssued k i Held). }
  10: { intros k i h j Held. contradiction (NoneIssued k i Held). }
  10: { intros x (k & i & Held & _). contradiction (NoneIssued k i Held). }
  2: { intros b r d s _ _ F G Ne. rewrite E in F,G. destruct (only _ _ F), (only _ _ G). congruence. }
  8: { intros b a q _ (r & F & _ & NZ & _). rewrite E in F. destruct (only _ _ F) as [-> _]. contradiction. }
  all: intros b r Keep Found; rewrite E in Found; destruct (only _ _ Found) as [-> ->].
  - rewrite R. exact (proj1 (slot _ M H)).
  - intros x I. destruct (Data x I) as [B _]. rewrite B,Zero by exact I. lia.
  - intros x I. change (16 <= x < 96) in I. apply M. lia.
  - rewrite A. exact (proj2 (slot _ M H)).
  - intros x [NZ _]. contradiction.
  - intros a [Lo [Hi _]]. change (16 <= a) in Lo. change (a+8 <= 96) in Hi.
    rewrite A. exact (proj2 (Data a ltac:(lia))).
  - reflexivity.
Qed.
Lemma away v x : 96 <= x -> bytes (reply v) x = bytes v x.
Proof. intro H. change ((if (0 <=? x) && (x <? 96) then grant x else bytes v x) = bytes v x). rewrite (proj2 (Z.ltb_ge x 96) H),andb_false_r. reflexivity. Qed.
Lemma same v a : 96 <= a -> same_word v (reply v) a.
Proof. intro H. split; [|reflexivity]. apply read_at_agree. intros i I. apply away. lia. Qed.
Lemma inside v x : 0 <= x < 96 -> bytes (reply v) x = grant x.
Proof. intros [L H]. change ((if (0 <=? x) && (x <? 96) then grant x else bytes v x) = grant x). rewrite (proj2 (Z.ltb_lt x 96) H),(proj2 (Z.leb_le 0 x) L). reflexivity. Qed.
Lemma cleared v x : 16 <= x < 96 -> bytes (reply v) x = 0.
Proof.
  intro I. rewrite inside by lia. assert (All : forallb (fun j => grant (Z.of_nat j) =? 0) (seq 16 80) = true) by reflexivity.
  apply forallb_forall with (x:=Z.to_nat x) in All; [rewrite Z2Nat.id,Z.eqb_eq in All by lia; exact All|rewrite in_seq; lia].
Qed.
Section Layout.
Variable data : Z -> Z.
Variable hi : Z.
Variable rows : list (option (string * string) * Z * Z).
Let w := world_at data hi rows.
Hypothesis Floor : forall x, metadata w x -> 96 <= x.
Lemma new_heap_at D t v K ro arrays : high D -> blank t -> low v -> fixed_at data hi v ->
    ro id = true -> arrays id = 0 -> forall old m0 oldro oldarrays,
    authorized w old -> authorized w K ->
    keeps_heap (rebind w D) old (fun c => above (call_machine c)) v (reply v) m0 oldro oldarrays K t ro arrays.
Proof.
  intros High Blank M Fixed RO Arr old m0 oldro oldarrays Old NoneIssued.
  assert (H : header (reply v)) by (intros x I; apply inside; lia).
  assert (Hist : history_at data hi (reply v) t).
  { split; [exact M|]. split; [|right; exact (conj (proj1 Blank) H)].
    intros x I. rewrite away by lia. exact (Fixed x I). }
  pose proof (blank_heap (reply v) _ K ro arrays NoneIssued Blank M H (cleared v) RO Arr) as Heap.
  assert (Zero : forall d r, K d -> object_region d (m_regions t) = Some r -> arrays d = 0).
  { intros d r D0 F. exact (proj2 (proj2 (stored_at _ _ _ _ _ _ _ Hist Heap D0 F))). }
  split; [exact Heap|]. split; [exact NoneIssued|]. split; [intros k i Held; contradiction (Old k i Held)|]. split.
  - intros c _ _. split; [intros lw b flag|split; [intros lw n|split; [intros lw n|split; [exact NoneIssued|intros x (k & i & Held & _); contradiction (NoneIssued k i Held)]]]]; intros (d & r & a & Keep & F & _ & NZ & _);
      contradiction (NZ (Zero _ _ Keep F)).
  - split.
    + intros c (L & T & S) _ x Word b r Keep Found.
      split; [|split; [intros [NZ _]|intros a q (r' & _ & _ & NZ & _)]; exfalso; exact (NZ (Zero _ _ Keep Found))].
      destruct (stored_at _ _ _ _ _ _ _ Hist Heap Keep Found) as [-> [-> _]]. right. change (96 <= x).
      destruct Word as [R|Meta|Frame|n g flag Bad|g Bad|u d s a lw Change E F P NZ].
      * unfold reserved,cc,cc_at in R; lia.
      * exact (Floor x Meta).
      * destruct Frame as (p & o & _ & Bound & [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]);
          try pose proof (storage_floor (call_machine c) (stack (call_machine c)+8) p o q 96 ltac:(lia) ltac:(lia) Aux); lia.
      * discriminate.
      * contradiction.
      * contradiction (NZ (Zero _ _ E F)).
    + split.
      * intros c _ _ x Priv. split; [intros (k & i & Held & _); contradiction (NoneIssued k i Held)|].
        intros b r Keep F. split; [|split; [intros [NZ _]|intros a q (r' & _ & _ & NZ & _)];
          exfalso; exact (NZ (Zero _ _ Keep F))].
        destruct (stored_at _ _ _ _ _ _ _ Hist Heap Keep F) as [-> [-> _]]. right. exact (High x Priv).
      * intros c (L & T & S) _ u Map Change.
        assert (Same : forall x, 0 <= x < 96 -> bytes u x = bytes (reply v) x).
        { intros x I. apply Change. unfold cc,cc_at. lia. }
        apply blank_heap; [exact NoneIssued|exact Blank|unfold low; now rewrite Map| | |exact RO|exact Arr].
        -- intros x I. rewrite Same by lia. now apply H.
        -- intros x I. rewrite Same by lia. now apply cleared.
Qed.
Lemma packet_zero K t ro v vs : authorized shared K -> m_regions t = [] -> 72 = 8 * Z.of_nat (List.length vs) ->
    forallb (zeroes v) (seq 0 9) = true ->
    (forall i x, nth_error vs i = Some x -> packet_word K t ro v i x) ->
    Forall (fun x => x = WInt 0 \/ x = null) vs.
Proof.
  intros NoneIssued E Size Test Words. apply Forall_forall. intros x Entry. apply In_nth_error in Entry as [i F].
  pose proof (Words i x F) as Word. assert (I : (i < List.length vs)%nat) by (apply nth_error_Some; congruence).
  apply forallb_forall with (x:=i) in Test; [|rewrite in_seq; lia]. unfold zeroes in Test.
  rewrite andb_true_iff,!Z.eqb_eq in Test. destruct Test as [Raw Aux].
  unfold packet_word,FileCall.packet_word,reg64_at in Word. cbn zeta in Word. unfold word_at,packet,tls in Raw,Aux.
  destruct x as [z|[a cap]|]; try contradiction; rewrite Raw,Aux in Word.
  - left. now rewrite <- (proj1 Word).
  - right. cbn [ptr_addr ptr_cap] in Word. destruct Word as [<- [[[Root _]|(b & r & F' & _)]|[(n & _ & Range & _)|[(b & _ & Eq & Range & _)|(k & d & _ & _ & Held)]]]];
      [|rewrite E in F'; discriminate|lia|lia|contradiction (NoneIssued k d Held)].
    inversion Root; [reflexivity|]. match goal with H : object_region _ _ = _ |- _ => rewrite E in H; discriminate end.
Qed.
Lemma promotion_at D v : high D -> available v = true -> promote (rebind w D) v (reply v).
Proof.
  intros High Test. unfold available in Test. rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le in Test.
  destruct Test as [[[[S T] Size] Empty] Zeros]. split.
  - split.
    + constructor.
      * intros r Outside. destruct r; try reflexivity; exfalso; apply Outside; vm_compute; tauto.
      * intros a [Lo _]. apply same. unfold stack in S. unfold reg64_at in Lo. lia.
    + apply same. unfold thread_top_frame,reg64_at. unfold tls in T. lia.
  - cbn zeta. rewrite Size. split; [reflexivity|]. rewrite (proj2 (Z.eqb_neq 72 0) ltac:(lia)).
    intros K t ro arrays vs (M & Fixed & Init) Old Count Words [NoneIssued _]. cbn zeta.
    destruct Init as [[E _]|[_ H]]; [|specialize (H 0 ltac:(lia)); rewrite Empty in H; discriminate].
    change (reg64_at (reply v) RAX) with 16.
    pose proof (blank_snap vs _ 16 (packet_zero _ _ _ _ _ NoneIssued E Count Zeros Words) (blank_alloc t E)) as Blank.
    split; [unfold fresh; rewrite E; repeat split; try (vm_compute; easy); intros; discriminate|].
    split; [vm_compute; easy|]. split; [intros i r F; rewrite E in F; discriminate|].
    split.
    + split; [exact M|]. split; [intros x I; rewrite away by lia; exact (Fixed x I)|].
      right. split; [exact (proj1 Blank)|intros x I; apply inside; lia].
    + exists 0. apply new_heap_at; [exact High|exact Blank|exact M|exact Fixed| | |exact NoneIssued|exact NoneIssued]; unfold new_id; rewrite E; reflexivity.
Qed.
End Layout.
Lemma floor x : metadata shared x -> 96 <= x.
Proof. intro Meta. pose proof (metadata_range empty_frame x Meta). lia. Qed.
Lemma new_heap D t v K ro arrays : high D -> blank t -> low v -> fixed v ->
    ro id = true -> arrays id = 0 -> forall old m0 oldro oldarrays,
    authorized shared old -> authorized shared K ->
    keeps_heap (rebind shared D) old (fun c => above (call_machine c)) v (reply v) m0 oldro oldarrays K t ro arrays.
Proof. exact (new_heap_at image 45000 origins floor D t v K ro arrays). Qed.
Lemma promotion D v : high D -> available v = true -> promote (rebind shared D) v (reply v).
Proof. exact (promotion_at image 45000 origins floor D v). Qed.

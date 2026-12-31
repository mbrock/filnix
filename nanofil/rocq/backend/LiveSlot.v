(** The runtime keeps one global and one heap slot. After allocating or
    freeing the slot, we check its new header and recover the global's
    contents from the old heap. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
 ImageViews Amd64AuditTransfer Amd64AuditRegisters.
From Backend Require SelectStoreHeap DirectGrants.
From Backend Require Import LiveFiles LiveLinks.
Import ListNotations.
Local Open Scope Z_scope.
Lemma outside v z h x : x < 96 \/ h <= x -> bytes (paint v z h) x = bytes v x.
Proof. intros X. cbn [paint set_reg set_bytes bytes]. destruct (_ && _) eqn:E; [|easy]. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. lia. Qed.
Lemma inside v z h x : 96 <= x < h -> bytes (paint v z h) x = mark z x.
Proof. intros X. cbn [paint set_reg set_bytes bytes]. rewrite (proj2 (Z.leb_le _ _) (proj1 X)),(proj2 (Z.ltb_lt _ _) (proj2 X)). reflexivity. Qed.
Lemma next v m t z h : history v m -> 112 <= h <= 128 ->
 (m_regions t = [live;PublishedData.obj] /\ z = 128 \/ m_regions t = [dead;PublishedData.obj] /\ z = 112) ->
 history (paint v z h) t.
Proof.
 intros [[_ [M _]] Fix] H R. split.
 - unfold phase. rewrite inside by lia. change (mark z 96) with z. split; [now right|]. split; [exact M|intros; apply inside; lia].
 - intros x X. rewrite outside by (unfold fixed in X;lia). exact (Fix x X).
Qed.
Lemma header v m r : history v m -> object_region slot (m_regions m) = Some r ->
 header_at (set_reg S64 RCX 112 v) 112 r false /\ accessible S64 104 v = true /\ aux_address (bytes v) 112 = 0.
Proof.
 intros H R. assert (Map : forall z a, 96 <= a -> a + Z.of_nat (size_bytes z) <= 112 -> accessible z a v = true).
 { intros z a Lo Hi. apply all_mapped_spec. intros. apply (proj1 (proj2 (proj1 H))); lia. }
 pose proof (slot_read _ _ S64 (112-16) H ltac:(lia) ltac:(vm_compute;easy)) as A.
 pose proof (slot_read _ _ S64 (112-8) H ltac:(lia) ltac:(vm_compute;easy)) as B.
 pose proof (slot_read _ _ S8 (112-2) H ltac:(lia) ltac:(vm_compute;easy)) as C.
 destruct (proj1 (proj1 H)) as [[E Z]|[[E Z]|[E Z]]]; rewrite E in R; try discriminate;
   first [change (Some live = Some r) in R | change (Some dead = Some r) in R]; injection R as <-; rewrite Z in A,B,C;
   unfold aux_address; split; constructor; cbn [set_reg bytes mapped];
   try reflexivity; try discriminate; try (apply Map; vm_compute;easy); try rewrite A; try rewrite B; try rewrite C; vm_compute; easy.
Qed.
Local Abbreviation g := (global_id 64).
Lemma rebuild v m K ro arr t u (J:tracked) flag aux : history v m -> heap_on K m ro arr v -> history t u ->
 authorized LiveFiles.world J ->
 mapped t = mapped v -> (forall x, 48 <= x < 80 -> bytes t x = bytes v x) ->
 (J g -> K g) -> flag g = ro g -> aux g = arr g ->
 (forall x, 64 <= x < 80 -> m_bytes u x = m_bytes m x /\ m_aux u x = m_aux m x /\ atomic_address u x = atomic_address m x) ->
 (J slot -> flag slot = false /\ aux slot = 0) ->
 (object_region slot (m_regions u) = Some live -> forall x, 112 <= x < 128 ->
 bytes t x = 0 /\ m_bytes u x = 0 /\ m_aux u x = CNone /\ atomic_address u x = None) -> heap_on J u flag aux t.
Proof.
 intros H Old N Auth Map Keep G F A Data S Init.
 assert (R : object_region g (m_regions m) = Some PublishedData.obj) by (destruct (proj1 (proj1 H)) as [[E _]|[[E _]|[E _]]]; rewrite E; reflexivity).
 assert (Zero : forall b r, J b -> object_region b (m_regions u) = Some r -> aux b = 0).
 { intros b r B T. destruct (one _ _ _ _ N T) as [[-> _]|[-> _]]; [rewrite A; exact (plain _ _ _ _ _ H Old _ _ (G B) R)|apply S,B]. }
 constructor.
 10: { intros k i Held. contradiction (Auth k i Held). }
 10: { intros k i h j Held. contradiction (Auth k i Held). }
 10: { intros x (k & i & Held & _). contradiction (Auth k i Held). }
 2: { intros b r d o B D T U Ne. destruct (one _ _ _ _ N T) as [[-> ->]|[-> [->| ->]]]; destruct (one _ _ _ _ N U) as [[-> ->]|[-> [->| ->]]]; try congruence; vm_compute; intuition discriminate. }
 5: { intros b r B T x [NZ _]. contradiction (NZ (Zero _ _ B T)). }
 7: { intros b a q B (r & T & _ & NZ & _). contradiction (NZ (Zero _ _ B T)). }
 all: intros b r B T; pose proof (Zero _ _ B T) as Zr; destruct (one _ _ _ _ N T) as [[-> ->]|[-> Cases]].
 - rewrite F. eapply SelectStoreHeap.header_same; [exact Map|intros x X; apply Keep; change (48 <= x < 64) in X; lia|exact (headers_on _ _ _ _ _ Old _ _ (G B) R)].
 - rewrite (proj1 (S B)). exact (proj1 (header _ _ _ N T)).
 - intros x X. change (64 <= x < 80) in X. rewrite Keep,(proj1 (Data x X)) by lia. exact (payload_on _ _ _ _ _ Old _ _ (G B) R x X).
 - intros x X. destruct Cases as [->| ->]; [|change (112 <= x < 112) in X;lia]. destruct (Init T x X) as (-> & -> & _). auto with zarith.
 - rewrite Map. exact (mapped_on _ _ _ _ _ Old _ _ (G B) R).
 - intros x X. apply (proj1 (proj2 (proj1 N))). destruct Cases as [->| ->]; cbn [live dead r_end slot addr] in X; lia.
 - destruct (array_on _ _ _ _ _ Old _ _ (G B) R) as [L E]. split; [unfold accessible; now rewrite Map|].
   rewrite A,<-E. unfold aux_address. f_equal. apply read_at_agree. intros j X. apply Keep. change (48 <= 56+j < 80). cbn in X. lia.
 - rewrite Zr. exact (proj2 (header _ _ _ N T)).
 - intros a P. pose proof (shadows_on _ _ _ _ _ Old _ _ (G B) R a P) as L. rewrite <- A,Zr in L. rewrite Zr.
   destruct P as [X [Y _]]. change (64 <= a) in X. change (a+8 <= 80) in Y. change (m_aux u a = CNone /\ atomic_address u a = None). destruct (Data a ltac:(lia)) as [_ [-> ->]]. exact L.
 - intros a [X [Y _]]. rewrite Zr. destruct Cases as [->| ->]; cbn [slot addr dead live r_end] in X,Y; [exact (proj2 (proj2 (Init T a ltac:(lia))))|lia].
 - reflexivity.
 - destruct Cases as [->| ->]; reflexivity.
Qed.

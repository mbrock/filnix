(** The example has one global object. Its header and payload stay
    in place while the helpers change the lock and the cache. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample FunctionImage ImageViews ViewFiles ViewReady ViewCold.
From Backend Require LocatedMemory Amd64GetterCold.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition pair := Cache 16 64.
Definition held := Generation [pair] [pair].
Definition generation : generations := fun m thread => if thread =? 128 then lock m thread else held.
Definition history v m :=
  (forall x, 0 <= x < 80 -> mapped v x = true) /\
  (forall x, 48 <= x < 64 -> bytes v x = bytes cold x) /\
  m_regions m = [obj] /\ m_aux m = m_aux memory /\ atomic_address m = atomic_address memory /\
  LocatedMemory.canonical_memory m /\ forall x, 64 <= x < 80 -> bytes v x = m_bytes m x.
Definition high s := 80 <= limit s - stack_slack /\ tls s = 128 /\ 80 <= stack s.
Definition high_frame D := forall x, private D x -> 80 <= x.
Definition permit name v := (name = Amd64GetterCold.begin_name /\ accessible S64 16 v = true /\ accessible S64 24 v = true) \/
  (name = Amd64GetterCold.end_name /\ reg64_at v RDI = 128 /\ 80 <= stack v /\ bytes v 40 = 1 /\ cache_pair v pair 0).
(** The adapter receives a pointer to its function object. Its file and
    the provider protect the header even while the lock is held. *)
Definition represented (packet : bool) v m := if packet then history v m /\ function_header v 40976 else history v m.
Definition lower (packet : bool) n := if packet && name_eqb n (TAtom "address") then Some 40976 else None.
Definition base packet := World permit (fun c _ _ => high (call_machine c)) (represented packet) generation
  (getter_pair model) table [] 2064 (lower packet) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0).
Definition layout_for packet imports := Views (base packet) (fun _ => permit) (fun _ c _ _ => high (call_machine c))
  (rows_of V) imports (origins_of V) (same_rows V) (same_origins V).
Definition settings packet := layout_for packet (imports_of V).
Definition world_for packet imports i D := active_world (layout_for packet imports) i D.
Definition configured packet i D := active_world (settings packet) i D.
Definition views2 := settings false.
Definition W := configured false.
Lemma underlying packet v m : represented packet v m -> history v m.
Proof. destruct packet; [apply proj1|auto]. Qed.
Lemma pin packet n b : lower packet n = Some b -> packet = true /\ n = TAtom "address" /\ b = 40976.
Proof.
  unfold lower. destruct (_ && _) eqn:E; [|discriminate]. apply andb_true_iff in E as [P N].
  apply term_eqb_eq in N. intros [= <-]. auto.
Qed.
Lemma low_map v m : history v m -> forall a, 0 <= a <= 72 -> accessible S64 a v = true.
Proof. intros [M _] a R. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. apply M. lia. Qed.
Lemma header v m : history v m -> header_at (set_reg S64 RCX 64 v) 64 obj false /\ arrays_of v (global_id 64) = 0.
Proof.
  intros H. pose proof (low_map _ _ H) as Read. destruct H as [Map [Same _]].
  assert (E : forall a, 48 <= a <= 56 -> read_at S64 (bytes v) a = read_at S64 (bytes cold) a).
  { intros a R. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia. }
  assert (F : read_at S8 (bytes v) (64-2) = read_at S8 (bytes cold) (64-2)).
  { apply read_at_agree. intros i I. change (0 <= i < 1) in I. apply Same. lia. }
  split.
  - constructor; cbn [set_reg bytes mapped]; try reflexivity; try discriminate; try (apply Read; lia).
    + vm_compute. easy.
    + rewrite E by lia. reflexivity.
    + apply all_mapped_spec. intros i I. change (0 <= i < 1) in I. apply Map. lia.
    + rewrite F. reflexivity.
    + rewrite F. reflexivity.
    + rewrite E by lia. reflexivity.
  - unfold arrays_of,aux_address. rewrite E by (change (48 <= 64-8 <= 56); lia). reflexivity.
Qed.

Definition describes (K : SelectFootprint.tracked) (ro : oid -> bool) (arr : oid -> Z) :=
  K (global_id 64) -> ro (global_id 64) = false /\ arr (global_id 64) = 0.
Lemma shape v m K ro arr : history v m -> heap_on K m ro arr v -> describes K ro arr.
Proof.
  intros H Heap Keep. destruct (header _ _ H) as [Head Zero]. destruct H as (_ & _ & R & _).
  assert (Found : object_region (global_id 64) (m_regions m) = Some obj) by (rewrite R; reflexivity).
  split.
  - rewrite <- (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Keep Found)). exact (readonly_flag _ _ _ _ Head).
  - rewrite <- (proj2 (array_on _ _ _ _ _ Heap _ _ Keep Found)). exact Zero.
Qed.
Definition no_handles K := forall k i, ~ handles K k i.
Lemma single v m K ro arr : history v m -> describes K ro arr -> no_handles K -> heap_on K m ro arr v.
Proof.
  intros H S NoneIssued. destruct (header _ _ H) as [Head Zero]. pose proof (low_map _ _ H) as Read.
  destruct H as (Map & _ & R & Aux & Atomic & Bound & Data).
  assert (Only : forall b r, object_region b (m_regions m) = Some r -> b = global_id 64 /\ r = obj)
    by (rewrite R; apply only_object).
  constructor; try (intros b r Keep Found; destruct (Only _ _ Found) as [-> ->]; destruct (S Keep) as [Flag Null]).
  - now rewrite Flag.
  - intros b r d t _ _ A B. destruct (Only _ _ A) as [-> _],(Only _ _ B) as [-> _]. contradiction.
  - intros x Range. split; [now apply Data|apply Bound].
  - intros x Range. apply Map. change (64 <= x < 80) in Range. lia.
  - split; [apply Read; change (0 <= 64-8 <= 72); lia|now rewrite Null].
  - intros x [Bad _]. contradiction.
  - intros a _. rewrite Null. change (m_aux m a = CNone /\ atomic_address m a = None). rewrite Aux,Atomic. easy.
  - reflexivity.
  - intros b a q Keep (r & Found & _ & Bad & _). destruct (Only _ _ Found) as [-> _]. exact (False_rect _ (Bad (proj2 (S Keep)))).
  - intros k i Held. contradiction (NoneIssued k i Held).
  - intros k i h j Held. contradiction (NoneIssued k i Held).
  - intros x (k & i & Held & _). contradiction (NoneIssued k i Held).
Qed.

Lemma move v t m : history v m -> (forall x, 0 <= x < 80 -> mapped t x = mapped v x) ->
  (forall x, 48 <= x < 80 -> bytes t x = bytes v x) -> history t m.
Proof.
  intros (Map & Head & R & Aux & Atomic & Bound & Data) M E.
  split; [intros x A; rewrite M,Map by lia; reflexivity|].
  split; [intros x A; rewrite E,Head by lia; reflexivity|].
  split; [exact R|]. split; [exact Aux|]. split; [exact Atomic|]. split; [exact Bound|].
  intros x A. rewrite E,Data by lia. reflexivity.
Qed.
Lemma clear s x : high s -> 0 <= x < 80 -> ~ reserved s x.
Proof. unfold high,reserved,cc,cc_at. lia. Qed.
Lemma stable s v t m : high s -> history v m -> private_change s v t -> history t m /\ generation (bytes t) (tls s) = generation (bytes v) (tls s).
Proof.
  intros H Hist Change. assert (Low : forall x, 0 <= x < 80 -> bytes t x = bytes v x /\ mapped t x = mapped v x).
  { intros x R. apply Change. unfold high in H. unfold cc,cc_at. lia. }
  split; [apply (move _ _ _ Hist); intros x R; apply Low; lia|].
  unfold generation,lock. now rewrite (proj1 (Low 40 ltac:(lia))).
Qed.
Lemma local_heap s v m K ro arr : high s -> history v m -> describes K ro arr -> no_handles K -> private_heap s K m ro arr v.
Proof. intros H Hist S NoneIssued t _ Change. exact (single _ _ _ _ _ (proj1 (stable _ _ _ _ H Hist Change)) S NoneIssued). Qed.
Lemma no_shadow v m K ro arr : history v m -> describes K ro arr -> forall lw cap, ~ shadow_ref K m arr v lw cap.
Proof.
  intros (_ & _ & R & _) S lw cap (b & r & a & Keep & Found & _ & Bad & _).
  rewrite R in Found. destruct (only_object _ _ Found) as [-> _]. exact (Bad (proj2 (S Keep))).
Qed.
Lemma rules w s v m K ro arr : history v m -> describes K ro arr -> no_handles K -> shadow_rules w s K m arr v.
Proof.
  intros H S NoneIssued. split; [intros lw b flag|split; [intros lw name|split; [intros lw name|]]].
  1,2,3: intro Ref; contradiction (no_shadow _ _ _ _ _ H S _ _ Ref).
  split; [intros k i Held|intros x (k & i & Held & _)]; contradiction (NoneIssued k i Held).
Qed.
Lemma away D v m K ro arr : high_frame D -> history v m -> describes K ro arr -> no_handles K -> separated D K m arr v.
Proof.
  intros H (_ & _ & R & _) S NoneIssued x Priv. split; [intros (k & i & Held & _); contradiction (NoneIssued k i Held)|].
  intros b r Keep Found. rewrite R in Found.
  destruct (only_object _ _ Found) as [-> ->]. destruct (S Keep) as [_ Null].
  split; [right; exact (H x Priv)|]. split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction.
Qed.
Lemma metadata_high packet i D x : metadata (configured packet i D) x -> 896 <= x < 98304.
Proof.
  intros [Free|[(o & info & (key' & E) & Range)|[(n & d & Row & [Range|[[entry Bad] _]])|(? & Bad & _)]]];
    [change (2048 <= x < 2064) in Free; lia| |destruct (pin packet n d Row) as [_ [_ ->]]; lia|discriminate|contradiction].
  both i; destruct E as [E|[E|[E|[E|[]]]]]; injection E as A B C; subst; unfold sample_address in *; lia.
Qed.
Lemma apart_by packet imports i D s v m K ro arr : high s -> history v m -> describes K ro arr -> protected_apart (world_for packet imports i D) s K m arr v.
Proof.
  intros High (_ & _ & R & _) S x Word b r Keep Found. rewrite R in Found.
  destruct (only_object _ _ Found) as [-> ->]. destruct (S Keep) as [_ Null].
  split; [change (x < 48 \/ 80 <= x)|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
  destruct Word as [Range|Meta|Frame|n g flag Entry Range|g Pending Range|u b r a lw Change Keep' F P NZ].
  - destruct High. unfold reserved,cc,cc_at in Range. lia.
  - pose proof (metadata_high packet i D x Meta). lia.
  - destruct Frame as (p & o & _ & HighP & Range). destruct High as [_ [_ H]].
    destruct Range as [[Range|(j & [Lo _] & Range)]|(q & Aux & Range)]; try lia.
    pose proof (storage_floor s (stack s+8) p o q 80 ltac:(lia) ltac:(lia) Aux). lia.
  - change (data_cache (w i) n = Some (g,flag)) in Entry. rows_cases i Entry; cbn [address] in Range; lia.
  - change (In g (pending (generation (bytes v) (tls s)))) in Pending. unfold generation,lock in Pending.
    repeat match type of Pending with context [if ?b then _ else _] => destruct b end;
      try contradiction; destruct Pending as [<-|[]]; change (16 <= x < 16+16) in Range; lia.
  - rewrite R in F. destruct (only_object _ _ F) as [-> _]. contradiction.
Qed.
Definition apart := apart_by false (imports_of V).

(** A helper can change bytes without disturbing the heap that the
    caller keeps. We identify the headers and payloads it must preserve
    and separate them from the caller’s private stack. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample ImageViews ViewCold LockHeap LockPublish.
From Backend Require Import JointFiles JointWorld JointBase.
Import ListNotations PublishedData.
Local Open Scope Z_scope.
Definition W D := active_world V root D.
Definition shape m (K:tracked) (ro:oid -> bool) (arr:oid -> Z) := forall b r, K b -> object_region b (m_regions m) = Some r ->
  arr b = 0 /\ ((b = global_id 64 /\ r = obj /\ ro b = false) \/ (b = sid /\ r = snap /\ ro b = true)).
Definition small v := (forall x, 0 <= x < 80 -> mapped v x = true) /\ (forall x, 48 <= x < 64 -> bytes v x = bytes cold x).
Lemma header v : small v -> header_at (set_reg S64 RCX 64 v) 64 obj false /\ arrays_of v (global_id 64) = 0.
Proof.
  intros [Map Same]. assert (Read : forall a, 0 <= a <= 72 -> accessible S64 a v = true).
  { intros a R. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. apply Map. lia. }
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
Lemma packet_head v : (forall x, area x -> mapped v x = true) -> stamped v ->
  header_at (set_reg S64 RCX 81920 v) 81920 snap true /\ arrays_of v sid = 0.
Proof.
  intros Map Same. assert (Read : forall a, 81904 <= a <= 81912 -> accessible S64 a v = true).
  { intros a R. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. apply Map. right. lia. }
  assert (E : forall a, 81904 <= a <= 81912 -> read_at S64 (bytes v) a = read_at S64 stamp a).
  { intros a R. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia. }
  assert (F : read_at S8 (bytes v) (81920-2) = read_at S8 stamp (81920-2)).
  { apply read_at_agree. intros i I. change (0 <= i < 1) in I. apply Same. lia. }
  split.
  - constructor; cbn [set_reg bytes mapped]; try reflexivity; try discriminate; try (apply Read; lia).
    + vm_compute. easy.
    + rewrite E by lia. reflexivity.
    + apply all_mapped_spec. intros i I. change (0 <= i < 1) in I. apply Map. right. lia.
    + rewrite F. reflexivity.
    + rewrite F. reflexivity.
    + rewrite E by lia. reflexivity.
  - unfold arrays_of,aux_address. rewrite E by (change (81904 <= 81920-8 <= 81912); lia). reflexivity.
Qed.
Lemma present v m : history v m -> object_region sid (m_regions m) = Some snap -> stamped v.
Proof. intros H A. destruct (regions _ _ H _ _ A) as [Bad|[Bad|X]]; [discriminate|change (2^47 <= 81920) in Bad; lia|tauto]. Qed.
Lemma form v m K ro arr : history v m -> heap_on K m ro arr v -> shape m K ro arr.
Proof.
  intros H Heap b r B R. destruct (retained _ _ _ _ _ _ _ H Heap B R) as [Z0 Cases]. split; [exact Z0|].
  destruct Cases as [[-> ->]|[-> ->]]; [left|right]; split; [reflexivity| |reflexivity|]; split; try reflexivity;
    rewrite <- (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ B R)).
  - exact (readonly_flag _ _ _ _ (proj1 (header v (conj (fun x X => low _ _ H x (or_introl X)) (head_bytes _ _ H))))).
  - exact (readonly_flag _ _ _ _ (proj1 (packet_head v (low _ _ H) (present _ _ H R)))).
Qed.
Lemma single v m K ro arr t : history v m -> shape m K ro arr -> no_handles K ->
  mapped t = mapped v -> (forall x, area x -> bytes t x = bytes v x) -> heap_on K m ro arr t.
Proof.
  intros H S NoneIssued M E. assert (Map : forall x, area x -> mapped t x = true) by (intros; rewrite M; now apply (low _ _ H)).
  assert (Sm : small t) by (split; [intros; apply Map; now left|intros; rewrite E by (left; lia); now apply (head_bytes _ _ H)]).
  destruct (header t Sm) as [Head Zero].
  assert (Pack : object_region sid (m_regions m) = Some snap -> stamped t) by (intros A x X; rewrite E by (right; lia); now apply (present _ _ H A)).
  assert (Payload : forall b r, K b -> object_region b (m_regions m) = Some r -> forall x, Values.addr b <= x < r_end r -> data x).
  { intros b r B R x X. destruct (S _ _ B R) as [_ [[-> [-> _]]|[-> [-> _]]]]; [now left|now right]. }
  constructor; try (intros b r B R; destruct (S b r B R) as [Null Cases]).
  - destruct Cases as [(-> & -> & ->)|(-> & -> & ->)]; [exact Head|exact (proj1 (packet_head t Map (Pack R)))].
  - intros b r d t' B D A C Ne. destruct (S _ _ B A) as [_ [(-> & -> & _)|(-> & -> & _)]],(S _ _ D C) as [_ [(-> & -> & _)|(-> & -> & _)]]; try contradiction; [left|right]; vm_compute; easy.
  - intros x Range. pose proof (Payload _ _ B R x Range) as X. rewrite E by (unfold data in X; unfold area; lia). destruct (payload _ _ H x X) as (Y & Z0 & _). auto.
  - intros x Range. apply Map. specialize (Payload _ _ B R x Range). unfold data in Payload. unfold area. lia.
  - rewrite Null. destruct Cases as [(-> & -> & _)|(-> & -> & _)]; [exact (conj (aux_mapped _ _ _ _ Head) Zero)|destruct (packet_head t Map (Pack R)) as [P Z0]; exact (conj (aux_mapped _ _ _ _ P) Z0)].
  - intros x [Bad _]. contradiction.
  - intros a Range. rewrite Null. change (m_aux m a = CNone /\ atomic_address m a = None).
    unfold Amd64Published.pointer_position in Range. exact (proj2 (proj2 (payload _ _ H a (Payload _ _ B R a ltac:(lia))))).
  - destruct Cases as [(-> & -> & _)|(-> & -> & _)]; reflexivity.
  - intros b a q B (r & R & _ & Bad & _). destruct (S _ _ B R) as [E0 _]. contradiction.
  - intros k i Held. contradiction (NoneIssued k i Held).
  - intros k i h j Held. contradiction (NoneIssued k i Held).
  - intros x (k & i & Held & _). contradiction (NoneIssued k i Held).
Qed.
Lemma local_heap s v m K ro arr : high s -> history v m -> shape m K ro arr -> no_handles K -> private_heap s K m ro arr v.
Proof.
  intros Hi H S NoneIssued t M Change. apply (single _ _ _ _ _ _ H S NoneIssued); [now rewrite M|].
  intros x X. apply Change. unfold high in Hi. unfold area in X. unfold cc,cc_at. lia.
Qed.
Lemma rules w s v m K ro arr : shape m K ro arr -> no_handles K -> shadow_rules w s K m arr v.
Proof.
  intros S NoneIssued. split; [intros lw b flag|split; [intros lw name|split; [intros lw b|]]].
  1,2,3: intros (d & r & p & B & R & _ & Bad & _); destruct (S _ _ B R) as [E _]; contradiction.
  split; [intros k i Held|intros x (k & i & Held & _)]; contradiction (NoneIssued k i Held).
Qed.
Lemma away D v m K ro arr : high_frame D -> shape m K ro arr -> no_handles K -> separated D K m arr v.
Proof.
  intros H S NoneIssued x Priv. split; [intros (k & i & Held & _); contradiction (NoneIssued k i Held)|].
  intros b r B R. destruct (S _ _ B R) as [Null Cases].
  split; [right; specialize (H x Priv); destruct Cases as [(-> & -> & _)|(-> & -> & _)]; [change (80 <= x)|change (81936 <= x)]; lia|]. split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction.
Qed.
Lemma meta D x : metadata (W D) x -> 1024 <= x < 81904.
Proof.
  intros [Free|[(o & info & (k & E) & Range)|[(n & b & Row & R)|(b & Bad & _)]]]; [change (2048 <= x < 2064) in Free; lia| | |contradiction].
  - change (In (k,o,info) origins) in E. repeat destruct E as [E|E]; try contradiction; injection E as A B C; subst; lia.
  - change (JointFiles.lower n = Some b) in Row. unfold JointFiles.lower in Row. unfold function_bytes in R.
    repeat match type of Row with context [if ?k then _ else _] => destruct k end; try discriminate; injection Row as <-; lia.
Qed.
Lemma apart D s v m K ro arr : high s -> shape m K ro arr -> protected_apart (W D) s K m arr v.
Proof.
  intros High S x Word b r B R. destruct (S _ _ B R) as [Null Cases].
  split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
  enough (X : x < 48 \/ 80 <= x < 81904 \/ 81936 <= x) by (destruct Cases as [(-> & -> & _)|(-> & -> & _)]; [change (x < 48 \/ 80 <= x)|change (x < 81904 \/ 81936 <= x)]; lia).
  destruct Word as [Range|Meta|Frame|n g flag Entry Range|g Pending Range|u d z a lw Change Keep' F P NZ].
  - destruct High. unfold reserved,cc,cc_at in Range. lia.
  - pose proof (meta _ _ Meta). lia.
  - destruct Frame as (p & o & _ & HighP & Range). destruct High as [_ [_ H]].
    destruct Range as [[Range|(j & [Lo _] & Range)]|(q & Aux & Range)]; try lia.
    pose proof (storage_floor s (stack s+8) p o q 81936 ltac:(lia) ltac:(lia) Aux). lia.
  - destruct (published_entry _ _ _ Entry) as (_ & -> & _). cbn [address] in Range. lia.
  - change (In g (pending (generation (bytes v) (tls s)))) in Pending. unfold generation,lock in Pending.
    repeat match type of Pending with context [if ?b then _ else _] => destruct b end;
      try contradiction; destruct Pending as [<-|[]]; change (16 <= x < 16+16) in Range; lia.
  - destruct (S _ _ Keep' F) as [E _]. contradiction.
Qed.

(** Each function object supplies the addresses and signature that its
    callers inspect. The runtime must return the same object whenever a
    [[getter]] looks up an imported name. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  ImageViews Amd64AuditTransfer Amd64AuditRegisters.
From Backend Require ImageEnvironment ImageGraft SelectPublication SelectStoreHeap.
From Backend Require Import ErrFiles.
Import ListNotations.
Definition W D := active_world V root D.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma one m v b r : history v m -> object_region b (m_regions m) = Some r ->
  (b = global_id 64 /\ r = PublishedData.obj) \/ (b = slot /\ (r = live \/ r = dead)).
Proof.
  intros [[[ [E _]|[[E _]|[E _]]] _] _]; rewrite E; [intro R; left; now apply SelectPublication.only| |].
  all: cbn [object_region live dead r_id];
    destruct (oid_eqb slot b) eqn:B; intro R; [apply oid_eqb_eq in B; injection R as <-; auto|left; now apply SelectPublication.only].
Qed.
Lemma range m v b r : history v m -> object_region b (m_regions m) = Some r ->
  64 <= addr b /\ Z.max (addr b) (r_end r) <= 128 /\ (r_end r <= 80 \/ 112 <= addr b).
Proof. intros H A. destruct (one _ _ _ _ H A) as [[-> ->]|[-> [->| ->]]]; vm_compute; intuition discriminate. Qed.
Lemma phase_move m v t u : phase v m -> m_regions u = m_regions m ->
  (forall x, 96 <= x < 112 -> bytes t x = bytes v x) -> mapped t = mapped v -> phase t u.
Proof.
  intros (Rows & Map & Mark) Eq Keep M. unfold phase. rewrite Eq,(Keep 96 ltac:(lia)),M.
  split; [exact Rows|]. split; [exact Map|]. intros x X. rewrite Keep by lia. auto.
Qed.
Lemma slot_read v m z a : history v m -> 96 <= a -> a + Z.of_nat (size_bytes z) <= 112 ->
  read_at z (bytes v) a = read_at z (mark (bytes v 96)) a.
Proof. intros [[_ [_ Mark]] _] L U. apply read_at_agree. intros; apply Mark; lia. Qed.
Lemma plain m v K ro arr : history v m -> heap_on K m ro arr v ->
  forall b r, K b -> object_region b (m_regions m) = Some r -> arr b = 0.
Proof.
  intros H Heap b r B R. rewrite <- (proj2 (array_on _ _ _ _ _ Heap b r B R)).
  destruct (one _ _ _ _ H R) as [[-> ->]|[-> _]].
  - change (aux_address (bytes v) 64 = aux_address (bytes s) 64).
    unfold aux_address. f_equal. apply read_at_agree. intros j J. cbn in J. apply (proj1 (proj2 H)). unfold fixed. lia.
  - unfold aux_address. rewrite (slot_read _ _ S64 (addr slot-8) H ltac:(vm_compute;easy) ltac:(vm_compute;easy)).
    destruct (proj1 (proj1 H)) as [[_ ->]|[[_ ->]|[_ ->]]]; reflexivity.
Qed.
Lemma no_shadow m v K ro arr w base t : history v m -> heap_on K m ro arr v ->
  authorized ErrFiles.world K -> shadow_rules w base K m arr t.
Proof.
  intros H Heap Auth. split; [|split; [|split]].
  4: { split; [intros k i Held|intros x (k & i & Held & _)]; contradiction (Auth k i Held). }
  1: intros lw b flag.
  2,3: intros lw n.
  all: intros (d & r & a & B & R & _ & NZ & _);
    exact (False_rect _ (NZ (plain _ _ _ _ _ H Heap d r B R))).
Qed.
Lemma apart_move m v K ro arr w base t : history v m -> heap_on K m ro arr v ->
  lock_state w (bytes t) (tls base) = lock_state w (bytes v) (tls base) ->
  protected_apart w base K m arr v -> protected_apart w base K m arr t.
Proof.
  intros H Heap L Apart x X b r B R. pose proof (plain _ _ _ _ _ H Heap) as Zero.
  assert (P : protected_word w base K m arr v x).
  { destruct X as [A|A|A|n g f C A|g G A|u d o a lw C D F P NZ].
    - now constructor 1.
    - now constructor 2.
    - now constructor 3.
    - econstructor 4; eassumption.
    - rewrite L in G. econstructor 5; eassumption.
    - contradiction (NZ (Zero d o D F)). }
  destruct (Apart x P b r B R) as (I & J & _). split; [exact I|]. split; [exact J|].
  intros a q (o & F & _ & NZ & _). contradiction (NZ (Zero b o B F)).
Qed.
Lemma warm v m : history v m -> published v (Cache 16 64).
Proof.
  intros [_ [H _]]. unfold published,cache_pair. cbn [address payload_base].
  assert (W : forall a, 16 <= a <= 24 -> accessible S64 a v = true /\ word_at v a = word_at s a).
  { intros a Range. split; [apply all_mapped_spec|apply read_at_agree]; intros j J; cbn in J; apply H; unfold fixed; lia. }
  destruct (W 16 ltac:(lia)) as [A B],(W 24 ltac:(lia)) as [C E]. exact (conj A (conj C (conj B E))).
Qed.
Lemma move m v t K ro arr : history v m -> heap_on K m ro arr v -> authorized ErrFiles.world K -> mapped t = mapped v ->
  (forall x, 48 <= x < 128 -> bytes t x = bytes v x) -> heap_on K m ro arr t.
Proof.
  intros H Heap Auth Map Keep. pose proof (plain _ _ _ _ _ H Heap) as Zero. constructor.
  - intros b r B R. eapply SelectStoreHeap.header_same; [exact Map| |exact (headers_on _ _ _ _ _ Heap b r B R)].
    pose proof (range _ _ _ _ H R). intros x X. apply Keep; lia.
  - exact (disjoint_on _ _ _ _ _ Heap).
  - intros b r B R x X. pose proof (range _ _ _ _ H R).
    rewrite Keep by lia. exact (payload_on _ _ _ _ _ Heap _ _ B R x X).
  - rewrite Map. exact (mapped_on _ _ _ _ _ Heap).
  - intros b r B R. destruct (array_on _ _ _ _ _ Heap b r B R) as [A E].
    split; [unfold accessible; now rewrite Map|]. rewrite <- E. unfold aux_address. f_equal.
    pose proof (range _ _ _ _ H R). apply read_at_agree. intros j J. cbn in J. apply Keep. lia.
  - exact (space_on _ _ _ _ _ Heap).
  - intros b r B R a P. pose proof (shadows_on _ _ _ _ _ Heap b r B R a P) as X. rewrite (Zero b r B R) in X |- *. exact X.
  - exact (ends_aligned _ _ _ _ _ Heap).
  - intros b a q B (r & R & _ & NZ & _). contradiction (NZ (Zero b r B R)).
  - intros k i Held. contradiction (Auth k i Held).
  - exact (special_unique _ _ _ _ _ Heap).
  - intros x (k & i & Held & _). contradiction (Auth k i Held).
Qed.
Lemma word v m a : history v m -> 1024 <= a <= 81904-8 -> accessible S64 a v = true /\ word_at v a = word_at s a.
Proof.
  intros [_ [H _]] R. split.
  - apply all_mapped_spec. intros k K. change (0 <= k < 8) in K. apply H. unfold fixed. lia.
  - apply read_at_agree. intros k K. change (0 <= k < 8) in K. apply H. unfold fixed. lia.
Qed.
Ltac lower_cases n b Row :=
  change (ErrFiles.lower n = Some b) in Row; unfold ErrFiles.lower in Row;
  repeat match type of Row with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
  match goal with H : name_eqb n _ = true |- _ => apply term_eqb_eq in H; subst n end; injection Row as <-.
Ltac fast_cases n tag entry Row :=
  change (ErrFiles.fast n = Some (tag,entry)) in Row; unfold ErrFiles.fast in Row;
  repeat match type of Row with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
  match goal with H : name_eqb n _ = true |- _ => apply term_eqb_eq in H; subst n end; injection Row as <- <-.
Lemma functions D i : forall n b, function_lower (W D) n = Some b ->
    symbol_address (rt i) (function_object_symbol (name_text n)) = Some (b-16) /\
    forall v m, represents_memory (W D) v m -> function_header v b.
Proof.
  intros n b Row. split; [lower_cases n b Row; reflexivity|]. intros v m H.
  assert (R : 4096 <= b <= 66320) by (lower_cases n b Row; unfold leafbase; lia).
  destruct (word v m (b-16) H ltac:(lia)) as [M E],(word v m (b-8) H ltac:(lia)) as [N F].
  unfold function_header. unfold word_at in E,F. rewrite E,F,M,N. lower_cases n b Row; repeat split; try reflexivity; unfold leafbase; lia.
Qed.
Lemma fast_links D i : forall n tag entry, fast_object (W D) n = Some (tag,entry) -> exists b generic,
    function_lower (W D) n = Some b /\ symbol_address (rt i) (impl_symbol tag (name_text n)) = Some entry /\
    b+24 <= size_modulus S64 /\ forall v m, represents_memory (W D) v m ->
      accessible S64 b v = true /\ word_at v b = entry /\
      accessible S64 (b+16) v = true /\ word_at v (b+16) = tag /\
      accessible S64 (b+8) v = true /\ word_at v (b+8) = generic.
Proof.
  intros n tag entry Row. assert (Obj : exists b, function_lower (W D) n = Some b /\ 4096 <= b <= 66320) by
    (fast_cases n tag entry Row; exists 5120; split; first [reflexivity|lia]).
  destruct Obj as (b & B & R). exists b,(word_at s (b+8)). split; [exact B|]. split; [fast_cases n tag entry Row; reflexivity|].
  split; [change (b+24 <= 2^64); lia|]. intros v m H.
  destruct (word v m b H ltac:(lia)) as [M E],(word v m (b+16) H ltac:(lia)) as [N F].
  rewrite M,E,N,F. split; [reflexivity|]. split; [|split; [reflexivity|split; [|apply (word v m _ H); lia]]];
    fast_cases n tag entry Row; vm_compute in B; injection B as <-; vm_compute; reflexivity.
Qed.
Lemma getters D i n b v m : imported (W D) n = true -> function_lower (W D) n = Some b ->
    represents_memory (W D) v m -> stack v mod 16 = 0 -> 8 <= stack v ->
    accessible S64 (stack v-8) v = true -> exists t,
      call_helper (rt i) (getter_symbol (name_text n)) v = Some t /\ mapped t = mapped v /\
      (forall x, ~ (limit v - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
      kept_regs v t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b.
Proof.
  intros _ B H _ _ _. pose proof (proj2 (functions D i n b B) v m H) as (Range & _ & _ & _ & _ & Tag).
  exists (ImageEnvironment.pair_result b v). split.
  - change (word_at v (b-8) = b+131*2^48) in Tag. lower_cases n b B;
      match goal with Tag : word_at v (?p-8) = _ |- _ =>
      change ((if word_at v (p-8) =? p+131*2^48 then Some (ImageEnvironment.pair_result p v) else None) = Some (ImageEnvironment.pair_result p v)); now rewrite Tag,Z.eqb_refl end.
  - split; [reflexivity|]. split; [reflexivity|]. split; [|apply ImageGraft.pair_regs; lia].
    intros r Not. unfold ImageEnvironment.pair_result. rewrite !get_set_reg_other; try reflexivity; intro E; subst r; apply Not; cbn; auto.
Qed.
Lemma meta D x : metadata (W D) x -> 1024 <= x < 81904.
Proof.
  intros [Free|[(o & info & (k & E) & Range)|[(n & b & Row & R)|(b & Bad & _)]]];
    [change (2048 <= x < 2064) in Free; lia| | |contradiction].
  - change (In (k,o,info) origins) in E. repeat destruct E as [E|E]; try contradiction; injection E as A B C; subst; lia.
  - change (ErrFiles.lower n = Some b) in Row. unfold ErrFiles.lower in Row. unfold function_bytes in R.
    repeat match type of Row with context [if ?k then _ else _] => destruct k end; try discriminate; injection Row as <-; unfold leafbase in R; lia.
Qed.

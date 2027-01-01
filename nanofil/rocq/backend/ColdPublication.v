(** The last initializer publishes the table and makes its pointers
    visible to the collector. The retained heap then accounts for both
    words of every entry and the permissions of the objects they name. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Checks Amd64NativeHeap Amd64Aux Amd64Published Amd64GetterCold
  Located SelectFootprint SelectRuntime SelectRetained SelectGetter SelectHelper
  HeapCheck Frozen EntryHeap FrozenCold.
From Backend Require SelectCold.
Import ListNotations.
Local Open Scope Z_scope.

(** Only the table and its leaves need to agree with the cold IR.
    The program can allocate or change unrelated objects before the call. *)
Definition slot m p off b :=
  (exists obj, object_region (global_id p) (m_regions m) = Some obj /\
    pointer_position p obj (p+off)) /\
  read_at S64 (m_bytes m) (p+off) = b /\ aux_at m (p+off) = Ro (global_id b) /\
  atomic_address m (p+off) = None /\
  exists leaf, object_region (global_id b) (m_regions m) = Some leaf /\
    r_kind leaf = GlobalData /\ r_life leaf = Live.

Definition contents m p resolve its := forall i x, nth_error its i = Some x ->
  slot m p (8*Z.of_nat i) (target resolve x).

Lemma bounds m u b : global_ok m u b = true -> b mod 8 = 0 /\
  exists obj, object_region (global_id b) (m_regions m) = Some obj /\
    r_kind obj = GlobalData /\ r_life obj = Live /\ word_at u (b-16) = r_end obj.
Proof.
  unfold global_ok. rewrite !andb_true_iff,Z.eqb_eq.
  intros [[[[[[_ A] _] _] _] _] R].
  destruct (object_region _ _) as [[id e k life]|]; [|discriminate].
  destruct k,life; try discriminate. rewrite !andb_true_iff,Z.eqb_eq in R.
  split; [exact A|]. eexists. split; [reflexivity|]. cbn. tauto.
Qed.

Lemma cold_contents md resolve table n its p ks m u :
  test_array md resolve table n its p ks m u = true -> fresh m -> contents m p resolve its.
Proof.
  intros Test (_ & _ & Plain) i x Hit.
  destruct (represented _ _ _ _ _ _ _ _ _ _ _ Test Hit) as (_ & Leaf & Value & Cap & _).
  destruct (bounds _ _ _ Leaf) as (_ & leaf & L & Kind & Life & _).
  unfold test_array,cold in Test. cbv zeta in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[_ [[[[[[_ Source] End] _] _] _] _]] _]. apply Z.eqb_eq in End.
  destruct (bounds _ _ _ Source) as (A & obj & F & _ & _ & E).
  split.
  - exists obj. split; [exact F|]. unfold pointer_position.
    assert (i < List.length its)%nat by (apply nth_error_Some; congruence).
    split; [lia|]. split; [lia|]. rewrite Z.add_mod by lia. rewrite A,Z.mul_mod by lia.
    now rewrite Z.mod_same by lia.
  - split; [exact Value|]. split; [exact Cap|]. split; [apply Plain|]. now exists leaf.
Qed.

(** A live read-only [[capability]] cannot use the free singleton.
    Its native lower is the address of the same retained object. *)
Lemma authority K m flags t lw b leaf :
  object_region (global_id b) (m_regions m) = Some leaf -> r_life leaf = Live ->
  lower_on K m flags t lw (Ro (global_id b)) ->
  lw = b /\ K (global_id b) /\ flags (global_id b) = true.
Proof.
  intros Found LiveLeaf [[ [Root [Bad|(i & Eq & Kept)]] | (i & obj & F & Life & _ & Eq & _)] |
    [(n & Bad & _)|[(a & Bad & _)|(k & i & Bad & _)]]]; try discriminate.
  - unfold object_cap in Eq. destruct (flags i) eqn:Flag; [|discriminate].
    injection Eq as E. subst i. split; [|auto].
    inversion Root as [|j r R W C]. unfold object_cap in C.
    destruct (flags j); [|discriminate]. injection C as H. now subst j.
  - unfold object_cap in Eq. destruct (flags i); [|discriminate].
    injection Eq as E. subst i. rewrite Found in F. congruence.
Qed.

Definition warm (K : tracked) (flags : oid -> bool) t p off b :=
  let q := aux_address (bytes t) p in
  word_at t (p+off) = b /\ q <> 0 /\ accessible S64 (q+off) t = true /\
  word_at t (q+off) = b /\ K (global_id b) /\ flags (global_id b) = true /\
  ro t (global_id b) = true.

Theorem warm_slot K m flags arrays t p off b :
  heap_on K m flags arrays t -> K (global_id p) -> slot m p off b ->
  warm K flags t p off b.
Proof.
  intros Heap Held ((obj & F & Pos) & Value & Cap & Plain & leaf & L & Kind & Life).
  unfold warm. cbv zeta. split.
  - rewrite <- Value. apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
    apply (proj1 (payload_on _ _ _ _ _ Heap _ _ Held F (p+off+i)
      ltac:(change (p <= p+off+i < r_end obj); unfold pointer_position in Pos; lia))).
  - pose proof (shadows_on _ _ _ _ _ Heap _ _ Held F _ Pos) as Shadow.
    pose proof (proj2 (array_on _ _ _ _ _ Heap _ _ Held F)) as Array.
    change (aux_address (bytes t) p = arrays (global_id p)) in Array. rewrite Array.
    unfold shadow_on in Shadow. rewrite Cap in Shadow.
    destruct (arrays (global_id p) =? 0) eqn:NZ; [now destruct Shadow as [Bad _]|].
    apply Z.eqb_neq in NZ. cbv zeta in Shadow. change (addr (global_id p)) with p in Shadow.
    replace (p+off-p) with off in Shadow by lia.
    destruct Shadow as (_ & _ & Mapped & Pair & _ & Lower).
    unfold pair_entry in Pair. unfold SelectFootprint.resolved in Lower.
    destruct (_ =? 0); [|destruct Pair as (_ & _ & _ & _ & _ & Bad); congruence].
    destruct (authority _ _ _ _ _ _ _ L Life Lower) as (Word & Keep & Flag).
    pose proof (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Keep L)) as Header.
    change (ro t (global_id b) = flags (global_id b)) in Header.
    unfold word_at. repeat split; congruence.
Qed.

(** The relocation helper may retain new objects before the outermost
    initializer publishes its cache. Both calls preserve the old roots. *)
Theorem publish w md rt c l v y t K flags arrays n g resolve its :
  let u := SelectCold.pass_thread y in
  SelectRuntime.ready w md c -> honest w rt ->
  retained_on w md c l v K flags arrays -> rooted w K v (word_at v (top v+8)) (lc_mem l) ->
  data_cache w n = Some (g,true) -> active (lock_state w (bytes v) (reg64_at v RDI)) = [g] ->
  reg64_at v RBX = reg64_at v RDI ->
  helper_prefix c v -> valid_call w relocator v -> borrows w c relocator v ->
  call_helper rt relocator v = Some y ->
  helper_prefix c u -> valid_call w end_name u -> borrows w c end_name u ->
  call_helper rt end_name u = Some t -> stack_word u 0 None (top u+8) ->
  contents (lc_mem l) (payload_base g) resolve its ->
  published t g /\ exists K' flags' arrays',
    SelectGetter.growth (lc_mem l) K K' flags flags' /\
    retained_on w md c l t K' flags' arrays' /\ K' (global_id (payload_base g)) /\
    forall i x, nth_error its i = Some x -> let b := target resolve x in
      warm K' flags' t (payload_base g) (8*Z.of_nat i) b /\
      forall origin, traced w K' t origin (lc_mem l) (global_id b).
Proof.
  intros u Ready Honest Before Roots Cache Owner Saved Prefix Valid Loan Call
    Prefix' Valid' Loan' Call' Word Slots.
  destruct (relocation_return _ _ _ _ _ _ _ _ _ _ Ready Prefix Honest Valid Loan Call Before Roots)
    as (Conv & _ & Active & J & f & a & First & Mid).
  assert (Thread : reg64_at u RDI = reg64_at v RDI).
  { unfold u. rewrite SelectCold.restore_thread, <- Saved.
    apply (registers_kept _ _ _ _ (proj1 Conv)). simpl. intuition discriminate. }
  assert (Held : active (lock_state w (bytes u) (reg64_at u RDI)) = [g]).
  { rewrite Thread. exact (eq_trans Active Owner). }
  assert (State : retained_on w md c l u J f a).
  { eapply retained_change; [exact Ready|exact Mid|reflexivity|]. intros x _. split; reflexivity. }
  destruct (end_return _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Prefix' Honest Valid' Loan' Call' State Cache Held Word)
    as (_ & _ & _ & Hit & K' & flags' & arrays' & Last & After & Keep & _).
  split; [exact Hit|]. exists K',flags',arrays'. split.
  - destruct First as (Old & Handles & Freed1 & Stack1), Last as (New & More & Freed2 & Stack2).
    split.
    + intros b B. destruct (Old b B) as [M E]. rewrite <- E. exact (New b M).
    + split; [auto|]. split.
      * intros b obj F Life. now rewrite (Freed2 b obj F Life),(Freed1 b obj F Life).
      * intros b obj B F Kind. eapply Stack1; [eapply Stack2| |]; eassumption.
  - split; [exact After|]. split; [exact Keep|]. intros i x At b.
    specialize (Slots i x At). split.
    + exact (warm_slot _ _ _ _ _ _ _ _ (SelectRetained.retained_heap _ _ _ _ _ _ _ _ After) Keep Slots).
    + destruct Slots as ((obj & F & Pos) & _ & Cap & _ & leaf & L & _ & Life).
      intro origin. eapply through_shadow; [eapply registered; [exact Cache|exact Hit]|exact Keep|
        exact F|exact Pos|right; exact Cap|exact L|exact Life].
Qed.

(** A missing auxiliary word or a writable leaf contradicts the warm
    representation even when the payload contains the right address. *)
Theorem incompatible (K : tracked) m flags arrays t p off b :
  slot m p off b -> K (global_id p) ->
  (accessible S64 (aux_address (bytes t) p+off) t = false \/ ro t (global_id b) = false) ->
  ~ heap_on K m flags arrays t.
Proof.
  intros Slot Held Bad Heap. destruct (warm_slot _ _ _ _ _ _ _ _ Heap Held Slot)
    as (_ & _ & Map & _ & _ & _ & Flag). destruct Bad; congruence.
Qed.

(** The caller already holds a neighbor when it publishes the table.
    We change one physical word at a time and keep the same IR memory. *)
Example controls :
  let data := [(4096,4112,19*2^48+12288,repeat 0 16,[0;0]);
               (8192,8200,3*2^48,repeat 0 8,[]);
               (9216,9224,3*2^48,repeat 0 8,[]);
               (16384,16392,3*2^48,repeat 0 8,[])] in
  let roots := [(0,"neighbor"%string,0,16384,[16384;16384])] in
  let ws := [8192;9216] in let s := storage data [] [] in
  let m := logical data [] s (Some (4096,ws)) in
  let old := retained data [] roots [] in
  let next := retained (map (replace_shadow 4096 ws) data) []
    ((0,"table"%string,0,4096,[4096;4096])::roots) [] in
  let t := words 12288 ws (words 4096 ws s) in
  fst old = [global_id 16384] /\ fst next = map global_id [4096;8192;9216;16384] /\
  heap_ok old m (machine_of s) = true /\ heap_ok next m (machine_of t) = true /\
  heap_ok next m (machine_of (M.remove (index 12296) t)) = false /\
  heap_ok next m (machine_of (M.add (index 9208) (2^48) t)) = false.
Proof. vm_compute. repeat split. Qed.

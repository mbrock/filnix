(** A scalar store changes the memory that the runtime sees. It must
    leave both halves of a published cache and every pending cache
    unchanged, as well as the roots of the suspended callers. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64NativeHeap Amd64Published
  Located SelectTerms SelectRep SelectRuntime SelectRetained SelectFootprint SelectScalar SelectStoreHeap SelectFragment.
Import ListNotations.
Local Open Scope Z_scope.

Lemma written_live K m ro arrays v lw cap a z :
  heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  access_res m a cap (Z.of_nat (size_bytes z)) Write 1 = Some ok ->
  exists obj, K lw /\ object_region lw (m_regions m) = Some obj /\ r_life obj = Live /\
    lw <= a /\ a + Z.of_nat (size_bytes z) <= r_end obj.
Proof.
  intros H Root Pass. assert (Pos : 0 < Z.of_nat (size_bytes z)) by (destruct z; cbn; lia).
  destruct (SelectScalar.retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass)
    as (obj & Live & Found & Lo & Hi & _).
  exists obj. split; [exact Live|]. split; [exact Found|]. split; [|now split].
  destruct (r_life obj) eqn:E; [reflexivity|].
  pose proof (Amd64Checks.freed_end _ _ _ _ (headers_on _ _ _ _ _ H _ _ Live Found) E). lia.
Qed.

Theorem retained_write w md c l next v t K ro arrays base obj a z val :
  let s := call_machine c in let m := lc_mem l in
  ready w md c -> retained_on w md c l v K ro arrays -> lowers K m ro (lf_store (lc_frame l)) ->
  (forall lf pd, In (lf,pd) (lc_callers l) -> lowers K m ro (lf_store lf)) ->
  lock_state w (bytes v) (tls s) = released ->
  lc_callers next = lc_callers l -> inherits (lf_store (lc_frame l)) (lf_store (lc_frame next)) ->
  lc_mem next = store_bytes m a (Z.of_nat (size_bytes z)) val ->
  K base -> object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  base <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
  (forall x, bytes t x = write_at z (bytes v) a val x) ->
  resident w md c next t.
Proof.
  intros s m Ready H Roots Parents Free Callers Cells Mem Live Found Alive Lo Hi Map Store.
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  destruct (payload_stable _ _ _ Ready v t m K ro arrays base obj a z val
    (history_at _ _ _ _ _ _ _ _ H) Heap Live Found Alive Lo Hi Map Store) as [Hist Lock].
  fold s in Lock, Apart.
  assert (Same : forall x, protected_word w s K m arrays v x -> bytes t x = bytes v x).
  { intros x Word. rewrite Store. apply write_bytes_outside. specialize (Apart _ Word _ _ Live Found). lia. }
  assert (Carry : forall st, lowers K m ro st -> lowers K (lc_mem next) ro st).
  { rewrite Mem. intros st Old h cap Cell. destruct (Old _ _ Cell) as [Need [lw Root]].
    split; [now destruct cap|]. exists lw. eapply same_region_root with (m:=m); [reflexivity|exact Root]. }
  assert (All : lowers K (lc_mem next) ro (lf_store (lc_frame next))).
  { apply Carry. intros h cap Cell. destruct (Cells _ _ Cell) as [src Old]. exact (Roots _ _ Old). }
  exists K,ro,arrays. split.
  2: { split; [exact All|]. split; [rewrite Callers; intros; apply Carry; eapply Parents; eassumption|exact (eq_trans Lock Free)]. }
  constructor.
  - now rewrite Mem.
  - change (coherent t (lock_state w (bytes t) (tls s))). rewrite Lock.
    destruct (locks_at _ _ _ _ _ _ _ _ H) as (Unique & Active & Empty & Pending).
    split; [exact Unique|]. split; [exact Active|]. split; [exact Empty|].
    apply Forall_forall. intros g Member. apply Forall_forall with (x:=g) in Pending; [|exact Member].
    destruct Pending as [Pair Nonzero]. split; [|exact Nonzero].
    assert (Word : forall x, address g <= x -> x+8 <= address g + 16 -> word_at t x = word_at v x).
    { intros x A B. apply read_at_agree. intros i R. cbn in R. apply Same. eapply protect_pending; [exact Member|lia]. }
    unfold cache_pair,accessible in Pair |- *. now rewrite Map,!Word by lia.
  - change (caches_apart s (lock_state w (bytes t) (tls s))). rewrite Lock. exact (caches_at _ _ _ _ _ _ _ _ H).
  - rewrite Mem. refine (private_payload_update _ _ _ _ _ v t _ _ a z val
      (objects_at _ _ _ _ _ _ _ _ H) Live Found Lo Hi Map Store _ _).
    + intros x R. specialize (Apart x (protect_reserved _ _ _ _ _ _ _ R) _ _ Live Found). lia.
    + intros u Change b other B Region NZ p Pos lw x Range.
      exact (proj1 (shadow_apart _ _ _ _ _ _ _ _ _ _ _ lw _ _ _ Apart Heap Change B Region Pos NZ eq_refl Range Live Found)).
  - rewrite Mem. change (cache_state w K m ro t). apply (cache_unchanged _ _ _ _ v _ (data_at _ _ _ _ _ _ _ _ H)).
    intros n g flag Entry x Range. split; [apply Same; eapply protect_data; eassumption|now rewrite Map].
  - rewrite Mem. eapply protected_store; eassumption.
  - rewrite Mem. eapply shadow_transport; [exact (shadows_at _ _ _ _ _ _ _ _ H)|auto|reflexivity|reflexivity|exact Map|exact Lock|].
    intros d other D F x Inside. rewrite Store. apply write_bytes_outside.
    pose proof (proj1 (space_on _ _ _ _ _ Heap d other D F x Inside base obj Live Found)). lia.
  - eapply keep_metadata; [exact (metadata_at _ _ _ _ _ _ _ _ H)|].
    intros x Meta. split; [apply Same; now apply protect_metadata|now rewrite Map].
Qed.

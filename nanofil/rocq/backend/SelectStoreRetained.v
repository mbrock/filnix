(** A store changes the memory that the runtime sees. It must
    leave both halves of a published cache and every pending cache
    unchanged, as well as the roots of the suspended callers. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64NativeHeap Amd64Published
  Located SelectTerms SelectRep SelectRuntime SelectRetained SelectFootprint SelectScalar SelectStoreHeap SelectFragment
  SelectShadowWrite SelectClearShadow.
Import ListNotations.
Local Open Scope Z_scope.

Lemma written_live K m ro arrays v lw cap a z :
  heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  access_res m a cap (Z.of_nat (size_bytes z)) Write 1 = Some ok ->
  exists i obj, lw = addr i /\ K i /\ object_region i (m_regions m) = Some obj /\ r_life obj = Live /\
    lw <= a /\ a + Z.of_nat (size_bytes z) <= r_end obj.
Proof.
  intros H Root Pass. assert (Pos : 0 < Z.of_nat (size_bytes z)) by (destruct z; cbn; lia).
  destruct (SelectScalar.retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass)
    as (i & obj & -> & Live & Found & Lo & Hi & _).
  exists i,obj. split; [reflexivity|]. split; [exact Live|]. split; [exact Found|]. split; [|now split].
  destruct (r_life obj) eqn:E; [reflexivity|].
  pose proof (Amd64Checks.freed_end _ _ _ _ (headers_on _ _ _ _ _ H _ _ Live Found) E). lia.
Qed.

(** Scalar and pointer stores change different parts of an object.
    Both leave the collector's pending work and the loader's metadata
    intact because those bytes lie outside the object and its shadow. *)
Lemma store_survives w md c l next v t K ro arrays m' :
  let s := call_machine c in let m := lc_mem l in
  ready w md c -> retained_on w md c l v K ro arrays -> lc_mem next = m' -> m_regions m' = m_regions m ->
  mapped t = mapped v -> represents_memory w t m' -> lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) ->
  (forall x, protected_word w s K m arrays v x \/ private (registered_frame w) x -> bytes t x = bytes v x) ->
  private_heap s K m' ro arrays t -> protected_apart w s K m' arrays t -> shadow_rules w s K m' arrays t ->
  retained_on w md c next t K ro arrays /\ lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) /\
  metadata_kept w v t.
Proof.
  intros s m Ready H Mem Regions Map Hist Lock Same Objects Protected Shadows.
  assert (Meta : metadata_kept w v t).
  { intros x M. split; [apply Same; left; now apply protect_metadata|now rewrite Map]. }
  split; [|now split]. constructor.
  - now rewrite Mem.
  - change (coherent t (lock_state w (bytes t) (tls s))). rewrite Lock.
    destruct (locks_at _ _ _ _ _ _ _ _ H) as (Unique & Active & Empty & Pending).
    split; [exact Unique|]. split; [exact Active|]. split; [exact Empty|].
    apply Forall_forall. intros g Member. apply Forall_forall with (x:=g) in Pending; [|exact Member].
    destruct Pending as [Pair Nonzero]. split; [|exact Nonzero].
    assert (Word : forall x, address g <= x -> x+8 <= address g + 16 -> word_at t x = word_at v x).
    { intros x A B. apply read_at_agree. intros i R. cbn in R. apply Same. left. eapply protect_pending; [exact Member|lia]. }
    unfold cache_pair,accessible in Pair |- *. now rewrite Map,!Word by lia.
  - change (caches_apart s (lock_state w (bytes t) (tls s))). rewrite Lock. exact (caches_at _ _ _ _ _ _ _ _ H).
  - now rewrite Mem.
  - rewrite Mem. unfold cache_state. rewrite Regions. apply (cache_unchanged _ _ _ _ v _ (data_at _ _ _ _ _ _ _ _ H)).
    intros n g flag Entry x Range. split; [apply Same; left; eapply protect_data; eassumption|now rewrite Map].
  - now rewrite Mem.
  - now rewrite Mem.
  - eapply keep_metadata; [exact (metadata_at _ _ _ _ _ _ _ _ H)|exact Meta].
  - pose proof (outside_at _ _ _ _ _ _ _ _ H) as Held. rewrite Mem.
    eapply held_change; [exact Ready|exact Held| | | |].
    + intros x X. split; [apply Same; now right|now rewrite Map].
    + intros p o Link. destruct (links_held _ _ _ _ _ _ _ _ Held _ _ Link) as (A & B & Arrays). rewrite <- A,<- B.
      destruct (initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & _ & _ &
        (_ & (k & _ & _ & _ & (_ & Frames & _) & _) & _) & _)] _].
      destruct (Frames _ _ Link) as (_ & _ & _ & _ & _ & High & _).
      split; [|split]. 1,2: apply read_at_agree; intros i I; cbn in I; apply Same; left; apply protect_frame;
        exists p,o; (split; [exact Link|split; [exact High|left; left; lia]]).
      intros q Q. destruct (Arrays _ Q) as [X Y]. split; [rewrite <- X|unfold accessible in *; now rewrite Map].
      apply read_at_agree. intros j J. cbn in J. apply Same. left. apply protect_frame.
      exists p,o. split; [exact Link|]. split; [exact High|]. right. exists q. split; [exact Q|lia].
    + unfold separated. rewrite Regions. exact (space_held _ _ _ _ _ _ _ _ Held).
    + intros lw cap Word. eapply home_change; [exact Word|exact Regions|auto|auto|exact Meta].
Qed.

Theorem retained_write w md c l next v t K ro arrays base obj a z val :
  let s := call_machine c in let m := lc_mem l in
  ready w md c -> retained_on w md c l v K ro arrays ->
  lc_mem next = store_bytes m a (Z.of_nat (size_bytes z)) val ->
  K base -> object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  addr base <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
  (forall x, bytes t x = write_at z (bytes v) a val x) ->
  retained_on w md c next t K ro arrays /\ lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) /\
  metadata_kept w v t.
Proof.
  intros s m Ready H Mem Live Found Alive Lo Hi Map Store.
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  destruct (payload_stable _ _ _ Ready v t m K ro arrays base obj a z val
    (history_at _ _ _ _ _ _ _ _ H) Heap Live Found Alive Lo Hi Map Store) as [Hist Lock].
  fold s in Lock, Apart.
  refine (store_survives _ _ _ _ _ _ _ _ _ _ _ Ready H Mem eq_refl Map Hist Lock _ _ _ _).
  - intros x Word. rewrite Store. apply write_bytes_outside. destruct Word as [Word|X].
    + specialize (Apart _ Word _ _ Live Found). lia.
    + pose proof (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ H) x X _ _ Live Found). lia.
  - refine (private_payload_update _ _ _ _ _ v t _ _ a z val
      (objects_at _ _ _ _ _ _ _ _ H) Live Found Lo Hi Map Store _ _).
    + intros x R. specialize (Apart x (protect_reserved _ _ _ _ _ _ _ R) _ _ Live Found). lia.
    + intros u Change b other B Region NZ p Pos lw x Range.
      exact (proj1 (shadow_apart _ _ _ _ _ _ _ _ _ _ _ lw _ _ _ Apart Heap Change B Region Pos NZ eq_refl Range Live Found)).
  - eapply protected_store; eassumption.
  - eapply shadow_transport; [exact (shadows_at _ _ _ _ _ _ _ _ H)|auto|reflexivity|reflexivity|exact Map|exact Lock|].
    intros d other D F x Inside. rewrite Store. apply write_bytes_outside.
    pose proof (proj1 (space_on _ _ _ _ _ Heap d other D F x Inside base obj Live Found)). lia.
Qed.

Theorem retained_pointer w md c l next v t K ro arrays base obj a addr lw cap :
  let s := call_machine c in let m := lc_mem l in
  ready w md c -> retained_on w md c l v K ro arrays ->
  lc_mem next = store_aux (store_bytes m a 8 addr) a cap -> home_lower w K m ro v lw cap ->
  K base -> object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  pointer_position (Values.addr base) obj a -> arrays base <> 0 -> ro base = false ->
  access_res m a (Obj base) 8 Write 8 = Some ok -> 0 <= addr < 2^64 -> mapped t = mapped v ->
  (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays base + (a-Values.addr base)) lw) a addr x) ->
  retained_on w md c next t K ro arrays /\ lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) /\
  metadata_kept w v t.
Proof.
  intros s m Ready H Mem Source Keep Found Alive Pos NZ RW Pass Range Map Store.
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  destruct (pointer_stable _ _ _ Ready v t m K ro arrays base obj a (mkPtr addr cap) lw
    (history_at _ _ _ _ _ _ _ _ H) Heap Keep Found Alive Pos NZ RW Pass Source Range Map Store) as [Hist Lock].
  refine (store_survives _ _ _ _ _ _ _ _ _ _ _ Ready H Mem eq_refl Map Hist Lock _ _ _ _).
  - intros x Word. destruct Word as [Word|X].
    + destruct (Apart x Word _ _ Keep Found) as [Outside Array].
      apply (outside_pair _ _ _ _ _ _ _ _ Pos NZ Store x); [unfold pointer_position in Pos; lia|exact Array].
    + destruct (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ H) x X _ _ Keep Found) as [Outside Array].
      apply (outside_pair _ _ _ _ _ _ _ _ Pos NZ Store x); [unfold pointer_position in Pos; lia|exact Array].
  - eapply clear_private; try eassumption.
    + intros x X. exact (proj2 (proj2 (proj2 (initial_origins _ _ _ Ready)) x X)).
    + exact (objects_at _ _ _ _ _ _ _ _ H).
  - eapply clear_apart; eassumption.
  - eapply clear_rules; try eassumption. exact (shadows_at _ _ _ _ _ _ _ _ H).
Qed.

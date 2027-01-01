(** A store changes the memory that the runtime sees. It must
    leave both halves of a published cache and every pending cache
    unchanged, as well as the roots of the suspended callers. *)
From Backend Require BufferedAccess BufferedBase BufferedOrigin.

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64NativeHeap Amd64Published
  Located SelectTerms SelectRep SelectRuntime SelectRetained SelectFootprint SelectScalar SelectStoreHeap SelectFragment
  SelectShadowWrite SelectClearShadow.
From Backend Require PacketRoot ColdOrigin.
Import PacketRoot.Generic.
Import ListNotations.
Local Open Scope Z_scope.

Lemma store_survives w md c l next v t K ro arrays m' :
  let s := call_machine c in let m := lc_mem l in
  BufferedAccess.ready w md c -> retained_on w md c l v K ro arrays -> lc_mem next = m' -> m_regions m' = m_regions m ->
  mapped t = mapped v -> represents_memory w t m' -> lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) ->
  (forall x, protected_word w s K m arrays v x \/ private (registered_frame w) x -> bytes t x = bytes v x) ->
  (forall b p q, K b -> box_at m' arrays t b p q -> box_at m arrays v b p q) ->
  private_heap s K m' ro arrays t -> protected_apart w s K m' arrays t -> shadow_rules w s K m' arrays t ->
  retained_on w md c next t K ro arrays /\ lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) /\
  metadata_kept w v t.
Proof.
  intros s m Ready H Mem Regions Map Hist Lock Same Boxes Objects Protected Shadows.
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
    eapply held_change_by; [exact (BufferedAccess.preserve _ _ _ Ready)|exact Held| | | |auto|].
    + intros x X. split; [apply Same; now right|now rewrite Map].
    + intros p o Link. destruct (links_held _ _ _ _ _ _ _ _ Held _ _ Link) as (A & B & Arrays). rewrite <- A,<- B.
      destruct (BufferedAccess.callers _ _ _ Ready) as (K0 & _ & Frames & _).
      destruct (Frames _ _ Link) as (_ & _ & _ & _ & _ & High & _).
      split; [|split]. 1,2: apply read_at_agree; intros i I; cbn in I; apply Same; left; apply protect_frame;
        exists p,o; (split; [exact Link|split; [exact High|left; left; lia]]).
      intros q Q. destruct (Arrays _ Q) as [X Y]. split; [rewrite <- X|unfold accessible in *; now rewrite Map].
      apply read_at_agree. intros j J. cbn in J. apply Same. left. apply protect_frame.
      exists p,o. split; [exact Link|]. split; [exact High|]. right. exists q. split; [exact Q|lia].
    + intros x X. destruct (space_held _ _ _ _ _ _ _ _ Held x X) as [Away Space].
      split; [exact Away|]. intros b obj B F. rewrite Regions in F.
      destruct (Space b obj B F) as (Out & A & Q).
      split; [exact Out|]. split; [exact A|]. intros p q Box. exact (Q p q (Boxes b p q B Box)).
    + intros lw cap Word. eapply home_change; [exact Word|exact Regions|auto|auto|auto|exact Meta].
  - rewrite Mem, Regions. exact (hidden_at _ _ _ _ _ _ _ _ H).
Qed.

(** A scalar write updates the public bytes without changing the
    thread's lock. The original entry supplies this law even if a
    later call converts the arguments in a packet. *)
Definition scalar (w : SelectRuntime.world) (c : function_call) := forall v t m (K : SelectFootprint.tracked) ro arrays b obj a z value,
  represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
  r_life obj = Live -> Values.addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
  (forall x, bytes t x = write_at z (bytes v) a value x) ->
  represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).

Lemma ordinary_scalar w md c : BufferedBase.ready w md c -> scalar w c.
Proof.
  intro Ready. destruct (BufferedBase.cases _ _ _ Ready) as [G|[how fixed]].
  - exact (payload_stable _ _ _ G).
  - exact (BufferedOrigin.scalar _ _ _ (proj1 (proj1 fixed))).
Qed.

Theorem retained_write w md c l next v t K ro arrays base obj a z val :
  let s := call_machine c in let m := lc_mem l in
  BufferedAccess.ready w md c -> scalar w c -> retained_on w md c l v K ro arrays ->
  lc_mem next = store_bytes m a (Z.of_nat (size_bytes z)) val ->
  K base -> object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  addr base <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
  (forall x, bytes t x = write_at z (bytes v) a val x) ->
  retained_on w md c next t K ro arrays /\ lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) /\
  metadata_kept w v t.
Proof.
  intros s m Ready Stable H Mem Live Found Alive Lo Hi Map Store.
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  destruct (Stable v t m K ro arrays base obj a z val
    (history_at _ _ _ _ _ _ _ _ H) Heap Live Found Alive Lo Hi Map Store) as [Hist Lock].
  fold s in Lock, Apart.
  assert (Same : forall d other, K d -> object_region d (m_regions m) = Some other ->
    forall x, shadow_bytes m arrays v d other x -> bytes t x = bytes v x).
  { intros d other D F x Inside. rewrite Store. apply write_bytes_outside.
    destruct Inside as [A|(y & q & Q & Span)].
    - pose proof (space_on _ _ _ _ _ Heap d other D F x A base obj Live Found). lia.
    - pose proof (proj1 (boxes_on _ _ _ _ _ Heap d y q D Q) base obj x Live Found Span). lia. }
  refine (store_survives _ _ _ _ _ _ _ _ _ _ _ Ready H Mem eq_refl Map Hist Lock _ _ _ _ _).
  - intros x Word. rewrite Store. apply write_bytes_outside. destruct Word as [Word|X].
    + specialize (Apart _ Word _ _ Live Found). lia.
    + pose proof (proj2 (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ H) x X) _ _ Live Found). lia.
  - intros b p q B. apply same_box; [reflexivity|]. intros r R x A. apply (Same _ _ B R). now left.
  - refine (private_payload_update _ _ _ _ _ v t _ _ a z val
      (objects_at _ _ _ _ _ _ _ _ H) Live Found Lo Hi Map Store _ _).
    + intros x R. specialize (Apart x (protect_reserved _ _ _ _ _ _ _ R) _ _ Live Found). lia.
    + intros u Change b other B Region NZ p Pos lw x Range.
      exact (proj1 (shadow_apart _ _ _ _ _ _ _ _ _ _ _ lw _ _ _ Apart Heap Change B Region Pos NZ eq_refl Range Live Found)).
  - eapply protected_store; eassumption.
  - eapply shadow_transport; [exact (shadows_at _ _ _ _ _ _ _ _ H)|exact Heap|auto|auto|reflexivity|reflexivity|exact Map|exact Lock|exact Same].
Qed.

Definition pointer (w : SelectRuntime.world) (c : function_call) := forall v t m (K : SelectFootprint.tracked) ro arrays b obj a p lw,
    represents_memory w v m -> heap_on K m ro arrays v -> authorized w K -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> pointer_position (Values.addr b) obj a -> arrays b <> 0 -> ro b = false ->
    access_res m a (Obj b) 8 Write 8 = Some ok -> home_lower w K m ro v lw (ptr_cap p) ->
    0 <= ptr_addr p < 2^64 -> mapped t = mapped v ->
    (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays b + (a-Values.addr b)) lw) a (ptr_addr p) x) ->
    represents_memory w t (store_aux (store_bytes m a 8 (ptr_addr p)) a (ptr_cap p)) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Theorem retained_pointer w md c l next v t K ro arrays base obj a addr lw cap :
  let s := call_machine c in let m := lc_mem l in
  BufferedAccess.ready w md c -> pointer w c -> retained_on w md c l v K ro arrays ->
  lc_mem next = store_aux (store_bytes m a 8 addr) a cap -> home_lower w K m ro v lw cap ->
  K base -> object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  pointer_position (Values.addr base) obj a -> arrays base <> 0 -> ro base = false ->
  access_res m a (Obj base) 8 Write 8 = Some ok -> 0 <= addr < 2^64 -> mapped t = mapped v ->
  (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays base + (a-Values.addr base)) lw) a addr x) ->
  retained_on w md c next t K ro arrays /\ lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s) /\
  metadata_kept w v t.
Proof.
  intros s m Ready Stable H Mem Source Keep Found Alive Pos NZ RW Pass Range Map Store.
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  destruct (Stable v t m K ro arrays base obj a (mkPtr addr cap) lw
    (history_at _ _ _ _ _ _ _ _ H) Heap (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ H))))) Keep Found Alive Pos NZ RW Pass Source Range Map Store) as [Hist Lock].
  destruct (BufferedAccess.limits _ _ _ Ready) as (_ & _ & _ & Origins & _).
  pose proof (clear_private w s K m ro arrays v t base obj a addr lw cap Heap Source Keep Found Pos NZ Store
    (fun x X => proj2 (proj2 (proj2 Origins) x X)) (objects_at _ _ _ _ _ _ _ _ H) Apart Map) as Private.
  refine (store_survives _ _ _ _ _ _ _ _ _ _ _ Ready H Mem eq_refl Map Hist Lock _ _ Private _ _).
  - intros x Word. destruct Word as [Word|X].
    + destruct (Apart x Word _ _ Keep Found) as (Outside & Array & _).
      apply (outside_pair _ _ _ _ _ _ _ _ Pos NZ Store x); [unfold pointer_position in Pos; lia|exact Array].
    + destruct (proj2 (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ H) x X) _ _ Keep Found) as (Outside & Array & _).
      apply (outside_pair _ _ _ _ _ _ _ _ Pos NZ Store x); [unfold pointer_position in Pos; lia|exact Array].
  - destruct (source_word _ _ _ _ _ _ _ _ _ _ _ _ Heap Source Store) as [Wrap Even].
    exact (box_before _ _ _ _ _ _ _ _ _ _ _ Heap Keep Found Pos NZ Store cap Wrap Even).
  - eapply clear_apart; try eassumption. apply Private; [reflexivity|intros; now split].
  - eapply clear_rules; try eassumption. exact (shadows_at _ _ _ _ _ _ _ _ H).
Qed.

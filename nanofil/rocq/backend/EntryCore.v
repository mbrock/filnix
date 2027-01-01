(** A stopped process supplies bytes, not a promise that future calls
    preserve them. We separate the provider's laws from the checks at
    the entry label and the initial heap obligations. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Runtime.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Published SelectRep SelectTerms
  SelectRuntime SelectFootprint SelectCrossEdge.
From Backend Require BufferBody BufferEntry BufferedOrigin FixedActivation SelectRetained PacketRoot DirectInventory.
From Backend Require Export EntryInventory.
From Backend Require Import EntryPacket.
From Backend Require EntryMetadata.
Import ListNotations.
Local Open Scope Z_scope.

(** The runtime must still recognize the heap and find the same lock
    after a store. These obligations depend on the starting machine,
    even when we know nothing about the program it will run. *)
Record provider w initial : Prop := {
  stable : forall s t m, represents_memory w s m -> private_change initial s t ->
    represents_memory w t m /\ lock_state w (bytes t) (tls initial) = lock_state w (bytes s) (tls initial);
  scalar : forall v t m (K : tracked) ro arrays b obj a z value,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> Values.addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
    (forall x, bytes t x = write_at z (bytes v) a value x) ->
    represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
    lock_state w (bytes t) (tls initial) = lock_state w (bytes v) (tls initial);
  pointer : forall v t m (K : tracked) ro arrays b obj a p lw,
    represents_memory w v m -> heap_on K m ro arrays v -> authorized w K -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> pointer_position (Values.addr b) obj a -> arrays b <> 0 -> ro b = false ->
    access_res m a (Obj b) 8 Write 8 = Some ok -> home_lower w K m ro v lw (ptr_cap p) ->
    0 <= ptr_addr p < 2^64 -> mapped t = mapped v ->
    (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays b + (a-Values.addr b)) lw) a (ptr_addr p) x) ->
    represents_memory w t (store_aux (store_bytes m a 8 (ptr_addr p)) a (ptr_cap p)) /\
    lock_state w (bytes t) (tls initial) = lock_state w (bytes v) (tls initial)
}.

(** The inventory identifies local functions and direct imports. When
    the program copies an imported address, the heap check accounts
    for a filled cache and the global bindings cover an empty one. *)
Lemma laws w md c K ro : provider w (call_machine c) ->
  DirectInventory.check w md (call_machine c) = true ->
  cache_state w K (call_memory c) ro (call_machine c) -> DirectInventory.pending w md c ->
  BufferedOrigin.laws w md c.
Proof.
  intros [_ Scalar Pointer] Inventory Cache Cold.
  constructor; [exact (DirectInventory.fast w md c Inventory)|exact (DirectInventory.imports w md c Inventory)|
    |exact Scalar|exact Pointer].
  intros n Val. destruct (DirectInventory.values w md c Inventory c K ro Cache Cold n Val)
    as [(g & flag & G & obj & O)|Fn]; [left; exists g,flag,obj; auto|now right].
Qed.

Definition catalog w marker os functions := singleton w = marker /\
  (forall o info, listed w o info -> In (o,info) os) /\
  (forall n b, function_lower w n = Some b -> In b functions).

Definition initial_heap w K m v ro :=
  private_heap v K m ro (arrays_of v) v /\ cache_state w K m ro v /\
  shadow_rules w v K m (arrays_of v) v /\ protected_apart w v K m (arrays_of v) v.

Lemma fixed_label c : variadic_func (call_function c) = false ->
  BufferEntry.label (call_function c) = Some (call_label c) -> BufferedOrigin.fixed_buffer c = true.
Proof.
  intros F L. unfold BufferedOrigin.fixed_buffer,BufferEntry.buffer,PacketRoot.adapter.
  now rewrite F,L,String.eqb_refl.
Qed.

Theorem packet w A ks (K : tracked) m ro v n a e name f x y marker os functions caches :
  let c := mkFunctionCall name f (converted n a) m v in
  fn_params f = [(W,x);(P,y)] -> fn_ret f = RClass W -> fn_blocks f <> [] ->
  (forall i, In i ks -> K i) -> EntryPacket.check ks m ro v n a e = true ->
  LocatedMemory.canonical_memory m -> (objects_fit (m_regions m) /\ freed_empty (m_regions m)) ->
  (forall z, limit v - stack_slack <= z < stack v + 8 -> mapped v z = true) ->
  (limit v <= stack v /\ stack v mod 16 = 8 /\ stack v + 8 <= size_modulus S64 /\
    inline_space c /\ backing (limit v - stack_slack) (Amd64AuditWorld.World v m ro (fun _ => CNone))) ->
  caller_roots w K v m -> catalog w marker os functions ->
  (forall key g flag, data_cache w key = Some (g,flag) -> In g caches) ->
  EntryMetadata.check v marker os functions caches = true -> EntryMetadata.headers w v ->
  provider w v -> DirectInventory.pending w (program A) c -> local_requirements w (program A) c ->
  image w A c -> initial_heap w K m v ro -> FixedActivation.admission w A c.
Proof.
  intros c Params Ret Blocks Inc Packet Canonical Fit Pages (Limit & Align & End & Inline & Backing) Roots
    (Marker & Listed & Functions) Cover Metadata Headers
    Provider Cold Locals [Fn Fixed Label Target Start Free Inventory Empty]
    (Heap & Caches & Rules & Apart).
  pose proof (laws w (program A) c K ro Provider Inventory Caches Cold) as Laws.
  pose proof (EntryMetadata.prior w (program A) c K marker os functions caches
    Inventory Metadata Marker Listed Functions Cover Headers Empty Roots (stable w v Provider)) as Prior.
  destruct (at_packet w (program A) c Inventory Label Prior) as (Link & Origins & Away & Tables).
  destruct (cells w ks m ro v n a e K name f x y Params Ret Blocks Inc Packet) as [Cells [fr Frame]].
  assert (Register : BufferBody.registration (registered_frame w) w c K ro).
  { rewrite Empty. split; [intros z Bad; contradiction|exact (proj2 (empty_registration w c K ro))]. }
  unfold FixedActivation.admission. rewrite (fixed_label _ Fixed Label).
  refine (conj Target (conj Laws (conj Limit _))). exists (site f n a e),(sent n a e).
  split; [|exact Ret]. refine (conj Fn (conj Fixed (conj Label (conj _ (conj Prior (conj Link (conj Align (conj End (conj _ _))))))))).
  - constructor; [exact Start|exact Canonical|exact Fit|exact Free|exact Away|exact Tables|exact Origins|
      exists K,ro; exact Register|exact Locals|exact Inline|exact Pages].
  - rewrite Empty. exists v. split; [apply Z.le_refl|intros z Bad; contradiction].
  - exists None,K,ro,fr. refine (conj Cells (conj Frame (conj Backing (conj Heap (conj _
      (conj Roots (conj Caches (conj Rules (conj Apart Register))))))))).
    intros z R b obj B At. destruct (Apart z (protect_reserved _ _ _ _ _ _ _ R) b obj B At) as [D [N _]]. now split.
Qed.

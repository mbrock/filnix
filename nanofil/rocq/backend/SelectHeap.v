(** A checked load needs more than a valid address. The bytes the
    processor reads must encode the value the IR reads, including
    the [[capability]] in a pointer's [[aux]] slot. This file relates
    the two heaps and proves that scalar writes preserve the relation. *)

From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Access Amd64NativeHeap Amd64Aux Amd64Shadow Amd64Published.
Local Open Scope Z_scope.

(** The array map records the low 48 bits of each header's second
    word. We keep it fixed across scalar stores. A pointer store may
    first need a barrier to install an array, then must update both
    the address and the lower word. This relation covers direct
    entries only. Boxed entries need separate storage for the box. *)
Definition payload (m : mem) (b : byte_map) :=
  forall base obj, object_region base (m_regions m) = Some obj ->
    forall x, addr base <= x < r_end obj -> b x = m_bytes m x /\ 0 <= m_bytes m x < 256.

Definition in_array (arrays : oid -> Z) base obj x :=
  arrays base <> 0 /\ arrays base <= x < arrays base + (r_end obj - addr base).

Definition outside (m : mem) (arrays : oid -> Z) x :=
  forall b obj, object_region b (m_regions m) = Some obj ->
    (x < addr b - 16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array arrays b obj x.

Definition shadow_word m ro (s : machine) array base a :=
  if array =? 0 then aux_at m a = CNone
  else let slot := array + (a - base) in
       let lw := read_at S64 (bytes s) slot in
       0 <= slot /\ slot + 8 <= size_modulus S64 /\ accessible S64 slot s = true /\
       lw mod 2 = 0 /\ native_root m ro lw (aux_at m a).

(** Allocation must extend the two maps with a fresh, disjoint
    object. Free must change the header and lifetime together so
    that an old root still names the object but grants no access. *)
Record heap m ro arrays s : Prop := {
  headers : represents_headers m ro s;
  disjoint : separate_objects m;
  data_bytes : payload m (bytes s);
  data_mapped : forall b obj, object_region b (m_regions m) = Some obj ->
    forall x, addr b <= x < r_end obj -> mapped s x = true;
  array_field : forall b obj, object_region b (m_regions m) = Some obj ->
    accessible S64 (addr b - 8) s = true /\ aux_address (bytes s) (addr b) = arrays b;
  array_space : forall b obj, object_region b (m_regions m) = Some obj ->
    forall x, in_array arrays b obj x -> forall d other,
      object_region d (m_regions m) = Some other ->
      (x < addr d - 16 \/ Z.max (addr d) (r_end other) <= x) /\ (b <> d -> ~ in_array arrays d other x);
  shadows : forall b obj, object_region b (m_regions m) = Some obj ->
    forall a, pointer_position (addr b) obj a -> shadow_word m ro s (arrays b) (addr b) a;
  full_ends_aligned : forall b obj, object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> r_end obj mod 8 = 0;
  full_unboxed : forall b obj, object_region b (m_regions m) = Some obj ->
    forall a, pointer_position (addr b) obj a -> atomic_address m a = None
}.

(** The pointer load proofs use [shadow_at]. The same read also
    supplies the root that a later guard will need. *)
Lemma pointer_shadow m ro arrays s base obj a symbols : heap m ro arrays s ->
  object_region base (m_regions m) = Some obj -> pointer_position (addr base) obj a ->
  let lw := native_lower symbols (aux_at m a) in
  shadow_at s (addr base) a lw /\ native_root m ro lw (aux_at m a).
Proof.
  intros H Found Pos. destruct (array_field _ _ _ _ H _ _ Found) as [Map Eq].
  pose proof (shadows _ _ _ _ H _ _ Found _ Pos) as Slot.
  unfold shadow_at, shadow_word in *. rewrite Eq. cbn zeta.
  destruct (arrays base =? 0) eqn:Null.
  - rewrite Slot. split; [auto|constructor].
  - destruct Slot as (Lo & Hi & Mapped & Even & Root).
    assert (Lower : forall lw c, native_root m ro lw c -> native_lower symbols c = lw).
    { intros lw c [|b r R]; [reflexivity|]. unfold object_cap. now destruct (ro b). }
    rewrite (Lower _ _ Root). split; [|exact Root]. split; [exact Map|].
    split; [lia|]. split; [exact Mapped|]. unfold entry_lower. now rewrite Even.
Qed.

(** ## Preserving the heap

    A spill changes no object bytes. A scalar store changes only
    payload bytes. Both preserve the header and array words that
    determine every [[lower]] bound. *)

Lemma heap_update m ro arrays s t m' : heap m ro arrays s ->
  m_regions m' = m_regions m -> m_aux m' = m_aux m -> atomic_address m' = atomic_address m -> same_headers m s t ->
  (forall b obj, object_region b (m_regions m) = Some obj ->
    forall x, in_array arrays b obj x -> bytes t x = bytes s x) ->
  payload m' (bytes t) -> heap m' ro arrays t.
Proof.
  intros H Regions Aux Atomic [Map Head] Same Data. constructor.
  - apply (same_region_headers m _ _ _ Regions). eapply headers_unchanged;
      [exact (headers _ _ _ _ H)|now split].
  - unfold separate_objects. rewrite Regions. exact (disjoint _ _ _ _ H).
  - exact Data.
  - rewrite Regions, Map. exact (data_mapped _ _ _ _ H).
  - rewrite Regions. intros b obj Found. destruct (array_field _ _ _ _ H _ _ Found) as [M A].
    split; [unfold accessible; now rewrite Map|]. unfold aux_address in *.
    rewrite <- A. f_equal. apply read_at_agree. intros i R. cbn in R. apply (Head _ _ Found). lia.
  - rewrite Regions. exact (array_space _ _ _ _ H).
  - rewrite Regions. intros b obj Found a Pos. pose proof (shadows _ _ _ _ H _ _ Found _ Pos) as Old.
    unfold shadow_word, aux_at in *. rewrite Aux. destruct (arrays b =? 0) eqn:E; [exact Old|].
    apply Z.eqb_neq in E. assert (Eq : read_at S64 (bytes t) (arrays b + (a-addr b)) =
      read_at S64 (bytes s) (arrays b + (a-addr b))).
    { apply read_at_agree. intros i R. cbn in R. apply (Same _ _ Found).
      unfold in_array, pointer_position in *. lia. }
    unfold accessible. rewrite Eq, Map. destruct Old as (L & U & M & Even & Root).
    repeat split; try assumption. exact (same_region_root m m' _ _ _ Regions Root).
  - rewrite Regions. exact (full_ends_aligned _ _ _ _ H).
  - rewrite Regions, Atomic. exact (full_unboxed _ _ _ _ H).
Qed.

Lemma heap_outside m ro arrays s t : heap m ro arrays s -> mapped t = mapped s ->
  (forall x, ~ outside m arrays x -> bytes t x = bytes s x) -> heap m ro arrays t.
Proof.
  intros H Map Keep. apply (heap_update m ro arrays s t m H eq_refl eq_refl eq_refl).
  - split; [exact Map|]. intros b obj Found x R. apply Keep. intro Out.
    destruct (Out _ _ Found). lia.
  - intros b obj Found x InArray. apply Keep. intro Out. exact (proj2 (Out _ _ Found) InArray).
  - intros b obj Found x R. rewrite Keep; [exact (data_bytes _ _ _ _ H _ _ Found _ R)|].
    intro Out. destruct (Out _ _ Found). lia.
Qed.

Lemma checked_range m ro lw c a n r al : native_root m ro lw c ->
  access_res m a c n r al = Some ok ->
  exists i obj, lw = addr i /\ object_region i (m_regions m) = Some obj /\ lw <= a /\ a+n <= r_end obj.
Proof.
  intros [|b obj Found] Pass; [discriminate|]. exists b, obj. split; [reflexivity|]. split; [exact Found|].
  exact (access_bounds _ _ _ _ _ _ _ _ Found Pass).
Qed.

Lemma scalar_load m ro arrays s lw c a z al : heap m ro arrays s -> native_root m ro lw c ->
  access_res m a c (Z.of_nat (size_bytes z)) Read al = Some ok ->
  accessible z a s = true /\ read_at z (bytes s) a = load_bytes m a (Z.of_nat (size_bytes z)).
Proof.
  intros H Root Pass. destruct (checked_range _ _ _ _ _ _ _ _ Root Pass) as (i0 & obj & -> & Found & Lo & Hi).
  split.
  - apply all_mapped_spec. intros i R. apply (data_mapped _ _ _ _ H _ _ Found). lia.
  - pose proof (data_bytes _ _ _ _ H _ _ Found) as Data. transitivity (read_at z (m_bytes m) a).
    + apply read_at_agree. intros i R. apply Data. lia.
    + apply read_at_load_bytes. intros i R. apply Data. lia.
Qed.

Lemma scalar_store m ro arrays s lw c a z al v : heap m ro arrays s -> native_root m ro lw c ->
  access_res m a c (Z.of_nat (size_bytes z)) Write al = Some ok ->
  accessible z a s = true /\ heap (store_bytes m a (Z.of_nat (size_bytes z)) v) ro arrays
    (set_bytes (write_at z (bytes s) a v) s).
Proof.
  intros H Root Pass. destruct (checked_range _ _ _ _ _ _ _ _ Root Pass) as (i0 & obj & -> & Found & Lo & Hi).
  split; [apply all_mapped_spec; intros i R; apply (data_mapped _ _ _ _ H _ _ Found); lia|].
  apply (heap_update m ro arrays s _ (store_bytes m a (Z.of_nat (size_bytes z)) v) H eq_refl eq_refl eq_refl).
  - split; [reflexivity|]. intros b other There x R. apply write_bytes_outside.
    pose proof (payload_misses_headers _ _ _ _ _ (disjoint _ _ _ _ H) Found Lo Hi _ _ There). lia.
  - intros b other There x InArray. apply write_bytes_outside.
    destruct (array_space _ _ _ _ H _ _ There _ InArray _ _ Found). lia.
  - intros b other There x R. cbn [bytes set_bytes]. rewrite <- write_at_store_bytes.
    unfold write_at, write_bytes. destruct (_ && _)%bool; [split; [reflexivity|]|].
    + unfold byte_of. apply Z.mod_pos_bound. lia.
    + exact (data_bytes _ _ _ _ H _ _ There _ R).
Qed.

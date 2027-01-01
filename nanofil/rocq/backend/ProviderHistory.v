(** The caller can forget the last pointer to a library cell. The library
    still needs its own record of the cell's storage. We combine the two
    records only when the library exposes a [[root]]. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Values Memory Identity.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64NativeHeap Amd64Published SelectHeap SelectFootprint.
From Backend Require SelectRetained SelectStoreHeap SelectPromotion PrivateHeap.
Local Open Scope Z_scope.

Definition promote K (P : oid -> Prop) := Track (fun i => members K i \/ P i) (handles K).

(** Both heaps use the same bytes, regions, flags and array addresses.
    Each already checks its objects against the same handle headers.
    What remains is the space that objects in different heaps claim. *)
Definition clear (A B : oid -> Prop) m arrays v :=
  (forall b obj d other, A b -> B d ->
    object_region b (m_regions m) = Some obj -> object_region d (m_regions m) = Some other ->
    b <> d -> Z.max (addr b) (r_end obj) <= addr d - 16 \/ Z.max (addr d) (r_end other) <= addr b - 16) /\
  (forall b obj, A b -> object_region b (m_regions m) = Some obj ->
    forall x, in_array arrays b obj x -> forall d other, B d ->
      object_region d (m_regions m) = Some other ->
      (x < addr d - 16 \/ Z.max (addr d) (r_end other) <= x) /\ (b <> d -> ~ in_array arrays d other x)) /\
  forall b a q, A b -> box_at m arrays v b a q ->
    (forall d obj x, B d -> object_region d (m_regions m) = Some obj -> q <= x < q+16 ->
      (x < addr d-16 \/ Z.max (addr d) (r_end obj) <= x) /\ ~ in_array arrays d obj x) /\
    forall d y r, B d -> box_at m arrays v d y r -> (d = b /\ y = a) \/ r+16 <= q \/ q+16 <= r.

Lemma widen K J m ro v arr base a :
  (forall i, members K i -> members J i) -> (forall k i, handles K k i -> handles J k i) ->
  shadow_on K m ro v arr base a -> shadow_on J m ro v arr base a.
Proof.
  intros O H. unfold shadow_on. destruct (arr =? 0); [easy|].
  intros (L & U & M & B & E & D). split; [exact L|]. split; [exact U|].
  split; [exact M|]. split; [exact B|]. split; [exact E|].
  destruct D as [[[R [N|(i & C & I)]]|Dead]|[Fn|[Opaque|(k & i & C & A & I)]]].
  - left. left. auto.
  - left. left. split; [exact R|]. right. exists i. auto.
  - left. now right.
  - right. now left.
  - right. right. now left.
  - right. right. right. exists k,i. auto.
Qed.

Theorem expose K P m ro arr v : heap_on K m ro arr v ->
  heap_on (Track P (handles K)) m ro arr v ->
  clear K P m arr v -> clear P K m arr v -> heap_on (promote K P) m ro arr v.
Proof.
  intros C D (A & B & E) (F & G & I). constructor.
  - intros b r [H|H]; [exact (headers_on _ _ _ _ _ C b r H)|exact (headers_on _ _ _ _ _ D b r H)].
  - intros b r d s [H|H] [J|J]; [apply (disjoint_on _ _ _ _ _ C)|apply A|apply F|apply (disjoint_on _ _ _ _ _ D)]; assumption.
  - intros b r [H|H]; [exact (payload_on _ _ _ _ _ C b r H)|exact (payload_on _ _ _ _ _ D b r H)].
  - intros b r [H|H]; [exact (mapped_on _ _ _ _ _ C b r H)|exact (mapped_on _ _ _ _ _ D b r H)].
  - intros b r [H|H]; [exact (array_on _ _ _ _ _ C b r H)|exact (array_on _ _ _ _ _ D b r H)].
  - intros b r [H|H] R x X d s [J|J]; [apply (space_on _ _ _ _ _ C b r)|apply (B b r)|apply (G b r)|apply (space_on _ _ _ _ _ D b r)]; assumption.
  - intros b r [H|H] R a X.
    + exact (widen K (promote K P) _ _ _ _ _ _ (fun i h => or_introl h) (fun _ _ h => h) (shadows_on _ _ _ _ _ C b r H R a X)).
    + exact (widen (Track P (handles K)) (promote K P) _ _ _ _ _ _ (fun i h => or_intror h) (fun _ _ h => h) (shadows_on _ _ _ _ _ D b r H R a X)).
  - intros b r [H|H]; [exact (ends_aligned _ _ _ _ _ C b r H)|exact (ends_aligned _ _ _ _ _ D b r H)].
  - intros b a q [H|H] Q.
    + destruct (boxes_on _ _ _ _ _ C b a q H Q) as [L U]. destruct (E b a q H Q) as [L' U'].
      split; [intros d r x [J|J]|intros d y t [J|J]]; auto.
    + destruct (I b a q H Q) as [L U]. destruct (boxes_on _ _ _ _ _ D b a q H Q) as [L' U'].
      split; [intros d r x [J|J]|intros d y t [J|J]]; auto.
  - exact (special_headers _ _ _ _ _ C).
  - exact (special_unique _ _ _ _ _ C).
  - intros x X b r [H|H]; [exact (special_space _ _ _ _ _ C x X b r H)|exact (special_space _ _ _ _ _ D x X b r H)].
Qed.

(** A successful reply must still find a live region. Registration alone
    allows the library to find a freed region instead. Persistence rules
    out replacing a live region by a different one at the same address. *)
Theorem again extra p b r m n K P ro arr v :
  PrivateHeap.registered extra m -> In p extra -> ptr_cap p = object_cap b (ro b) ->
  object_region b (m_regions m) = Some r -> persists m n ->
  (exists s, object_region b (m_regions n) = Some s /\ r_life s = Live) ->
  P b -> heap_on K n ro arr v -> heap_on (Track P (handles K)) n ro arr v ->
  clear K P n arr v -> clear P K n arr v ->
  PrivateHeap.registered extra n /\ object_region b (m_regions n) = Some r /\ r_life r = Live /\
  lower_on (promote K P) n ro v (addr b) (ptr_cap p) /\ heap_on (promote K P) n ro arr v /\
  forall x, addr b <= x < r_end r -> bytes v x = m_bytes n x.
Proof.
  intros Reg InP Cap F Keep (s & S & Live) B C D A E.
  destruct (Keep b r F) as [Same|Dead].
  2: { rewrite Dead in S. injection S as <-. discriminate. }
  rewrite Same in S. injection S as <-.
  pose proof (expose _ _ _ _ _ _ C D A E) as H.
  split; [exact (PrivateHeap.retained _ _ _ Keep Reg)|]. split; [exact Same|]. split; [exact Live|].
  split; [rewrite Cap; left; left; split; [econstructor; exact Same|right; exists b; split; [reflexivity|now right]]|].
  split; [exact H|]. intros x X. exact (proj1 (payload_on _ _ _ _ _ H b r (or_intror B) Same x X)).
Qed.

(** This cut drops the caller's copy of the cell and keeps the caller's
    handles. It does not prove that a collector scans a handle reachable
    only through private storage. We exclude such handles from coverage. *)
Definition drop K P := SelectRetained.cut (promote K P) (members K) (fun _ _ => True).

Lemma closed_cut K P m ro arr v : heap_on K m ro arr v ->
  SelectRetained.follows (promote K P) m (members K) (fun _ _ => True).
Proof.
  intros H. split; [auto|]. intros i s a d target I _ F Pos Cap T Live.
  pose proof (shadows_on _ _ _ _ _ H i s I F a Pos) as S.
  unfold shadow_on in S. destruct (arr i =? 0); [destruct S; intuition congruence|].
  destruct S as (_ & _ & _ & _ & _ & L).
  destruct L as [[[_ [N|(j & C & J)]]|(j & t & G & Dead & _ & C & _)]|
                 [(n & C & _)|[(b & C & _)|(k & j & C & _)]]]; try solve [intuition congruence].
  - assert (j = d) by (unfold object_cap in C; destruct (ro j); intuition congruence). now subst j.
  - assert (j = d) by (unfold object_cap in C; destruct (ro j); intuition congruence). subst j. congruence.
Qed.

Definition separated_lowers J m arr v b r :=
  forall i s, members J i -> object_region i (m_regions m) = Some s -> arr i <> 0 ->
    forall p, pointer_position (addr i) s p -> let lw := resolved v (read_at S64 (bytes v) (arr i + (p-addr i))) in
    forall x, lw-16 <= x < lw -> x < addr b \/ r_end r <= x.

(** A scalar write leaves all shadow edges intact. The same cut therefore
    works before and after the write. The second reply reads the new bytes
    even though the caller kept no pointer to the cell. *)
Theorem cycle extra p b r K P m ro arr v a z val :
  let J := promote K P in let L := drop K P in
  let n := store_bytes m a (Z.of_nat (size_bytes z)) val in
  let t := set_bytes (write_at z (bytes v) a val) v in
  PrivateHeap.registered extra m -> In p extra -> ptr_cap p = Obj b -> ro b = false ->
  object_region b (m_regions m) = Some r -> r_life r = Live -> P b -> ~ K b ->
  heap_on K m ro arr v -> heap_on (Track P (handles K)) m ro arr v ->
  clear K P m arr v -> clear P K m arr v ->
  addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end r -> separated_lowers J m arr v b r ->
  heap_on J m ro arr v /\ lower_on J m ro v (addr b) (ptr_cap p) /\
  (forall i, L i <-> K i) /\ ~ L b /\ (forall k i, handles L k i <-> handles J k i) /\
  heap_on L m ro arr v /\ heap_on L n ro arr t /\ SelectPromotion.extends L n ro J n ro /\
  PrivateHeap.registered extra n /\ object_region b (m_regions n) = Some r /\ r_life r = Live /\
  heap_on J n ro arr t /\ lower_on J n ro t (addr b) (ptr_cap p) /\
  read_at z (bytes t) a = wrap z val /\ read_at z (m_bytes n) a = wrap z val /\
  (read_at z (bytes v) a <> wrap z val -> ~ heap_on J m ro arr t).
Proof.
  intros J L n t Reg Member Cap Flag F Live B Gone C D A E Lo Hi Safe.
  pose proof (closed_cut K P m ro arr v C) as Follow.
  assert (Root : ptr_cap p = object_cap b (ro b)) by now rewrite Flag.
  destruct (again extra p b r m m K P ro arr v Reg Member Root F (persists_refl m)
    (ex_intro _ r (conj F Live)) B C D A E) as (_ & _ & _ & First & H & _).
  assert (Next : heap_on J n ro arr t).
  { exact (SelectStoreHeap.payload_update J m ro arr v t b r a z val H (or_intror B) F Lo Hi eq_refl (fun _ => eq_refl) Safe). }
  split; [exact H|]. split; [exact First|]. split; [unfold L,drop,SelectRetained.cut,promote; cbn; tauto|].
  split; [intros [_ Bad]; contradiction|]. split; [intros; cbn; tauto|].
  split; [apply SelectRetained.narrow_heap; assumption|].
  split; [apply SelectRetained.narrow_heap; [exact Follow|exact Next]|].
  split; [split; [intros i [I _]; exact I|split; [intros k i [I _]; exact I|auto]]|].
  split; [exact (PrivateHeap.retained _ _ _ (persists_same m n eq_refl) Reg)|].
  split; [exact F|]. split; [exact Live|]. split; [exact Next|].
  split; [rewrite Root; left; left; split; [econstructor; exact F|right; exists b; split; [reflexivity|now right]]|].
  assert (Read : read_at z (bytes t) a = wrap z val) by apply read_write_at_same.
  split; [exact Read|]. split.
  - rewrite <- Read. apply read_at_agree. intros i I. symmetry.
    exact (proj1 (payload_on _ _ _ _ _ Next b r (or_intror B) F (a+i) ltac:(lia))).
  - intros Ne Old. apply Ne. rewrite <- Read. apply read_at_agree. intros i I.
    rewrite (proj1 (payload_on _ _ _ _ _ Old b r (or_intror B) F (a+i) ltac:(lia))).
    exact (proj1 (payload_on _ _ _ _ _ H b r (or_intror B) F (a+i) ltac:(lia))).
Qed.

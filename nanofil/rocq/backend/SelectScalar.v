(** A checked scalar access can use a smaller heap than the one the
    IR records. The [[capability]] that the instruction reads keeps
    its object in the machine heap. If the collector instead redirected
    a freed pointer, the empty replacement must fail the same check. *)

From Stdlib Require Import ZArith Bool Lia List String.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Access Amd64NativeHeap Amd64Procedure SelectHeap SelectFootprint
  Located LocatedAllocation SelectRep SelectTerms SelectRetained SelectStoreHeap.
Local Open Scope Z_scope.

(** A scalar move either stays inside the caller's stack or uses a
    pointer that the current IR instruction can read. A reload into
    a scratch register cannot change either permission. *)
Definition grant c lo l p n r :=
  (forall v, FileCall.owned c (lc_mem l) v p n r) \/
  let fr := lc_frame l in access_through (view (lo_place lo (lf_fn fr)) (lf_store fr))
    (lc_mem l) (next_uses (lf_at fr)) p n r.

(** A non-null [[lower]] leaves room for the whole header, even when
    the collector has redirected the pointer to its free singleton. *)
Lemma lower_range_on K m ro arrays v lw cap : heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  (lw = 0 /\ cap = CNone) \/ (16 <= lw < 2^48 /\ cap <> CNone).
Proof.
  intros Heap [[[Root Kept]|(b & obj & Found & Dead & End & -> & Cases)]|[(f & -> & Range & _)|[(x & -> & -> & Range & _)|(k & i & -> & -> & Held)]]].
  5: { right. split; [exact (proj1 (proj1 (special_headers _ _ _ _ _ Heap _ _ Held)))|discriminate]. }
  4: { right. split; [exact Range|discriminate]. }
  3: { right. split; [exact Range|discriminate]. }
  - destruct Root as [|b obj Found]; [now left|]. right.
    destruct Kept as [Bad|(i & Eq & Kept)]; [destruct (ro b); discriminate|].
    assert (i = b) by (unfold object_cap in Eq; destruct (ro b), (ro i); congruence). subst i.
    split; [exact (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap b obj Kept Found))|destruct (ro b); discriminate].
  - right. split; [|destruct (ro b); discriminate].
    destruct Cases as [[-> H]|[_ [H _]]]; exact (lower_range _ _ _ _ H).
Qed.

(** A redirected lower must point just past the symbol that the
    linker resolved. Matching the contents of an empty header would
    not establish permission to read it. *)
Definition linked_lower rt (ro : oid -> bool) lw cap := (forall b,
  cap = object_cap b (ro b) -> lw <> addr b ->
  Amd64Flow.symbol_address rt "filc_free_singleton"%string = Some (lw - 16)) /\
  forall n, cap = Fn n -> Amd64Flow.symbol_address rt (function_object_symbol (name_text n)) = Some (lw-16).

Lemma original_lower rt m ro lw cap : native_root m ro lw cap -> linked_lower rt ro lw cap.
Proof.
  intros [|d r R]; split; [intros b E Diff|intros n E|intros b E Diff|intros n E]; unfold object_cap in E;
    repeat match type of E with context [if ?p then _ else _] => destruct p end; congruence.
Qed.

Definition data_cap c := (forall f, c <> Fn f) /\ (forall b, c <> OpaqueFn b) /\
  (forall k i, c <> Special k i).
Lemma lower_kind K m ro v lw cap : lower_on K m ro v lw cap ->
  data_cap cap \/ (exists f, cap = Fn f /\ function_header v lw) \/
  (cap = OpaqueFn lw /\ function_header v lw) \/
  exists k i, cap = Special k i /\ lw = addr i /\ handles K k i.
Proof.
  intros [Data|[Named|[(b & -> & -> & Header)|Handle]]]; [left|right; now left|right; right; now left|right; right; now right].
  destruct Data as [([|b obj R] & _)|(b & obj & _ & _ & _ & -> & _)];
    unfold object_cap; try destruct (ro b); repeat split; intros; discriminate.
Qed.

Definition header_read m u a n := exists K ro arrays lw obj, heap_on K m ro arrays u /\
  object_region lw (m_regions m) = Some obj /\
  lower_on K m ro u (addr lw) (object_cap lw (ro lw)) /\ addr lw - 16 <= a /\ a+n <= addr lw.

Section Header.
Variable own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Hypothesis grant_header : forall c m u a n, header_read m u a n -> own c m u a n Read.
Lemma original_header_with w md c l v K ro arrays lw cap u a n obj :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v (addr lw) cap ->
  object_region lw (m_regions (lc_mem l)) = Some obj -> cap = object_cap lw (ro lw) ->
  bytes u = bytes v -> mapped u = mapped v -> addr lw - 16 <= a -> a+n <= addr lw ->
  own c (lc_mem l) u a n Read.
Proof.
  intros H Root Found Eq B M Lo Hi. apply grant_header. exists K,ro,arrays,lw,obj. split.
  - apply (objects_at _ _ _ _ _ _ _ _ H u M). intros x _. now rewrite B,M.
  - split; [exact Found|]. rewrite <- Eq. split; [eapply lower_same; [reflexivity|exact M|now rewrite B|exact Root]|auto].
Qed.

Lemma header_owned_with rt w md c l v K ro arrays lw cap u a n :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v lw cap ->
  linked_lower rt ro lw cap -> data_cap cap -> lw <> 0 -> bytes u = bytes v -> mapped u = mapped v ->
  0 < n -> lw - 16 <= a -> a+n <= lw ->
  own c (lc_mem l) u a n Read \/ singleton_read rt (mkMemoryAccess a n Read).
Proof.
  intros H Root [Link _] Data NZ B M Pos Lo Hi.
  assert (Original : forall i obj, lw = addr i -> object_region i (m_regions (lc_mem l)) = Some obj ->
    cap = object_cap i (ro i) -> own c (lc_mem l) u a n Read).
  { intros i obj -> Found Eq. eapply original_header_with; eassumption. }
  destruct Root as [[[Root _]|(b & obj & Found & _ & _ & Eq & Cases)]|[(f & E & _)|[(x & E & _)|(k & i & E & _)]]];
    [| |now destruct (proj1 Data f E)|now destruct (proj1 (proj2 Data) x E)|now destruct (proj2 (proj2 Data) k i E)].
  - destruct Root as [|b obj Found]; [contradiction|]. left. exact (Original b obj eq_refl Found eq_refl).
  - destruct Cases as [[-> _]|[Ne _]]; [left; exact (Original b obj eq_refl Found Eq)|].
    right. split; [reflexivity|]. split; [exact Pos|]. exists (lw-16).
    split; [exact (Link b Eq Ne)|]. cbn. lia.
Qed.
End Header.

Lemma file_header c m u a n : header_read m u a n -> FileCall.owned c m u a n Read.
Proof. intro H. right. right. right. left. now split. Qed.
Definition original_header := original_header_with FileCall.owned file_header.
Definition header_owned := header_owned_with FileCall.owned file_header.

(** A positive span cannot fit in an empty object. Thus a successful
    check identifies an original object whose bytes the heap still owns. *)
Lemma retained_range K m ro arrays v lw c a n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> 0 < n ->
  access_res m a c n r al = Some ok ->
  exists i obj, lw = addr i /\ K i /\ object_region i (m_regions m) = Some obj /\
    lw <= a /\ a+n <= r_end obj /\ c = object_cap i (ro i).
Proof.
  intros _ [[[Root Live]|(b & obj & Found & _ & End & -> & _)]|[(f & -> & _)|[(x & -> & _)|(k & i & -> & _)]]] Positive Pass;
    try discriminate.
  - destruct Root as [|b obj Found]; [discriminate|]. exists b,obj. split; [reflexivity|].
    split; [destruct Live as [E|(i & Eq & L)]; [destruct (ro b); discriminate|unfold object_cap in Eq; destruct (ro b), (ro i); congruence]|].
    destruct (access_bounds _ _ _ _ _ _ _ _ Found Pass). auto.
  - rewrite (empty_access _ _ _ _ _ _ _ _ Found End Positive) in Pass. discriminate.
Qed.

Lemma retained_grants K m ro arrays v lw c a n r :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> 0 < n ->
  access_res m a c n r 1 = Some ok -> grants m a c n r.
Proof.
  intros Heap Root Pos Pass. split; [exact Pos|]. split; [exact Pass|].
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ Heap Root Pos Pass) as (i & obj & -> & Keep & Found & Lo & Hi & ->).
  exists i,obj. split; [unfold object_cap; destruct (ro i); auto|]. split; [exact Found|].
  destruct (r_life obj) eqn:E; [reflexivity|].
  pose proof (freed_end _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Keep Found) E). lia.
Qed.

(** The check can cover more bytes than the load. Only the bytes
    the processor reads have to contribute to the result. *)
Lemma retained_load K m ro arrays v lw c a n r al z :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  Z.of_nat (size_bytes z) <= n -> access_res m a c n r al = Some ok ->
  accessible z a v = true /\ read_at z (bytes v) a = load_bytes m a (Z.of_nat (size_bytes z)).
Proof.
  intros H Root Size Pass. assert (Pos : 0 < n) by (destruct z; cbn in Size; lia).
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass) as (id & obj & -> & Live & Found & Lo & Hi & _).
  split.
  - apply all_mapped_spec. intros i R. apply (mapped_on _ _ _ _ _ H _ _ Live Found). lia.
  - pose proof (payload_on _ _ _ _ _ H _ _ Live Found) as Data.
    transitivity (read_at z (m_bytes m) a).
    + apply read_at_agree. intros i R. apply Data. lia.
    + apply read_at_load_bytes. intros i R. apply Data. lia.
Qed.

(** The processor reads only the first bytes of the checked span.
    A [[flight]] can change the address, so we use the original
    pointer for authority and the computed address for the bounds. *)
Lemma payload_read K m ro arrays v lw cap a n r al z e uses q raw :
  heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  In q uses -> lookup q e = Some (WPtr (mkPtr raw cap)) ->
  Z.of_nat (size_bytes z) <= n -> access_res m a cap n r al = Some ok ->
  access_through e m uses a (Z.of_nat (size_bytes z)) Read /\
  accessible z a v = true /\ read_at z (bytes v) a = load_bytes m a (Z.of_nat (size_bytes z)).
Proof.
  intros H Root Use Value Size Pass. split.
  2: exact (retained_load _ _ _ _ _ _ _ _ _ _ _ _ H Root Size Pass).
  exists q,raw,cap. split; [exact Use|]. split; [exact Value|].
  eapply retained_grants; [exact H|exact Root|destruct z; cbn; lia|].
  assert (Pos : 0 < n) by (destruct z; cbn in Size; lia).
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass) as (id & obj & -> & _ & Found & Lo & Hi & ->).
  assert (Bound : a + Z.of_nat (size_bytes z) <= r_end obj) by lia.
  unfold access_res, object_cap. destruct (ro id); cbn [cap_access_res]; rewrite Found,
    (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le _ _) Bound);
    unfold readonly_access_res, aligned_res; now rewrite Z.mod_1_r.
Qed.

(** Loading the address and lower changes scratch registers but leaves
    the header intact. A null lower branches before any header read. *)
Theorem retained_check K m ro arrays v lw c cx u n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> data_cap c ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RCX u = lw ->
  supported_check n al -> let k := mkKind n (rights_write r) al in
  exists pass, access_decision (access_res m (get_reg S64 RAX u) c n r al) = Some pass /\
    decides (access_check cx k) u (check_fail_label cx k) pass.
Proof.
  intros H [[[Root Live]|(b & obj & Found & _ & End & -> & Cases)]|[(f & E & _)|[(d & E & _)|(h & i & E & _)]]] Data B M L N k.
  5: now destruct (proj2 (proj2 Data) h i E).
  4: now destruct (proj1 (proj2 Data) d E).
  3: now destruct (proj1 Data f E).
  - destruct Root as [|b obj Found].
    + exists false. split; [reflexivity|now apply null_check_fails].
    + apply (access_check_correct cx u m b obj (ro b) n r al); try assumption.
      apply (header_reloaded _ _ _ _ _ B M L). apply (headers_on _ _ _ _ _ H b obj); [|exact Found].
      destruct Live as [E|(i & Eq & T)]; [destruct (ro b); discriminate|]. unfold object_cap in Eq. destruct (ro i), (ro b); congruence.
  - exists false. rewrite (empty_access _ _ _ _ _ _ _ _ Found End (proj1 (proj1 N))).
    split; [reflexivity|]. destruct Cases as [[-> Header]|[_ [Header _]]].
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) End N).
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) eq_refl N).
Qed.

(** The reporter receives the address and the lower in different
    registers from the check. Replaying the check on these words
    must recover the same trap reason that the IR reported. *)
Lemma reported_failure {functions : FileCall.table} w md c l v K ro arrays lw cap a n r al why u :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v lw cap ->
  supported_check n al ->
  (access_res (lc_mem l) a cap n r al = Some (RTrap why) \/
   returned_data (lc_mem l) (WPtr (mkPtr a cap)) = Some (inr why)) ->
  mapped u = mapped v -> bytes u = bytes v ->
  get_reg S64 RDI u = a -> get_reg S64 RSI u = lw ->
  (FileCall.result functions) c AccessFailure u (Semantics.Trap why) (lc_mem l).
Proof.
  intros H Root Check Trap Map Bytes Address Lower.
  assert (Heap : heap_on K (lc_mem l) ro arrays u).
  { apply (objects_at _ _ _ _ _ _ _ _ H u Map). intros x _. now rewrite Bytes,Map. }
  assert (Kept : lower_on K (lc_mem l) ro u lw cap).
  { eapply lower_same; [reflexivity|exact Map|now rewrite Bytes|exact Root]. }
  destruct Trap as [Access|Data].
  - left. exists K,ro,arrays. split; [exact Heap|]. exists cap,n,r,al. now rewrite Address,Lower.
  - right. exists K,ro,arrays,cap,why. rewrite Address,Lower. auto.
Qed.

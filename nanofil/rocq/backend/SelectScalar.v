(** A checked scalar access can use a smaller heap than the one the
    IR records. The [[capability]] that the instruction reads keeps
    its object in the machine heap. If the collector instead redirected
    a freed pointer, the empty replacement must fail the same check. *)

From Stdlib Require Import ZArith Bool Lia List String.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Access Amd64NativeHeap Amd64Procedure SelectHeap SelectFootprint
  Located SelectRep SelectTerms SelectRetained SelectStoreHeap.
Local Open Scope Z_scope.

(** The frame supplies the physical [[lower]]. The retained roots tell
    us which object it names and whether that object is read-only. *)
Lemma retained_operand K m ro st h lw cap :
  lowers K m ro st -> st h = CCap cap -> encodes (st h) lw ->
  native_root m ro lw cap /\ (cap = CNone \/ K lw).
Proof.
  intros Roots Cell Bits. rewrite Cell in Bits. destruct (Roots _ _ Cell) as [Need Origin].
  pose proof (encoded_root _ _ _ _ Bits Origin) as Root. split; [exact Root|].
  destruct Root as [|b obj Found]; [now left|]. right.
  unfold object_cap in Need. destruct (ro b); now destruct Need as [? [_ ?]].
Qed.

(** A non-null [[lower]] leaves room for the whole header, even when
    the collector has redirected the pointer to its free singleton. *)
Lemma lower_range_on K m ro arrays v lw cap : heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  (lw = 0 /\ cap = CNone) \/ (16 <= lw < 2^48 /\ cap <> CNone).
Proof.
  intros Heap [[Root Kept]|(b & obj & Found & Dead & End & -> & Cases)].
  - destruct Root as [|b obj Found]; [now left|]. right.
    destruct Kept as [Bad|Kept]; [destruct (ro b); discriminate|].
    split; [exact (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap b obj Kept Found))|destruct (ro b); discriminate].
  - right. split; [|destruct (ro b); discriminate].
    destruct Cases as [[-> H]|[_ [H _]]]; exact (lower_range _ _ _ _ H).
Qed.

(** A redirected lower must point just past the symbol that the
    linker resolved. Matching the contents of an empty header would
    not establish permission to read it. *)
Definition linked_lower rt (ro : Z -> bool) lw cap := forall b,
  cap = object_cap b (ro b) -> lw <> b ->
  Amd64Flow.symbol_address rt "filc_free_singleton"%string = Some (lw - 16).

Lemma original_lower rt m ro lw cap : native_root m ro lw cap -> linked_lower rt ro lw cap.
Proof.
  intros [|d r R] b E Diff; unfold object_cap in E;
    repeat match type of E with context [if ?p then _ else _] => destruct p end; congruence.
Qed.

Lemma named_lower rt (ro : Z -> bool) lw cap singleton :
  Amd64Flow.symbol_address rt "filc_free_singleton"%string = Some (singleton - 16) ->
  (forall b, cap = object_cap b (ro b) -> lw <> b -> lw = singleton) ->
  linked_lower rt ro lw cap.
Proof. intros Link Named b Cap Ne. now rewrite (Named b Cap Ne). Qed.

Lemma original_header w md c l v K ro arrays lw cap u a n obj :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v lw cap ->
  object_region lw (m_regions (lc_mem l)) = Some obj -> cap = object_cap lw (ro lw) ->
  bytes u = bytes v -> mapped u = mapped v -> lw - 16 <= a -> a+n <= lw ->
  FileCall.owned c (lc_mem l) u a n Read.
Proof.
  intros H Root Found Eq B M Lo Hi. right. right. right. left. split; [reflexivity|]. exists K,ro,arrays,lw,obj. split.
  - apply (objects_at _ _ _ _ _ _ _ _ H u M). intros x _. now rewrite B,M.
  - split; [exact Found|]. rewrite <- Eq. split; [eapply lower_same; [reflexivity|exact M|now rewrite B|exact Root]|auto].
Qed.

Lemma header_owned rt w md c l v K ro arrays lw cap u a n :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v lw cap ->
  linked_lower rt ro lw cap -> lw <> 0 -> bytes u = bytes v -> mapped u = mapped v ->
  0 < n -> lw - 16 <= a -> a+n <= lw ->
  FileCall.owned c (lc_mem l) u a n Read \/ singleton_read rt (mkMemoryAccess a n Read).
Proof.
  intros H Root Link NZ B M Pos Lo Hi.
  assert (Original : forall obj, object_region lw (m_regions (lc_mem l)) = Some obj ->
    cap = object_cap lw (ro lw) -> FileCall.owned c (lc_mem l) u a n Read).
  { intros obj Found Eq. eapply original_header; eassumption. }
  destruct Root as [[Root _]|(b & obj & Found & _ & _ & Eq & Cases)].
  - destruct Root as [|b obj Found]; [contradiction|]. left. exact (Original obj Found eq_refl).
  - destruct Cases as [[-> _]|[Ne _]]; [left; exact (Original obj Found Eq)|].
    right. split; [reflexivity|]. split; [exact Pos|]. exists (lw-16).
    split; [exact (Link b Eq Ne)|]. cbn. lia.
Qed.

(** A positive span cannot fit in an empty object. Thus a successful
    check identifies an original object whose bytes the heap still owns. *)
Lemma retained_range K m ro arrays v lw c a n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> 0 < n ->
  access_res m a c n r al = Some ok ->
  exists obj, K lw /\ object_region lw (m_regions m) = Some obj /\
    lw <= a /\ a+n <= r_end obj /\ c = object_cap lw (ro lw).
Proof.
  intros _ [[Root Live]|(b & obj & Found & _ & End & -> & _)] Positive Pass.
  - destruct Root as [|b obj Found]; [discriminate|]. exists obj.
    split; [destruct Live as [E|L]; [destruct (ro b); discriminate|exact L]|].
    destruct (access_bounds _ _ _ _ _ _ _ _ Found Pass). auto.
  - rewrite (empty_access _ _ _ _ _ _ _ _ Found End Positive) in Pass. discriminate.
Qed.

(** The check can cover more bytes than the load. Only the bytes
    the processor reads have to contribute to the result. *)
Lemma retained_load K m ro arrays v lw c a n r al z :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  Z.of_nat (size_bytes z) <= n -> access_res m a c n r al = Some ok ->
  accessible z a v = true /\ read_at z (bytes v) a = load_bytes m a (Z.of_nat (size_bytes z)).
Proof.
  intros H Root Size Pass. assert (Pos : 0 < n) by (destruct z; cbn in Size; lia).
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass) as (obj & Live & Found & Lo & Hi & _).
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
  assert (Pos : 0 < n) by (destruct z; cbn in Size; lia).
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass) as (obj & _ & Found & Lo & Hi & ->).
  assert (Bound : a + Z.of_nat (size_bytes z) <= r_end obj) by lia.
  unfold access_res, object_cap. destruct (ro lw); cbn [cap_access_res]; rewrite Found,
    (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le _ _) Bound);
    unfold readonly_access_res, aligned_res; now rewrite Z.mod_1_r.
Qed.

(** Loading the address and lower changes scratch registers but leaves
    the header intact. A null lower branches before any header read. *)
Theorem retained_check K m ro arrays v lw c cx u n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RCX u = lw ->
  supported_check n al -> let k := mkKind n (rights_write r) al in
  exists pass, access_decision (access_res m (get_reg S64 RAX u) c n r al) = Some pass /\
    decides (access_check cx k) u (check_fail_label cx k) pass.
Proof.
  intros H [[Root Live]|(b & obj & Found & _ & End & -> & Cases)] B M L N k.
  - destruct Root as [|b obj Found].
    + exists false. split; [reflexivity|now apply null_check_fails].
    + apply (access_check_correct cx u m b obj (ro b) n r al); try assumption.
      apply (header_reloaded _ _ _ _ _ B M L). apply (headers_on _ _ _ _ _ H b obj); [|exact Found].
      destruct Live as [E|T]; [destruct (ro b); discriminate|exact T].
  - exists false. rewrite (empty_access _ _ _ _ _ _ _ _ Found End (proj1 (proj1 N))).
    split; [reflexivity|]. destruct Cases as [[-> Header]|[_ [Header _]]].
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) End N).
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) eq_refl N).
Qed.

(** The reporter receives the address and the lower in different
    registers from the check. Replaying the check on these words
    must recover the same trap reason that the IR reported. *)
Lemma reported_failure w md c l v K ro arrays lw cap a n r al why u :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v lw cap ->
  supported_check n al ->
  access_res (lc_mem l) a cap n r al = Some (RTrap why) ->
  mapped u = mapped v -> bytes u = bytes v ->
  get_reg S64 RDI u = a -> get_reg S64 RSI u = lw ->
  FileCall.result c AccessFailure u (Semantics.Trap why) (lc_mem l).
Proof.
  intros H Root Check Trap Map Bytes Address Lower.
  exists K,ro,arrays. split.
  - apply (objects_at _ _ _ _ _ _ _ _ H u Map). intros x _. now rewrite Bytes,Map.
  - exists cap,n,r,al. rewrite Address,Lower. split; [|auto].
    eapply lower_same; [reflexivity|exact Map|now rewrite Bytes|exact Root].
Qed.

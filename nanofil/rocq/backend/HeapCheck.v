(** A frozen start contains no boxes or freed regions. We check every
    retained byte and every aligned [[shadow]] slot against the same
    machine. The ordinary heap relation remains the conclusion. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64NativeHeap Amd64Aux Amd64Published SelectHeap.
From Backend Require Import SelectFootprint.
Import ListNotations.
Open Scope Z_scope.

Definition keys := (list oid * list (special_kind * oid))%type.
Definition keep (ks : keys) := Track (fun b => In b (fst ks)) (fun k i => In (k,i) (snd ks)).
Definition arr v i := aux_address (bytes v) (addr i).
Definition ro v i := Z.testbit (read_at S8 (bytes v) (addr i-2)) 1.
Definition read v := read_at S64 (bytes v).

(** The collector reads the two words below a function [[lower]].
    It does not need to read the entry points or the signature. *)
Definition header v b := (16 <=? b) && (b <? 2^48) && (b mod 8 =? 0) &&
  accessible S64 (b-16) v && (read v (b-16) =? b) &&
  accessible S64 (b-8) v && (read v (b-8) =? b + 131 * 2^48).

Lemma header_ok v b : header v b = true <-> function_header v b.
Proof.
  unfold header,read,function_header. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,!Z.eqb_eq. tauto.
Qed.

Definition direct ks m v lw c := match c with
  | CNone => lw =? 0
  | Obj i | Ro i => (lw =? addr i) && existsb (oid_eqb i) (fst ks) &&
    (match object_region i (m_regions m) with None => false | Some _ => true end) &&
    Bool.eqb (ro v i) (match c with Obj _ => false | _ => true end)
  | Special k i => (lw =? addr i) && existsb (fun '(h,j) => special_kind_eqb k h && oid_eqb i j) (snd ks)
  | OpaqueFn b => (lw =? b) && header v b
  | _ => false end.

Lemma lower ks m v lw c : direct ks m v lw c = true -> lower_on (keep ks) m (ro v) v lw c.
Proof.
  destruct c as [|i|i|f|n|k i|b]; cbn [direct]; intro E; try discriminate;
    rewrite ?andb_true_iff, ?Z.eqb_eq, ?Z.leb_le, ?Z.ltb_lt, ?existsb_exists in E.
  - subst lw. left. left. split; [constructor|auto].
  - destruct E as [[[-> [j [J Eq]]] At] R]. apply oid_eqb_eq in Eq. subst j.
    rewrite Bool.eqb_true_iff in R. destruct (object_region i (m_regions m)) eqn:F; [|discriminate].
    left. left. replace (Obj i) with (object_cap i (ro v i)) by (unfold object_cap; now rewrite R).
    split; [econstructor; eassumption|right; exists i; auto].
  - destruct E as [[[-> [j [J Eq]]] At] R]. apply oid_eqb_eq in Eq. subst j.
    rewrite Bool.eqb_true_iff in R. destruct (object_region i (m_regions m)) eqn:F; [|discriminate].
    left. left. replace (Ro i) with (object_cap i (ro v i)) by (unfold object_cap; now rewrite R).
    split; [econstructor; eassumption|right; exists i; auto].
  - destruct E as [-> [[h j] [I Eq]]]. apply andb_true_iff in Eq as [K B].
    apply special_kind_eqb_eq in K. apply oid_eqb_eq in B. subst h j. right; right; right.
    exists k,i. auto.
  - rewrite header_ok in E. right; right; left. exists b. tauto.
Qed.

Definition every (lo hi : Z) (f : Z -> bool) :=
  forallb (fun i => f (lo+Z.of_nat i)) (seq 0 (Z.to_nat (hi-lo))).
Lemma at_byte lo hi f : every lo hi f = true -> forall a, lo <= a < hi -> f a = true.
Proof.
  unfold every. rewrite forallb_forall. intros All a I.
  replace a with (lo+Z.of_nat (Z.to_nat (a-lo))) by lia. apply All. apply in_seq. lia.
Qed.
Definition slot_ok ks m v b a :=
  match atomic_address m a with Some _ => false | None =>
    if arr v b =? 0 then match aux_at m a with CNone => true | _ => false end else
    let p := arr v b+(a-addr b) in let lw := read v p in
    (0 <=? p) && (p+8 <=? size_modulus S64) && accessible S64 p v &&
    (lw mod 2 =? 0) && direct ks m v lw (aux_at m a) end.
Lemma slot ks m v b a : slot_ok ks m v b a = true ->
  shadow_on (keep ks) m (ro v) v (arr v b) (addr b) a /\
  (arr v b <> 0 -> read v (arr v b+(a-addr b)) mod 2 = 0).
Proof.
  unfold slot_ok,shadow_on. destruct (atomic_address m a) eqn:A; [discriminate|].
  destruct (arr v b =? 0) eqn:Z.
  - apply Z.eqb_eq in Z. destruct (aux_at m a); intuition discriminate.
  - rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq. intros [[[[L U] M] E] C].
    unfold read in *. unfold resolved,pair_entry. rewrite E,Z.eqb_refl. split; [|auto].
    split; [exact L|]. split; [exact U|]. split; [exact M|]. split; [exact A|].
    split; [exact E|now apply lower].
Qed.

Definition data_ok ks m v b obj := let p := addr b in
  (16 <=? p) && (p <? 2^48) && accessible S64 (p-16) v && (read v (p-16) =? r_end obj) &&
  accessible S8 (p-2) v && negb (Z.testbit (read_at S8 (bytes v) (p-2)) 2) &&
  live_bit obj && (p mod 2 =? 0) && accessible S64 (p-8) v &&
  (Z.land (read v (p-8)) special_type_mask =? 0) && (r_end obj mod 8 =? 0) &&
  every p (r_end obj) (fun x => (bytes v x =? m_bytes m x) && (0 <=? m_bytes m x) &&
    (m_bytes m x <? 256) && mapped v x &&
    (if (x mod 8 =? 0) && (x+8 <=? r_end obj) then slot_ok ks m v b x else true)).

Lemma data_sound ks m v b obj : data_ok ks m v b obj = true ->
  header_at (set_reg S64 RCX (addr b) v) (addr b) obj (ro v b) /\
  r_end obj mod 8 = 0 /\
  (forall x, addr b <= x < r_end obj -> bytes v x = m_bytes m x /\
    0 <= m_bytes m x < 256 /\ mapped v x = true) /\
  forall a, pointer_position (addr b) obj a ->
    shadow_on (keep ks) m (ro v) v (arr v b) (addr b) a /\
    (arr v b <> 0 -> read v (arr v b+(a-addr b)) mod 2 = 0).
Proof.
  unfold data_ok. rewrite !andb_true_iff,!Z.leb_le,!Z.ltb_lt,!Z.eqb_eq,negb_true_iff.
  intros [[[[[[[[[[[L U] M] V] F] B] Life] Even] A] T] End] All].
  split.
  - constructor; try assumption; try reflexivity.
    + rewrite get_set_reg_same by lia. apply wrap_small. change (0 <= addr b < 2^64). lia.
    + split; assumption.
    + rewrite Life. exact B.
    + unfold live_bit in Life. intro E. rewrite E in Life. discriminate.
  - split; [exact End|]. split.
    + intros x R. pose proof (at_byte _ _ _ All x R) as H.
      rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in H. tauto.
    + intros a (Lo & Hi & Al). apply slot. pose proof (at_byte _ _ _ All a ltac:(lia)) as H.
      apply andb_true_iff in H as [_ H]. rewrite Al,Z.eqb_refl,(proj2 (Z.leb_le _ _) Hi) in H. exact H.
Qed.

Definition apart p q a b := (q <=? a) || (b <=? p).
Lemma separated p q a b : apart p q a b = true -> q <= a \/ b <= p.
Proof. unfold apart. now rewrite orb_true_iff,!Z.leb_le. Qed.
Definition region_test m b (f : region -> bool) :=
  match object_region b (m_regions m) with Some obj => f obj | None => false end.
Definition pairs v b obj d other := let a := arr v b in let h := arr v d in
  let u := Z.max (addr b) (r_end obj) in let z := Z.max (addr d) (r_end other) in
  (oid_eqb b d || apart (addr b-16) u (addr d-16) z) &&
  ((a =? 0) || (apart a (a+(r_end obj-addr b)) (addr d-16) z &&
    (oid_eqb b d || (h =? 0) || apart a (a+(r_end obj-addr b)) h (h+(r_end other-addr d))))).
Definition special_ok v k i := let p := addr i in
  (16 <=? p) && (p <? 2^48) && accessible S64 (p-16) v && (read v (p-16) =? p) &&
  accessible S64 (p-8) v && (p mod 16 =? 0) &&
  (special_kind_eqb k DlHandle || (header_target v p =? p)) &&
  (Z.land (read v (p-8)) special_type_mask =? special_type k * 2^55).
Definition clear v i b obj := let p := addr i in let a := arr v b in
  apart (p-16) p (addr b-16) (Z.max (addr b) (r_end obj)) &&
  ((a =? 0) || apart (p-16) p a (a+(r_end obj-addr b))).
Definition heap_ok ks m v :=
  forallb (fun b => region_test m b (fun obj => data_ok ks m v b obj &&
    forallb (fun d => region_test m d (pairs v b obj d)) (fst ks))) (fst ks) &&
  forallb (fun '(k,i) => special_ok v k i &&
    forallb (fun '(h,j) => negb (addr i =? addr j) || (special_kind_eqb k h && oid_eqb i j)) (snd ks) &&
    forallb (fun b => region_test m b (clear v i b)) (fst ks)) (snd ks).

Theorem heap_sound ks m v : heap_ok ks m v = true -> heap_on (keep ks) m (ro v) (arr v) v.
Proof.
  unfold heap_ok. rewrite andb_true_iff,!forallb_forall. intros [Data Specials].
  assert (Row : forall b obj, keep ks b -> object_region b (m_regions m) = Some obj ->
    data_ok ks m v b obj = true /\ forall d other, keep ks d ->
    object_region d (m_regions m) = Some other -> pairs v b obj d other = true).
  { intros b obj B F. specialize (Data b B). unfold region_test in Data. rewrite F in Data.
    rewrite andb_true_iff,forallb_forall in Data. split; [tauto|].
    intros d other D G. specialize (proj2 Data d D) as H. now rewrite G in H. }
  pose (Facts := fun b obj B F => data_sound _ _ _ _ _ (proj1 (Row b obj B F))).
  assert (NoneBox : forall b a q, keep ks b -> ~ box_at m (arr v) v b a q).
  { intros b a q B (obj & F & P & NZ & Al & E).
    destruct (Facts b obj B F) as (_ & _ & _ & Slots).
    pose proof (proj2 (Slots a P) NZ) as Even. unfold read in Even. rewrite E in Even.
    apply Z.mod_divide in Al,Even; try lia. destruct Al,Even. lia. }
  constructor.
  - intros b obj B F. exact (proj1 (Facts b obj B F)).
  - intros b obj d other B D F G Ne. pose proof (proj2 (Row b obj B F) d other D G) as H.
    unfold pairs in H. rewrite andb_true_iff,orb_true_iff,oid_eqb_eq in H.
    apply separated. tauto.
  - intros b obj B F x X. destruct (Facts b obj B F) as (_ & _ & Bytes & _). specialize (Bytes x X). tauto.
  - intros b obj B F x X. destruct (Facts b obj B F) as (_ & _ & Bytes & _). specialize (Bytes x X). tauto.
  - intros b obj B F. split; [exact (aux_mapped _ _ _ _ (proj1 (Facts b obj B F)))|reflexivity].
  - intros b obj B F x [NZ R] d other D G. pose proof (proj2 (Row b obj B F) d other D G) as H.
    unfold pairs in H. rewrite andb_true_iff,!orb_true_iff,andb_true_iff,!orb_true_iff,!oid_eqb_eq,!Z.eqb_eq in H.
    destruct H as [_ [Bad|[A C]]]; [contradiction|]. apply separated in A.
    split; [lia|]. intros Ne [NZ' R']. destruct C as [[Bad|Bad]|C]; try contradiction.
    apply separated in C. lia.
  - intros b obj B F a P. destruct (Facts b obj B F) as (_ & _ & _ & S). exact (proj1 (S a P)).
  - intros b obj B F _. exact (proj1 (proj2 (Facts b obj B F))).
  - intros b a q B Box. contradiction (NoneBox b a q B).
  - intros k i I. specialize (Specials (k,i) I). cbn beta iota in Specials.
    apply andb_true_iff in Specials as [H _]. apply andb_true_iff in H as [H _].
    unfold special_ok in H. rewrite !andb_true_iff,orb_true_iff,special_kind_eqb_eq,!Z.eqb_eq,Z.leb_le,Z.ltb_lt in H.
    unfold handle_header,read in *. tauto.
  - intros k i h j I J E. specialize (Specials (k,i) I). cbn beta iota in Specials.
    apply andb_true_iff in Specials as [H _]. apply andb_true_iff in H as [_ H].
    rewrite forallb_forall in H. specialize (H (h,j) J). cbn beta iota in H.
    rewrite E,Z.eqb_refl in H. change (special_kind_eqb k h && oid_eqb i j = true) in H.
    now rewrite andb_true_iff,special_kind_eqb_eq,oid_eqb_eq in H.
  - intros x (k & i & I & X) b obj B F. specialize (Specials (k,i) I). cbn beta iota in Specials.
    apply andb_true_iff in Specials as [_ H]. rewrite forallb_forall in H. specialize (H b B).
    unfold region_test in H. rewrite F in H. unfold clear in H.
    rewrite andb_true_iff,orb_true_iff,Z.eqb_eq in H. destruct H as [A C]. apply separated in A.
    split; [lia|]. split.
    + intros [NZ R]. destruct C as [Bad|C]; [contradiction|]. apply separated in C. lia.
    + intros a q Box. contradiction (NoneBox b a q B).
Qed.

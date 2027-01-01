(** A caller expects its named locals to survive a call. A return
    invalidates only the locals of the returning [[frame]], and the
    concrete deallocator rejects stack objects. Neither operation
    touches the caller's bytes or their [[aux]] entries.

    A store needs a different argument. A fresh local occupies bytes
    outside all other objects. A callee that cannot obtain the local's
    [[capability]] cannot write those bytes through another pointer. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Ops Semantics Machine ExternalCalls.
From Backend Require Import SelectOutside OpenIR SelectFootprint Amd64NativeHeap Amd64Checks.
Import ListNotations.
Local Open Scope Z_scope.

Definition unchanged b m t := object_region b (m_regions t) = object_region b (m_regions m) /\
  m_bytes t = m_bytes m /\ m_aux t = m_aux m.

Lemma return_other ls b m t : ~ In (Some b) (map snd ls) ->
  invalidate_locals ls m = Some t -> unchanged b m t.
Proof.
  unfold invalidate_locals. revert m. induction ls as [|[x [base|]] ls IH]; simpl; intros m Apart H.
  - injection H as <-. repeat split.
  - destruct (object_region base (m_regions m)) as [reg|] eqn:Er; simpl in H;
      [|rewrite fold_left_none in H; discriminate].
    destruct (r_kind reg), (r_life reg); simpl in H; try (rewrite fold_left_none in H; discriminate).
    destruct (replace_region base _ (m_regions m)) as [rs|] eqn:Ers; simpl in H;
      [|rewrite fold_left_none in H; discriminate].
    destruct (IH _ ltac:(tauto) H) as (Lookup & Bytes & Aux). split; [|now split].
    rewrite Lookup. cbn [m_regions]. rewrite (object_region_replace _ _ _ _ b Ers eq_refl).
    destruct (oid_eqb b base) eqn:Eq; [apply oid_eqb_eq in Eq; subst; exfalso; auto|reflexivity].
  - apply (IH m); tauto.
Qed.

Lemma free_stack x m r t b obj : object_region b (m_regions m) = Some obj -> r_kind obj = Stack ->
  free_res x m = Some (r,t) -> unchanged b m t.
Proof.
  intros Found Kind Free. destruct (free_res_frees _ _ _ _ Free) as [->|(d & o & At & Heap & _ & Repl & Rest)].
  - repeat split.
  - split; [|exact Rest]. rewrite (object_region_replace _ _ _ _ b Repl eq_refl).
    destruct (oid_eqb b d) eqn:Eq; [apply oid_eqb_eq in Eq; subst; congruence|reflexivity].
Qed.

(** An address belongs exclusively to one object when no other visible
    region contains it. The old regions need not be pairwise disjoint. *)
Definition exclusive m b x := in_object m x /\ forall d r, object_region d (m_regions m) = Some r ->
  addr d <= x < r_end r -> d = b.

(** A local cannot displace a live object. Conversely, no allocation
    can displace a live local. In both cases the old bytes survive. *)
Lemma outside_grant m q b i r x : fresh m q b -> object_region i (m_regions m) = Some r ->
  r_life r = Live -> (req_kind q = Stack \/ r_kind r = Stack) -> addr i <= x < r_end r ->
  (b <=? x) && (x <? b + req_extent q) = false.
Proof.
  intros (_ & _ & _ & Apart) F Life StackObj Range. destruct (_ && _) eqn:Inside; auto.
  rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside.
  assert (Hit : collision q b r = true).
  { unfold collision,r_base. rewrite (proj1 (lookup_id _ _ _ F)),orb_true_iff,andb_true_iff,!Z.ltb_lt. right. lia. }
  specialize (Apart _ _ F Life Hit). unfold victim in Apart.
  destruct StackObj as [A|A]; rewrite A in Apart; [discriminate|destruct (req_kind q); discriminate].
Qed.

Lemma new_byte m n b x : freed_empty (m_regions m) -> fresh m (local_req n) b ->
  b <= x < b + n -> exclusive (allocated m (local_req n) b) (new_id m b) x.
Proof.
  intros Empty Fresh Range. split.
  - exists (new_id m b), (mkRegion (new_id m b) (b + n) Stack Live). cbn [allocated m_regions object_region r_id]. now rewrite oid_eqb_refl.
  - intros d r Found Inside. cbn [allocated m_regions object_region r_id] in Found. destruct (oid_eqb (new_id m b) d) eqn:Eq; [apply oid_eqb_eq in Eq; auto|].
    rewrite lookup_retire in Found. destruct (object_region d _) as [s|] eqn:F; [|discriminate]. injection Found as <-.
    change (addr d <= x < r_end s) in Inside. destruct (r_life s) eqn:L; [|specialize (Empty _ _ F L); lia].
    pose proof (outside_grant _ _ _ _ _ _ Fresh F L (or_introl eq_refl) Inside) as Out.
    cbn [req_extent local_req] in Out. rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in Out. lia.
Qed.

Lemma old_byte m q d b r x : fresh m q d -> object_region b (m_regions m) = Some r ->
  r_kind r = Stack -> r_life r = Live -> exclusive m b x ->
  exclusive (allocated m q d) b x /\ m_bytes (allocated m q d) x = m_bytes m x /\ m_aux (allocated m q d) x = m_aux m x.
Proof.
  intros Fresh F Kind Life [(p & obj & At & Inside) Only]. specialize (Only p obj At Inside) as E. subst p.
  rewrite F in At. injection At as <-. pose proof (outside_grant _ _ _ _ _ _ Fresh F Life (or_intror Kind) Inside) as Out.
  split; [|cbn [allocated m_bytes m_aux]; rewrite Out; now split]. split.
  - exists b,r. rewrite (lookup_old _ _ _ _ _ F). unfold retire,victim. rewrite Kind. destruct (req_kind q); auto.
  - intros a s Found Range. cbn [allocated m_regions object_region r_id] in Found. destruct (oid_eqb (new_id m d) a) eqn:Eq.
    + apply oid_eqb_eq in Eq. subst a. injection Found as <-. cbn [r_end addr new_id] in Range.
      rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in Out. lia.
    + rewrite lookup_retire in Found. destruct (object_region a _) as [u|] eqn:U; [|discriminate]. injection Found as <-.
      unfold retire in Range. destruct (victim _ _ _) in Range; [|exact (Only _ _ U Range)].
      cbn [r_end] in Range. unfold r_base in Range. rewrite (proj1 (lookup_id _ _ _ U)) in Range. lia.
Qed.

(** A successful write to this byte must use the object's own writable
    capability. An integer with the same address does not suffice. *)
Lemma write_owner m b x a c n al : exclusive m b x -> access_res m a c n Write al = Some ok ->
  a <= x < a + n -> c = Obj b.
Proof.
  intros [_ Only] Access Inside. destruct c as [|d|d| | | | ]; try discriminate;
    unfold access_res,cap_access_res in Access;
    destruct (object_region d (m_regions m)) as [r|] eqn:At; try discriminate;
    destruct (_ && _) eqn:Range; try discriminate.
  rewrite andb_true_iff,!Z.leb_le in Range. f_equal. apply (Only _ _ At). lia.
Qed.

Lemma store_other w m a c v t b x : exclusive m b x -> c <> Obj b -> store_res w m a c v = Some (ok,t) ->
  m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x.
Proof.
  intros Owner Other Store. destruct w,v; cbn [store_res] in Store; try discriminate;
    match type of Store with context [access_res _ _ _ ?n _ ?al] =>
      destruct (access_res m a c n Write al) as [[[]| |]|] eqn:Access; try discriminate;
      assert (Apart : ~ a <= x < a+n) by (intro Inside; apply Other; eapply write_owner; eassumption)
    end; injection Store as <-; cbn [m_bytes m_aux store_bytes store_aux].
  all: destruct (_ && _) eqn:Test; [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Test; tauto|]; try now split.
  destruct (Z.eqb_spec x a); [cbn in Apart; lia|now split].
Qed.

(** An import can follow a pointer from an argument or a global into
    another object. Every readable pointer slot of a retained object
    gives it another retained object or a pointer it cannot follow. *)
Definition visible (K : oid -> Prop) m c := forall d r, (c = Obj d \/ c = Ro d) ->
  object_region d (m_regions m) = Some r -> r_life r = Live -> K d.

Lemma visible_lower K m ro v lw c : lower_on K m ro v lw c -> visible K m c.
Proof.
  intros [[[Root Keep]|(p & obj & At & Dead & _ & Eq & _)]|[(n & Eq & _)|[(opaque & Eq & _)|(k & i & Eq & _)]]] d r Cap Found LiveNow.
  - destruct Root; [destruct Cap; discriminate|]. destruct Keep as [Bad|(i & Eq & Kept)];
      unfold object_cap in *; destruct (ro base); try destruct (ro i); destruct Cap; congruence.
  - unfold object_cap in Eq. destruct (ro p); destruct Cap; congruence.
  - destruct Cap; congruence.
  - destruct Cap; congruence.
  - destruct Cap; congruence.
Qed.

Lemma visible_supplied xs globals K m ro arrays v c : heap_on K m ro arrays v -> freed_empty (m_regions m) ->
  (forall p, In (WPtr p) xs -> visible K m (ptr_cap p)) ->
  (forall p, In p globals -> visible K m (ptr_cap p)) ->
  supplied xs globals m c -> visible K m c.
Proof.
  intros Heap Empty Args Globals Reach. induction Reach as [p A|p G|c a From IH Access]; auto.
  destruct c as [|d|d| | | | ]; try discriminate;
    unfold access_res,cap_access_res in Access;
    destruct (object_region d (m_regions m)) as [r|] eqn:At; try discriminate;
    destruct (_ && _) eqn:Range; try discriminate;
    rewrite andb_true_iff,!Z.leb_le in Range;
    assert (LiveNow : r_life r = Live) by (destruct (r_life r) eqn:L; [reflexivity|specialize (Empty _ _ At L); lia]);
    specialize (IH d r ltac:(auto) At LiveNow);
    unfold readonly_access_res,aligned_res in Access;
    destruct (Z.eqb_spec (a mod 8) 0); try discriminate;
    pose proof (shadows_on _ _ _ _ _ Heap _ _ IH At a ltac:(repeat split; tauto)) as Slot;
    unfold shadow_on,aux_at in Slot.
  all: destruct (arrays d =? 0); [rewrite (proj1 Slot); intros ? ? [Bad|Bad]; discriminate|].
  all: destruct Slot as (_ & _ & _ & _ & _ & Lower); now apply (visible_lower _ _ _ _ _ _ Lower).
Qed.

(** An import may allocate new heap objects before it writes to its
    arguments. None of the new objects can cover the caller's byte. *)
Lemma grow_other m born t b r x : grows m born t -> object_region b (m_regions m) = Some r ->
  r_kind r = Stack -> r_life r = Live -> exclusive m b x ->
  object_region b (m_regions t) = Some r /\ exclusive t b x /\ m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x.
Proof.
  intro Grow. induction Grow as [m|m al size d ds t q Size Fresh End More IH]; intros F Kind Life Own.
  - auto.
  - destruct (old_byte _ _ _ _ _ _ Fresh F Kind Life Own) as (Ex & Bytes & Aux).
    rewrite <- Bytes, <- Aux. apply IH; auto. rewrite (lookup_old _ _ _ _ _ F). unfold retire,victim. now rewrite Kind.
Qed.

Theorem import_other ge site xs m o t K ro arrays v b r x :
  heap_on K m ro arrays v -> freed_empty (m_regions m) ->
  (forall p, In (WPtr p) xs -> visible K m (ptr_cap p)) ->
  (forall p, In p (map snd (ge_globals ge)) -> visible K m (ptr_cap p)) ->
  object_region b (m_regions m) = Some r -> r_kind r = Stack -> r_life r = Live ->
  ~ K b -> exclusive m b x -> E_safe ge site xs m o t ->
  m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x.
Proof.
  intros Heap Empty Args Globals Found StackObj LiveNow Hidden Own
    (born & extended & src & wr & rel & ys & Grow & Offered & _ & (_ & _ & Writes & _) & _).
  destruct (grow_other _ _ _ _ _ _ Grow Found StackObj LiveNow Own) as (Same & Still & Bytes & Aux).
  rewrite <- Bytes, <- Aux. apply Writes.
  intros [(s & Member & (_ & d & obj & Eq & At & _ & Access) & Range)|
          (d & obj & _ & At & Kind & _ & Range)].
  - pose proof (write_owner _ _ _ _ _ _ _ Still Access Range) as Owner.
    pose proof (Offered s (in_or_app _ _ _ (or_intror Member))) as Source.
    apply Hidden. apply (visible_supplied _ _ _ _ _ _ _ _ Heap Empty Args Globals Source b r); auto.
    left. now rewrite Eq,Owner.
  - pose proof (proj2 Still _ _ At Range) as Eq. subst d.
    congruence.
Qed.

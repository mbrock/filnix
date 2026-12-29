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

Lemma new_byte m q b x : fresh m q b -> b <= x < b + req_extent q -> exclusive (allocated m q b) (new_id m b) x.
Proof.
  intros (_ & _ & _ & _ & Apart & _) Range. split.
  - exists (new_id m b), (mkRegion (new_id m b) (b + req_extent q) (req_kind q) Live). cbn [allocated m_regions object_region r_id]. now rewrite oid_eqb_refl.
  - intros d r Found Inside. cbn [allocated m_regions object_region r_id] in Found. destruct (oid_eqb (new_id m b) d) eqn:Eq; [apply oid_eqb_eq in Eq; auto|].
    exfalso. apply (Apart _ _ Found). lia.
Qed.

Lemma old_byte m q d b x : fresh m q d -> exclusive m b x -> exclusive (allocated m q d) b x.
Proof.
  intros (_ & _ & _ & Free & Apart & _) [(p & obj & At & Inside) Only]. split.
  - exists p,obj. cbn [allocated m_regions object_region r_id]. destruct (oid_eqb (new_id m d) p) eqn:Eq; [apply oid_eqb_eq in Eq; pose proof (unused_id m d Free); congruence|auto].
  - intros a r Found Range. cbn [allocated m_regions object_region r_id] in Found. destruct (oid_eqb (new_id m d) a) eqn:Eq.
    + apply oid_eqb_eq in Eq. subst a. injection Found as <-. cbn [r_end addr new_id] in Range. exfalso. apply (Apart _ _ At). lia.
    + now apply (Only _ _ Found).
Qed.

(** A successful write to this byte must use the object's own writable
    capability. An integer with the same address does not suffice. *)
Lemma write_owner m b x a c n al : exclusive m b x -> access_res m a c n Write al = Some ok ->
  a <= x < a + n -> c = Obj b.
Proof.
  intros [_ Only] Access Inside. destruct c as [|d|d| |]; try discriminate;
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
  intros [[[Root Keep]|(p & obj & At & Dead & _ & Eq & _)]|(n & Eq & _)] d r Cap Found LiveNow.
  - destruct Root; [destruct Cap; discriminate|]. destruct Keep as [Bad|(i & Eq & Kept)];
      unfold object_cap in *; destruct (ro base); try destruct (ro i); destruct Cap; congruence.
  - unfold object_cap in Eq. destruct (ro p); destruct Cap; congruence.
  - destruct Cap; congruence.
Qed.

Lemma visible_supplied xs globals K m ro arrays v c : heap_on K m ro arrays v -> freed_empty (m_regions m) ->
  (forall p, In (WPtr p) xs -> visible K m (ptr_cap p)) ->
  (forall p, In p globals -> visible K m (ptr_cap p)) ->
  supplied xs globals m c -> visible K m c.
Proof.
  intros Heap Empty Args Globals Reach. induction Reach as [p A|p G|c a From IH Access]; auto.
  destruct c as [|d|d| |]; try discriminate;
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
  all: destruct (arrays d =? 0); [rewrite Slot; intros ? ? [Bad|Bad]; discriminate|].
  all: destruct Slot as (_ & _ & _ & _ & Lower); now apply (visible_lower _ _ _ _ _ _ Lower).
Qed.

(** An import may allocate new heap objects before it writes to its
    arguments. None of the new objects can cover the caller's byte. *)
Lemma grow_other m born t b x : grows m born t -> exclusive m b x ->
  exclusive t b x /\ m_bytes t = m_bytes m /\ m_aux t = m_aux m.
Proof.
  intro Grow. induction Grow as [m|m al size d ds t q Size Fresh End More IH]; intro Own.
  - split; [exact Own|now split].
  - exact (IH (old_byte _ _ _ _ _ Fresh Own)).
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
  destruct (grow_other _ _ _ _ _ Grow Own) as (Still & Bytes & Aux).
  rewrite <- Bytes, <- Aux. apply Writes.
  intros [(s & Member & (_ & d & obj & Eq & At & _ & Access) & Range)|
          (d & obj & _ & At & Kind & _ & Range)].
  - pose proof (write_owner _ _ _ _ _ _ _ Still Access Range) as Owner.
    pose proof (Offered s (in_or_app _ _ _ (or_intror Member))) as Source.
    apply Hidden. apply (visible_supplied _ _ _ _ _ _ _ _ Heap Empty Args Globals Source b r); auto.
    left. now rewrite Eq,Owner.
  - pose proof (proj2 Still _ _ At Range) as Eq. subst d.
    assert (Same : object_region b (m_regions extended) = Some r).
    { clear -Grow Found. induction Grow as [m|m al size base ds t q Size Fresh End More IH]; [assumption|].
      apply IH. cbn [allocated m_regions object_region r_id]. destruct (oid_eqb (new_id m base) b) eqn:Eq; [apply oid_eqb_eq in Eq; destruct Fresh as (_ & _ & _ & Free & _); pose proof (unused_id m base Free); congruence|assumption]. }
    congruence.
Qed.

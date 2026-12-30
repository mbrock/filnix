(** Each [[frame]] borrows space for its locals. We track every prefix
    that was free on entry, including padding between objects. When
    the frame returns, the caller can reuse the whole prefix. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Machine Identity Dominance.
Import ListNotations.
Local Open Scope Z_scope.

(** Popping a frame leaves one empty entry for each of its locals.
    A successful pop is enough. We need no assumption about the layout
    of the caller's stack or about the uniqueness of local names. *)
Lemma popped ls m t i : invalidate_locals ls m = Some t -> In (Some i) (map snd ls) ->
  object_region i (m_regions t) = Some (mkRegion i (addr i) Stack Freed).
Proof.
  unfold invalidate_locals. revert m. induction ls as [|[x [b|]] ls IH]; simpl; intros m H Member.
  - contradiction.
  - destruct (object_region b (m_regions m)) as [r|] eqn:F; simpl in H; [|rewrite fold_left_none in H; discriminate].
    destruct (r_kind r),(r_life r); simpl in H; try (rewrite fold_left_none in H; discriminate).
    destruct (replace_region b _ (m_regions m)) as [rs|] eqn:R; simpl in H; [|rewrite fold_left_none in H; discriminate].
    destruct Member as [Eq|Tail]; [|eapply IH; eassumption]. injection Eq as ->.
    assert (At : object_region i rs = Some (mkRegion i (addr i) Stack Freed)).
    { now rewrite (object_region_replace _ _ _ _ _ R eq_refl),oid_eqb_refl. }
    destruct (kept_ids_persists _ _ (invalidate_locals_kept ls _ _ H) (invalidate_locals_ids ls _ _ H) i _ At);
      assumption.
  - destruct Member as [Bad|Tail]; [discriminate|eapply IH; eassumption].
Qed.
From Backend Require Import SelectLocalSpace SelectRuntime SelectTerms.
Definition reserved lo hi n m (ls : list (name * option oid)) :=
  0 < lo /\ lo mod 16 = 0 /\ lo+n <= hi /\ hi <= 2^48 /\
  forall x, lo <= x < lo+n -> forall i r, object_region i (m_regions m) = Some r ->
    r_life r = Live -> In (Some i) (map snd ls) \/ x < addr i \/ (addr i < x /\ r_end r <= x).

Lemma initially lo hi n m : room (lo,hi) m n -> reserved lo hi n m [].
Proof. intros (P & A & H & B & R). repeat split; auto. Qed.

Lemma install lo hi n m ls x size base : reserved lo hi n m ls ->
  reserved lo hi n (allocated m (local_req size) base) ((x,Some (new_id m base))::ls).
Proof.
  intros (P & A & H & B & R). repeat split; auto. intros a Range i r F Life.
  cbn [allocated m_regions object_region r_id] in F.
  destruct (oid_eqb (new_id m base) i) eqn:E.
  - apply oid_eqb_eq in E. subst i. left. now left.
  - rewrite lookup_retire in F. destruct (object_region i _) as [s|] eqn:At; [|discriminate].
    injection F as <-. destruct (R _ Range _ _ At Life) as [Member|Out]; [left; now right|now right].
Qed.

Theorem restore lo hi n m ls t : reserved lo hi n m ls ->
  invalidate_locals ls m = Some t -> room (lo,hi) t n.
Proof.
  intros (P & A & H & B & R) Pop. repeat split; auto. intros a Range i r F Life.
  destruct (proj1 (invalidate_locals_kept _ _ _ Pop) _ _ F) as (old & Was & [->|[_ ->]]); [|discriminate].
  destruct (R _ Range _ _ Was Life) as [Member|Out]; [|exact Out].
  rewrite (popped _ _ _ _ Pop Member) in F. injection F as <-. discriminate.
Qed.

Lemma install_frame lo hi n m ls x size base : reserved lo hi n m ls -> lookup x ls = Some None ->
  (forall y b, In (y,Some b) ls -> lookup y ls = Some (Some b)) ->
  reserved lo hi n (allocated m (local_req size) base) (put x (Some (new_id m base)) ls).
Proof.
  intros S Unset Names. destruct (install _ _ _ _ _ x size base S) as (P & A & H & F & C).
  repeat split; try assumption. intros a Range i r Found LiveR.
  destruct (C _ Range _ _ Found LiveR) as [[New|Member]|Out]; [left; now left| |now right].
  apply in_map_iff in Member as ([y v] & Eq & At). cbn in Eq. subst v.
  left. right. apply in_map_iff. exists (y,Some i). split; [reflexivity|]. apply filter_In.
  split; [exact At|]. cbn. apply negb_true_iff. apply name_eqb_false. intro Eq. subst y.
  now rewrite (Names _ _ At) in Unset.
Qed.

(** The caller chooses how much space to use. The callee must return
    every prefix that the caller could have reserved. *)
Definition base_spare w c ls m := 2^47 <= fst (local_space w) -> stable w -> forall n, 0 <= n ->
  room (local_space w) (call_memory c) n ->
  reserved (fst (local_space w)) (snd (local_space w)) n m ls.

Definition spare w c ls m := 2^47 <= fst (local_space w) -> stable w -> forall lo n,
  fst (local_space w) <= lo -> 0 <= n -> room (lo,snd (local_space w)) (call_memory c) n ->
  reserved lo (snd (local_space w)) n m ls.

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime ExternalCalls.
From Backend Require Import SelectLocalSpace SelectRuntime OpenIR.
Local Open Scope Z_scope.

Lemma library_reserved ge site xs m o t lo hi n old : E_safe ge site xs m o t ->
  2^47 <= lo -> reserved lo hi n m old -> reserved lo hi n t old.
Proof.
  intros (born & u & sources & writes & releases & ys & Grow & _ & _ & Effect & _) High Before.
  assert (After : reserved lo hi n u old).
  { clear Effect. induction Grow as [m|m al size b bs u q Size Fresh [Base End] More IH]; [exact Before|].
    destruct Before as (P & A & Bound & Limit & Clear). apply IH. repeat split; try assumption.
    intros x Range i r Found Life. cbn [allocated m_regions object_region r_id] in Found.
    destruct (oid_eqb (new_id m b) i) eqn:E.
    - apply oid_eqb_eq in E. subst i. injection Found as <-. right. right.
      change (b < x /\ b + req_extent q <= x). lia.
    - rewrite lookup_retire in Found. destruct (object_region i _) as [s|] eqn:At; [|discriminate].
      injection Found as <-. unfold retire in *. destruct (victim q b s); [discriminate|exact (Clear x Range i s At Life)]. }
  destruct After as (P & A & Bound & Limit & Clear). repeat split; try assumption.
  intros x Range i r Found Life.
  destruct (proj1 (local_effect_kept _ _ _ _ _ _ Effect) _ _ Found) as (s & At & [->|[_ ->]]);
    [exact (Clear x Range i s At Life)|discriminate].
Qed.
Lemma pop_spare w c child older m t : spare w c (child ++ older) m ->
  invalidate_locals child m = Some t -> spare w c older t.
Proof.
  intros Before Pop High Stable lo n Start N Room.
  destruct (Before High Stable lo n Start N Room) as (P & A & H & B & Clear).
  repeat split; try assumption. intros x Range i r Found Life.
  destruct (proj1 (invalidate_locals_kept _ _ _ Pop) _ _ Found) as (old & Was & [->|[_ ->]]); [|discriminate].
  destruct (Clear _ Range _ _ Was Life) as [Member|Out]; [|now right].
  rewrite map_app,in_app_iff in Member. destruct Member as [Last|Keep]; [|now left].
  rewrite (popped _ _ _ _ Pop Last) in Found. injection Found as <-. discriminate.
Qed.

Lemma install_spare w c ls older m x size base : spare w c (ls ++ older) m ->
  lookup x ls = Some None -> (forall y b, In (y,Some b) ls -> lookup y ls = Some (Some b)) ->
  spare w c (put x (Some (new_id m base)) ls ++ older) (allocated m (local_req size) base).
Proof.
  intros Before NoneYet Names High Stable lo n Start N Room.
  destruct (install _ _ _ _ _ x size base (Before High Stable lo n Start N Room)) as (P & A & H & B & Clear).
  repeat split; try assumption. intros a Range i r Found Life.
  destruct (Clear _ Range _ _ Found Life) as [[New|Member]|Out]; [left; now left| |now right].
  left. rewrite map_app,in_app_iff in Member |- *. destruct Member as [Own|Other]; [left|now right].
  apply in_map_iff in Own as ([y v] & Eq & At). cbn in Eq. subst v.
  right. apply in_map_iff. exists (y,Some i). split; [reflexivity|]. apply filter_In.
  split; [exact At|]. cbn. apply negb_true_iff. apply name_eqb_false. intro Eq. subst y.
  now rewrite (Names _ _ At) in NoneYet.
Qed.

Lemma free_spare w c ls m t : spare w c ls m -> lifetime_step m t -> spare w c ls t.
Proof.
  intros Before Step High Stable lo n Start N Room.
  destruct (Before High Stable lo n Start N Room) as (P & A & H & B & Clear).
  repeat split; try assumption. intros x Range i r Found Life.
  destruct (Step _ _ Found) as (old & Was & [->|(_ & _ & ->)]);
    [exact (Clear x Range i old Was Life)|discriminate].
Qed.

Lemma start w c ls : base_spare w c ls (call_memory c).
Proof.
  intros _ S n N Room. rewrite (surjective_pairing (local_space w)) in Room.
  destruct Room as (P & A & B & H & C). repeat split; auto.
Qed.

Lemma refund w c ls m t : base_spare w c ls m -> invalidate_locals ls m = Some t ->
  preserves w (call_memory c) t.
Proof.
  intros Bank Pop High S n N R. rewrite (surjective_pairing (local_space w)).
  exact (restore _ _ _ _ _ _ (Bank High S n N R) Pop).
Qed.

Lemma resume w c m ls : preserves w (call_memory c) m -> base_spare w c ls m.
Proof.
  intros Keep High S n N R. specialize (Keep High S n N R). rewrite (surjective_pairing (local_space w)) in Keep.
  destruct Keep as (P & A & B & H & C). repeat split; auto.
Qed.

Lemma change w c ls m t : spare w c ls m -> m_regions t = m_regions m -> spare w c ls t.
Proof. unfold spare,reserved. intros B Eq. now rewrite Eq. Qed.

Lemma chain w m t u : preserves w m t -> preserves w t u -> preserves w m u.
Proof. intros A B H S n N R. exact (B H S n N (A H S n N R)). Qed.

Lemma freeing w m t : lifetime_step m t -> preserves w m t.
Proof.
  intros Step _ _ n _ Room. destruct (local_space w) as [lo hi].
  destruct Room as (P & A & B & H & Clear). repeat split; try assumption.
  intros x Range i r Found Life.
  destruct (Step _ _ Found) as (old & Was & [->|(_ & _ & ->)]);
    [exact (Clear x Range i old Was Life)|discriminate].
Qed.

(** The two histories can assign different generations to the grant.
    Both place the new object at the same address with the same size. *)
Lemma after_grant lo hi n m ls alt q base : reserved lo hi n m ls ->
  room (lo,hi) (allocated alt q base) n -> reserved lo hi n (allocated m q base) ls.
Proof.
  intros (A & B & C & D & Clean) (_ & _ & _ & _ & Free). repeat split; try assumption.
  intros x Range i r Found LiveR. cbn [allocated m_regions object_region r_id] in Found.
  destruct (oid_eqb (new_id m base) i) eqn:E.
  - apply oid_eqb_eq in E. subst i. injection Found as <-. right.
    exact (Free x Range (new_id alt base) (mkRegion (new_id alt base) (base + req_extent q) (req_kind q) Live)
      ltac:(cbn [allocated m_regions object_region r_id]; now rewrite oid_eqb_refl) eq_refl).
  - rewrite lookup_retire in Found. destruct (object_region i (m_regions m)) as [s|] eqn:F; [|discriminate].
    injection Found as <-. unfold retire in *. destruct (victim q base s); [discriminate|exact (Clean x Range i s F LiveR)].
Qed.

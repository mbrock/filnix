(** A caller may need space for more local objects after a call.
    The callee can use that space while its own [[frame]] is active.
    We show how to recover the caller's reservation when the callee
    releases its locals. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Machine Identity.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow SelectFootprint SelectTerms SelectRuntime
  SelectLocalSpace SelectBank SelectReserved SelectLocalReserve.
From Backend Require SelectAllocate.
Import ListNotations.
Local Open Scope Z_scope.
Local Abbreviation slots := (list (name * option oid)).

Section Reservations.
Variable w : world.

(** Each reservation survives except for the space occupied by the
    listed locals. A completed call leaves no such exceptions. *)
Definition carry (m t : Memory.mem) (own : slots) := persists m t /\
  forall c ls, local_rows w m ls -> spare w c ls m -> spare w c (own ++ ls) t.
Definition paid m t := carry m t [].

Lemma start m : paid m m.
Proof. split; [apply persists_refl|intros; assumption]. Qed.

(** A name in the caller's list may have no object yet. We keep only
    objects that already existed when the caller entered. *)
Definition present m (p : name * option oid) := match snd p with
  | Some b => match object_region b (m_regions m) with Some _ => true | _ => false end
  | _ => false end.

Lemma member m (ls : slots) b : In (Some b) (map snd (filter (present m) ls)) <->
  In (Some b) (map snd ls) /\ exists r, object_region b (m_regions m) = Some r.
Proof.
  rewrite !in_map_iff. split.
  - intros (p & Eq & Hit). apply filter_In in Hit as (InP & Ok). split; [now exists p|].
    unfold present in Ok. rewrite Eq in Ok. destruct (object_region _ _); [eauto|discriminate].
  - intros [(p & Eq & Hit) [r At]]. exists p. split; [exact Eq|]. apply filter_In. split; [exact Hit|].
    unfold present. now rewrite Eq,At.
Qed.

Lemma narrow c ls m : spare w c ls m -> spare w c (filter (present m) ls) m.
Proof.
  intros Bank High Stable lo n Start N R. destruct (Bank High Stable lo n Start N R) as (P & A & B & D & Clear).
  repeat split; try assumption. intros x X b r At Life. specialize (Clear x X b r At Life).
  rewrite member. destruct Clear as [E|E]; [left; split; [exact E|now exists r]|now right].
Qed.

(** A nested call returns its space. The caller still owes exactly
    the locals it held before that call. *)
Lemma resume m u t own : carry m u own -> local_rows w u own -> paid u t -> carry m t own.
Proof.
  intros [P Before] Rows [Q After]. split; [exact (persists_trans _ _ _ P Q)|].
  intros c ls Old Bank. set (small := filter (present m) ls).
  assert (Init : spare w c small m).
  { exact (narrow c ls m Bank). }
  assert (InScope : local_rows w m small).
  { intros b Hit. apply member in Hit. exact (Old b (proj1 Hit)). }
  assert (All : local_rows w u (own ++ small)).
  { intros b Hit r At Life. rewrite map_app,in_app_iff in Hit. destruct Hit as [Here|There]; [exact (Rows b Here r At Life)|].
    apply member in There as [InB [s Found]]. destruct (P _ _ Found) as [Same|Dead].
    - assert (r = s) by congruence. subst r. exact (Old b InB s Found Life).
    - rewrite At in Dead. injection Dead as ->. discriminate. }
  pose proof (After c _ All (Before c _ InScope Init)) as Next.
  intros High Stable lo n Start N R. destruct (Next High Stable lo n Start N R) as (A & B & C & D & Clear).
  repeat split; try assumption. intros x X b r At Life. specialize (Clear x X b r At Life).
  cbn [app] in Clear.
  rewrite map_app,in_app_iff in Clear |- *. unfold small in Clear. rewrite member in Clear. tauto.
Qed.

Lemma same m t : m_regions t = m_regions m -> paid m t.
Proof. intro Eq. split; [now apply persists_same|]. intros c ls _ S. exact (SelectBank.change _ _ _ _ _ S Eq). Qed.

(** The returned address comes from the machine allocator. Its contract
    rules out overlap with the caller's unused local space. *)
Lemma grant rt v t m (aligned : bool) :
  let helper := SelectAllocate.allocator aligned in
  let q := heap_req (if aligned then reg64_at v RDX else 8) (reg64_at v RSI) in
  honest w rt -> represents_memory w v m -> valid_call w helper v -> call_helper rt helper v = Some t ->
  paid m (allocated m q (reg64_at t RAX + 16)).
Proof.
  intros helper q Good Hist Valid Call. split; [apply allocated_persists|].
  intros c ls Rows Bank High Stable lo n Start N Init. specialize (Bank High Stable lo n Start N Init).
  destruct (clear_rows _ _ _ _ _ _ _ Stable Hist Rows Bank) as (alt & Rep & Room).
  eapply after_grant; [exact Bank|].
  exact (allocator_avoids_locals w rt v t alt lo _ n aligned Good Stable Start eq_refl Room Rep Valid Call).
Qed.

Lemma finish m u t own : carry m u own -> invalidate_locals own u = Some t -> paid m t.
Proof.
  intros [P Bank] Pop. split.
  - exact (persists_trans _ _ _ P (kept_ids_persists _ _ (invalidate_locals_kept _ _ _ Pop) (invalidate_locals_ids _ _ _ Pop))).
  - intros c ls Rows S. exact (pop_spare _ _ _ _ _ _ (Bank c ls Rows S) Pop).
Qed.
End Reservations.

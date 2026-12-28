(** The frame allocator scans its list of touches in both
    directions to find the ends of each live range. We show that
    it records every explicit definition and use, and that both
    scans reach those points in the intended order. *)

From Stdlib Require Import ZArith List Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan Fuse Liveness FrameSlots.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The first recorded point

    Each scan records the first point where it sees a given
    temporary. An explicit definition or use counts in both
    scans, even when the scans skip different block boundaries. *)

Definition touched n (x : Z) ts :=
  exists ns, In (TouchPlain ns,x) ts /\ In n ns.

Local Definition mentions (skip : bool) n (t : touch * Z) :=
  let has := existsb (name_eqb n) in
  match fst t with
  | TouchPlain ns => has ns
  | TouchLiveIn ns => if skip then false else has ns
  | TouchLiveOut ns => if skip then has ns else false
  end.

Local Lemma group ns (x : Z) m n :
  nm_find n (fold_left (fun m a => if nm_mem a m then m else nm_add a x m) ns m) =
  match nm_find n m with
  | Some v => Some v
  | None => if existsb (name_eqb n) ns then Some x else None
  end.
Proof.
  revert m. induction ns as [|a ns IH]; intros m.
  - cbn [fold_left existsb]. now destruct (nm_find n m).
  - cbn [fold_left existsb]. rewrite IH.
    destruct (name_eqb n a) eqn:Eq.
    + apply term_eqb_eq in Eq. subst a. unfold nm_mem.
      destruct (nm_find n m) eqn:Old; [cbn; now rewrite Old|].
      now rewrite nm_find_add, term_eqb_refl.
    + cbn [orb]. destruct (nm_mem a m); [reflexivity|]. now rewrite nm_find_add, Eq.
Qed.

Local Lemma scan skip n ts :
  nm_find n (first_touches skip ts) = option_map snd (find (mentions skip n) ts).
Proof.
  unfold first_touches.
  match goal with
  | |- context[fold_left ?step ts nm_empty] =>
    assert (Scan : forall m, nm_find n (fold_left step ts m) =
      match nm_find n m with
      | Some v => Some v
      | None => option_map snd (find (mentions skip n) ts)
      end)
  end.
  { induction ts as [|[t x] ts IH]; intros m.
    - cbn [fold_left find]. now destruct (nm_find n m).
    - cbn [fold_left find]. rewrite IH.
      destruct t as [ns|ns|ns], skip; cbn [mentions fst snd]; rewrite ?group;
        destruct (nm_find n m), (existsb (name_eqb n) ns); reflexivity. }
  now rewrite Scan, nm_find_empty.
Qed.

(** A scan in either direction finds a point for every name
    with an explicit use or definition. The point it records
    may come from an earlier group in the same scan. *)
Lemma touched_lookup skip n x ts :
  touched n x ts -> exists v, nm_find n (first_touches skip ts) = Some v.
Proof.
  intros [ns [Here InGroup]]. rewrite scan.
  destruct (find _ _) as [[t v]|] eqn:Found; [now exists v|].
  apply find_none with (x := (TouchPlain ns,x)) in Found; [|exact Here].
  assert (Has : existsb (name_eqb n) ns = true).
  { apply existsb_exists. exists n. split; [exact InGroup|apply term_eqb_refl]. }
  cbn [mentions fst] in Found. congruence.
Qed.

Local Lemma scan_bound (R : Z -> Z -> Prop) skip n x ts v :
  (forall z, R z z) ->
  StronglySorted (fun t u : touch * Z => R (snd t) (snd u)) ts ->
  touched n x ts -> nm_find n (first_touches skip ts) = Some v -> R v x.
Proof.
  intros Refl Sorted [ns [Here InGroup]]. rewrite scan.
  induction Sorted as [|[t y] ts Sorted IH Front]; [contradiction|].
  cbn [find]. destruct (mentions skip n (t,y)) eqn:Seen.
  - intro Eq. injection Eq as <-. destruct Here as [Eq|Later].
    + injection Eq as _ ->. apply Refl.
    + exact (proj1 (Forall_forall _ _) Front _ Later).
  - destruct Here as [Eq|Later]; [|now apply IH].
    injection Eq as -> ->. cbn [mentions fst] in Seen.
    assert (Has : existsb (name_eqb n) ns = true).
    { apply existsb_exists. exists n. split; [exact InGroup|apply term_eqb_refl]. }
    congruence.
Qed.

(** ## The order of the points

    The compiler numbers the parameters at zero and the entry
    block at one. It advances the number after each instruction
    and after each block exit. *)

Definition timeline limit ts :=
  StronglySorted (fun t u : touch * Z => snd u <= snd t) ts /\
  forall t, In t ts -> snd t <= limit.

Local Lemma advance p q t ts :
  p <= q -> timeline p ts -> timeline q ((t,p) :: ts).
Proof.
  intros Next [Sorted Bound]. split.
  - constructor; [exact Sorted|]. apply Forall_forall. exact Bound.
  - intros u [<-|Rest]; [exact Next|]. specialize (Bound _ Rest). lia.
Qed.

Local Lemma instructions_order ins p acc :
  timeline p acc ->
  let r := inst_touches ins p acc in timeline (fst r) (snd r).
Proof.
  revert p acc. induction ins as [|i ins IH]; intros p acc Before; [exact Before|].
  cbn [inst_touches fold_left fst snd]. apply IH.
  apply advance; [lia|]. apply advance; [lia|exact Before].
Qed.

Local Lemma blocks_order bs lin lout prev p acc :
  timeline p acc ->
  let r := block_touches bs lin lout prev p acc in timeline (fst r) (snd r).
Proof.
  revert prev p acc. induction bs as [|b bs IH]; intros prev p acc Before; [exact Before|].
  cbn [block_touches]. apply IH.
  apply advance; [lia|]. apply advance; [lia|]. apply instructions_order.
  apply advance; [lia|]. apply advance; [lia|exact Before].
Qed.

Definition touch_log ps bs lin lout :=
  let r := block_touches bs lin lout [] 1 [(TouchPlain (map snd ps),0)] in
  if existsb (fun p => class_eqb (fst p) P && name_eqb (snd p) va_snapshot) ps
  then (TouchPlain [va_snapshot], fst r) :: snd r
  else snd r.

Lemma log_order ps bs lin lout :
  StronglySorted (fun t u : touch * Z => snd u <= snd t) (touch_log ps bs lin lout).
Proof.
  unfold touch_log.
  assert (Initial : timeline 1 [(TouchPlain (map snd ps),0)]).
  { apply advance; [lia|]. split; [constructor|intros t []]. }
  pose proof (blocks_order bs lin lout [] _ _ Initial) as Sorted.
  destruct (existsb _ _); [|exact (proj1 Sorted)].
  constructor; [exact (proj1 Sorted)|]. apply Forall_forall. exact (proj2 Sorted).
Qed.

Local Lemma chronological ts :
  StronglySorted (fun t u : touch * Z => snd u <= snd t) ts ->
  StronglySorted (fun t u : touch * Z => snd t <= snd u) (rev ts).
Proof.
  intro Sorted. induction Sorted as [|t ts Sorted IH Front]; [constructor|].
  assert (All : forall u, In u (rev ts) -> snd u <= snd t).
  { intros u Here. apply in_rev in Here. now apply (proj1 (Forall_forall _ _) Front). }
  cbn [rev]. clear Front Sorted. revert All IH. generalize (rev ts).
  induction l as [|u us Next]; intros All IH.
  - repeat constructor.
  - inversion IH as [|? ? Tail Head]; subst. constructor.
    + apply Next; [|exact Tail]. intros v Here. apply All. now right.
    + apply Forall_forall. intros v Here. apply in_app_iff in Here as [InTail|[<-|[]]].
      * exact (proj1 (Forall_forall _ _) Head _ InTail).
      * apply All. now left.
Qed.

(** A touch gives both a lower bound for the last point and an
    upper bound for the first point. *)
Theorem touch_bounds ps bs lin lout n x start stop :
  let ts := touch_log ps bs lin lout in
  nm_find n (first_touches false (rev' ts)) = Some start ->
  nm_find n (first_touches true ts) = Some stop ->
  touched n x ts -> start <= x <= stop.
Proof.
  intros ts Lo Hi Here. pose proof (log_order ps bs lin lout) as Sorted.
  unfold rev' in Lo. rewrite <- rev_alt in Lo. split.
  - refine (scan_bound Z.le false n x (rev ts) start Z.le_refl
             (chronological _ Sorted) _ Lo).
    destruct Here as [ns [InLog Occurs]]. exists ns. split; [now rewrite <- in_rev|exact Occurs].
  - exact (scan_bound (fun a b => b <= a) true n x ts stop Z.le_refl Sorted Here Hi).
Qed.

(** The allocator marks an instruction's reads before
    its writes. The interval for a temporary in one
    block stretches from the first mark to the last.
    We show that recording further marks and combining
    blocks preserves all covered points. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof RegsColorSafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition marks := ZMap.t (nat * nat).

Definition ordered (m : marks) :=
  forall t a b, zmap_find_nat t m = Some (a,b) -> a <= b.

Definition covers (m : marks) t p :=
  exists a b, zmap_find_nat t m = Some (a,b) /\ a <= p <= b.

Definition extends (old new : marks) := forall t p, covers old t p -> covers new t p.

Lemma extends_refl m : extends m m.
Proof. exact (fun _ _ H => H). Qed.

Lemma extends_trans a b c : extends a b -> extends b c -> extends a c.
Proof. intros Left Right t i At. exact (Right _ _ (Left _ _ At)). Qed.

Lemma bracket m t i j p :
  covers m t i -> covers m t j -> i <= p <= j -> covers m t p.
Proof.
  intros (a & b & First & Left) (c & d & Last & Right) Inside.
  rewrite First in Last. injection Last as <- <-.
  exists a,b. split; [exact First|lia].
Qed.

Lemma nat_min_spec a b : nat_min a b = Nat.min a b.
Proof.
  unfold nat_min. destruct (nat_ltb a b) eqn:Lt.
  - apply nat_ltb_spec in Lt. lia.
  - apply nat_ltb_false_spec in Lt. lia.
Qed.

Lemma touch_hit m t p :
  covers (touch_lo_hi p t m) t p /\
  (forall i, covers m t i -> covers (touch_lo_hi p t m) t i).
Proof.
  unfold touch_lo_hi.
  destruct (zmap_find_nat t m) as [[a b]|] eqn:Old.
  - rewrite nat_min_spec, nat_max_spec.
    assert (At : zmap_find_nat t
      (zmap_add_nat t (Nat.min a p,Nat.max b p) m) = Some (Nat.min a p,Nat.max b p)).
    { unfold zmap_find_nat, zmap_add_nat. now rewrite ZF.add_eq_o. }
    split.
    + exists (Nat.min a p),(Nat.max b p). split; [exact At|lia].
    + intros i (x & y & There & Inside). rewrite Old in There. injection There as <- <-.
      exists (Nat.min a p),(Nat.max b p). split; [exact At|lia].
  - split.
    + exists p,p. unfold zmap_find_nat, zmap_add_nat. rewrite ZF.add_eq_o by reflexivity.
      split; [reflexivity|lia].
    + intros i (x & y & There & _). congruence.
Qed.

Lemma touch_other m t p u :
  u <> t -> zmap_find_nat u (touch_lo_hi p t m) = zmap_find_nat u m.
Proof.
  intro Other. unfold touch_lo_hi. destruct (zmap_find_nat t m) as [[a b]|].
  all: unfold zmap_find_nat, zmap_add_nat; now rewrite ZF.add_neq_o by lia.
Qed.

Lemma one_mark m t p :
  ordered m -> ordered (touch_lo_hi p t m) /\ extends m (touch_lo_hi p t m).
Proof.
  intro Good. split.
  - intros u a b Found. destruct (Nat.eq_dec u t) as [->|Other].
    + destruct (proj1 (touch_hit m t p)) as (x & y & Here & Inside).
      rewrite Here in Found. injection Found as <- <-. lia.
    + rewrite touch_other in Found by exact Other. exact (Good _ _ _ Found).
  - intros u i At. destruct (Nat.eq_dec u t) as [->|Other].
    + exact (proj2 (touch_hit m t p) i At).
    + unfold covers. now rewrite touch_other.
Qed.

Lemma list_marks p ts m :
  ordered m ->
  let new := touch_list_lo_hi p ts m in
  ordered new /\ extends m new /\ forall t, In t ts -> covers new t p.
Proof.
  revert m. induction ts as [|u ts IH]; intros m Good.
  - split; [exact Good|]. split; [apply extends_refl|intros t H; contradiction].
  - cbn [touch_list_lo_hi].
    destruct (one_mark m u p Good) as [Ok Extend].
    destruct (IH _ Ok) as [Sorted [More Later]].
    split; [exact Sorted|]. split; [exact (extends_trans _ _ _ Extend More)|].
    intros t [<-|Member]; [apply More|now apply Later]. exact (proj1 (touch_hit m u p)).
Qed.


(** ## Combining blocks

    A block contributes one interval for each of
    its marked temporaries. Taking the union keeps
    the interval lists ordered and preserves every
    point contributed by an earlier block. *)

Definition contains_mark entries t p :=
  exists a b, In (Z.of_nat t,(a,b)) entries /\ a <= p <= b.

Definition ordered_entries entries :=
  forall t a b, In (Z.of_nat t,(a,b)) entries -> a <= b.

Definition extend_ranges old new := forall t p, occupies old t p -> occupies new t p.

Definition add_range (z : Z) (seg : ival) (ivm : ranges) :=
  let prev := match ZMap.find z ivm with Some l => l | None => [] end in
  ZMap.add z (ivals_union prev [seg]) ivm.

Lemma one_range z a b ivm :
  intervals_ok ivm -> (forall t, z = Z.of_nat t -> a <= b) ->
  let new := add_range z (a,b) ivm in
  intervals_ok new /\ extend_ranges ivm new /\
  forall t p, z = Z.of_nat t -> a <= p <= b -> occupies new t p.
Proof.
  intros Good Sorted.
  assert (At : forall t, z = Z.of_nat t ->
    exists ivs, zmap_find_nat t (add_range z (a,b) ivm) = Some ivs /\
      ivals_wf 0 ivs /\
      forall p, occupies ivm t p \/ a <= p <= b -> in_ivals p ivs).
  { intros t ->.
    set (old := match zmap_find_nat t ivm with Some l => l | None => [] end).
    assert (Ready : ivals_wf 0 old).
    { unfold old. destruct (zmap_find_nat t ivm) eqn:Here; [now apply (Good t)|exact I]. }
    assert (Single : ivals_wf 0 [(a,b)]).
    { split; [lia|]. split; [exact (Sorted t eq_refl)|exact I]. }
    destruct (ivals_union_sound _ _ Ready Single) as [Ok Union].
    exists (ivals_union old [(a,b)]). split.
    - unfold add_range, zmap_find_nat. now rewrite ZF.add_eq_o.
    - split; [exact Ok|]. intros p [(xs & Here & Has)|Bound]; apply Union.
      + left. unfold old. now rewrite Here.
      + right. now left. }
  assert (Outside : forall t, z <> Z.of_nat t ->
    zmap_find_nat t (add_range z (a,b) ivm) = zmap_find_nat t ivm).
  { intros t Other. unfold add_range, zmap_find_nat. now rewrite ZF.add_neq_o. }
  split.
  - intros t xs Found. destruct (Z.eq_dec z (Z.of_nat t)) as [Eq|Other].
    + destruct (At t Eq) as (ivs & Here & Ok & _). rewrite Here in Found. now injection Found as <-.
    + rewrite Outside in Found by exact Other. now apply (Good t).
  - split.
    + intros t p Has. destruct (Z.eq_dec z (Z.of_nat t)) as [Eq|Other].
      * destruct (At t Eq) as (ivs & Here & _ & More). exists ivs. split; [exact Here|].
        apply More. now left.
      * unfold occupies. rewrite Outside by exact Other. exact Has.
    + intros t p Eq Bounds. destruct (At t Eq) as (ivs & Here & _ & More).
      exists ivs. split; [exact Here|]. apply More. now right.
Qed.

Lemma flush_ranges entries ivm :
  intervals_ok ivm -> ordered_entries entries ->
  let new := flush_block_lh entries ivm in
  intervals_ok new /\ extend_ranges ivm new /\
  forall t p, contains_mark entries t p -> occupies new t p.
Proof.
  revert ivm. induction entries as [|[z [a b]] more IH]; intros ivm Good Sorted.
  - split; [exact Good|]. split; [exact (fun _ _ H => H)|].
    intros t p (x & y & [] & _).
  - assert (Head : forall t, z = Z.of_nat t -> a <= b).
    { intros t ->. apply (Sorted t). now left. }
    assert (Tail : ordered_entries more).
    { intros t x y Here. apply (Sorted t). now right. }
    cbn [flush_block_lh]. fold (add_range z (a,b) ivm).
    destruct (one_range _ _ _ _ Good Head) as [Ok [Keep Place]].
    destruct (IH _ Ok Tail) as [Ready [Rest Later]].
    split; [exact Ready|]. split.
    + intros t p Has. apply Rest, Keep. exact Has.
    + intros t p (x & y & [Eq|Member] & Bounds).
      * injection Eq as E <- <-. apply Rest. now apply Place.
      * apply Later. now exists x,y.
Qed.

Theorem add_block m ivm :
  ordered m -> intervals_ok ivm ->
  let new := flush_block_lh (ZMap.elements m) ivm in
  intervals_ok new /\ extend_ranges ivm new /\
  forall t p, covers m t p -> occupies new t p.
Proof.
  intros Order Ready.
  assert (Sorted : ordered_entries (ZMap.elements m)).
  { intros t a b Here. apply (Order t). now apply zmap_find_in_elements. }
  destruct (flush_ranges _ _ Ready Sorted) as [Good [Keep Place]].
  split; [exact Good|]. split; [exact Keep|].
  intros t p (a & b & Found & Bounds). apply Place. exists a,b. split; [|exact Bounds].
  now apply zmap_find_in_elements.
Qed.

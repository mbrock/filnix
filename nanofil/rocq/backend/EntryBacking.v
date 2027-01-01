(** A stack mapping may stop above the scratch space that the adapter
    needs. The loader can supply the missing bytes as a list of mapped
    intervals. We check the ends of those intervals without scanning
    every byte or assuming that the operating system will grow the stack. *)
From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Amd64Word Amd64Machine SelectRep Physical.
Import ListNotations.
Local Open Scope Z_scope.

Definition present (ranges : list (Z * Z)) x :=
  existsb (fun '(a,b) => (a <=? x) && (x <? b)) ranges.

(** A hole starts at the first required byte or just after a mapped
    interval. Overlapping intervals can appear in any order. *)
Definition covers ranges lo hi :=
  let check x := (x <? lo) || (hi <=? x) || present ranges x in
  check lo && forallb (fun r => check (snd r)) ranges.

Lemma coverage ranges lo hi : covers ranges lo hi = true <->
  forall x, lo <= x < hi -> present ranges x = true.
Proof.
  unfold covers. rewrite andb_true_iff,forallb_forall. split.
  - intros [First Ends] x [L H]. revert H.
    refine (Z.le_ind (fun z => z < hi -> present ranges z = true) _ lo _ _ x L).
    + intro H. rewrite !orb_true_iff,Z.ltb_lt,Z.leb_le in First. intuition lia.
    + clear x L. intros x L IH H. specialize (IH ltac:(lia)). unfold present in IH.
      apply existsb_exists in IH as [[a b] [I InRange]]. cbn in InRange.
      rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in InRange.
      destruct (Z.eq_dec (Z.succ x) b) as [E|N].
      * specialize (Ends (a,b) I). cbn [snd] in Ends. rewrite E.
        rewrite !orb_true_iff,Z.ltb_lt,Z.leb_le in Ends. intuition lia.
      * apply existsb_exists. exists (a,b). split; [exact I|]. cbn.
        rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. lia.
  - intro All. assert (Check : forall x, (x <? lo) || (hi <=? x) || present ranges x = true).
    { intro x. rewrite !orb_true_iff,Z.ltb_lt,Z.leb_le.
      destruct (Z_lt_ge_dec x lo), (Z_lt_ge_dec x hi); auto; try lia. right. apply All. lia. }
    split; auto.
Qed.

(** A loader need only attest the intervals it lists. The machine may
    map other bytes as well, and the checker need not know about them. *)
Theorem from_ranges v ranges :
  (forall a b, In (a,b) ranges -> forall x, a <= x < b -> mapped v x = true) ->
  covers ranges (low v) (stack v+8) = true -> backed v.
Proof.
  intros Maps Test x X. rewrite coverage in Test.
  specialize (Test x X). apply existsb_exists in Test as [[a b] [I Ok]].
  cbn in Ok. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Ok. exact (Maps a b I x Ok).
Qed.

(** The saved stack map covers the return address. Below that map,
    the machine consults the loader only as far down as the recorded
    window extends. In that window a single missing byte defeats backing. *)
Theorem exact_gap s regs flags window maps grow :
  let v := physical s regs flags window maps grow in
  let '(lo,hi) := stack_map maps (regfile regs RSP) in
  hd 0 window <= low v -> lo <= stack v -> stack v + 8 <= hi ->
  (backed v <-> forall x, low v <= x < lo -> grow x = true).
Proof.
  intros v. destruct (stack_map _ _) as [lo hi] eqn:Map. intros W L H.
  assert (Read : forall x, hd 0 window <= x < hi ->
    mapped v x = if lo <=? x then true else grow x).
  { intros x [A B]. unfold v,physical. rewrite Map. cbn [mapped mkMachine mkMachineX87].
    rewrite (proj2 (Z.ltb_lt _ _) B),(proj2 (Z.leb_le _ _) A).
    destruct (lo <=? x) eqn:E; [reflexivity|]. apply Z.leb_gt in E.
    rewrite (proj2 (Z.ltb_lt _ _) E). reflexivity. }
  unfold backed. fold (stack v).
  split.
  - intros Back x X. specialize (Back x ltac:(lia)). rewrite Read in Back by lia.
    rewrite (proj2 (Z.leb_gt _ _) (proj2 X)) in Back. exact Back.
  - intros Grow x X. rewrite Read by lia. destruct (lo <=? x) eqn:E; [reflexivity|].
    apply Z.leb_gt in E. apply Grow. lia.
Qed.

Theorem loader s regs flags window maps ranges :
  let v := physical s regs flags window maps (present ranges) in
  let '(lo,hi) := stack_map maps (regfile regs RSP) in
  hd 0 window <= low v -> lo <= stack v -> stack v + 8 <= hi ->
  (covers ranges (low v) lo = true <-> backed v).
Proof.
  pose proof (exact_gap s regs flags window maps (present ranges)) as Gap.
  cbv zeta in Gap |- *. destruct (stack_map _ _) as [lo hi].
  intros W L H. rewrite coverage. symmetry. exact (Gap W L H).
Qed.

Example middle_page : covers [(8192,12288);(0,4096)] 0 12288 = false /\
  covers [(8192,12288);(0,4096);(4096,8192)] 0 12288 = true.
Proof. split; reflexivity. Qed.

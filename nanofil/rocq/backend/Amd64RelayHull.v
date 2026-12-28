(** A read at p and a write at p plus d together
    justify a write at p. The optimizer first tries
    a single check. When d is nonzero it needs both
    checks and chooses the read as the address source.
    We prove this for either sign of d and even for
    the most negative signed displacement. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import CheckReuse Checks Amd64Patch Amd64Overlay Amd64OverlayNames
  Amd64OverlayReuse Amd64TwinWords Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition read_fact := mkFact (TAtom "chk0") (operand Base) 0 8 Read 1.
Definition relay_facts := [second_fact;read_fact].
Definition relay_bucket d := [(d,second_fact);(0,read_fact)].

Lemma no_read_grant d :
  subsumes 0 8 Read 1 (0 + d) (8 + d) Write 1 = false.
Proof.
  unfold subsumes. rewrite !andb_false_iff. intuition.
Qed.

Lemma no_write_yet once d op :
  covering RForward once [(0,read_fact)] d 0 8 Write 1 op = None.
Proof.
  unfold covering. cbn [find_subsuming read_fact f_q f_lo f_hi f_r f_al].
  rewrite no_read_grant. destruct (near_offset d); [|reflexivity].
  cbn [flat_map read_fact f_lo f_hi f_r].
  change (near_offset 0) with true. cbn beta iota zeta.
  destruct (near_offset (0 + 0 - d) && near_offset (8 + 0 - d)); [|reflexivity].
  cbn [app existsb orb]. now rewrite andb_false_r.
Qed.

Lemma joint_distance d :
  -2147483648 <= d <= 2147483647 ->
  near_offset d = true /\ near_offset (0+d) = true /\ near_offset (8+d) = true.
Proof.
  intro Range. unfold near_offset. rewrite !andb_true_iff, !Z.leb_le. lia.
Qed.

Lemma nearest_read d :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  pick_hull_reader (relay_bucket d) 0 0 1 = Some (0,read_fact,0).
Proof.
  intros Fits Apart. destruct (joint_distance d Fits) as [Near _].
  unfold pick_hull_reader.
  cbn [relay_bucket fold_left second_fact read_fact f_lo f_al].
  rewrite Near. change (near_offset 0) with true.
  cbn [negb]. rewrite !Z.mod_1_r.
  destruct (Z.abs (0 - d) <=? 2147483647 - Z.abs 0); [|reflexivity].
  change ((if 0 <? Z.abs (0 - d) then Some (0,read_fact,0)
           else Some (Z.abs (0 - d),second_fact,0-d)) = Some (0,read_fact,0)).
  now rewrite (proj2 (Z.ltb_lt 0 (Z.abs (0-d))) ltac:(lia)).
Qed.

(** ## Combining live facts

    The optimizer checks the proposed replacement
    against the IR rule for combining intervals.
    The read supplies both endpoints. The write
    supplies the right to store through the same
    [[capability]]. *)

Lemma relay_hull once d :
  sees_flight once d -> -2147483648 <= d <= 2147483647 ->
  hull_covered (relay_write Base) (TAtom "chk0") (operand Base) 0 1 relay_facts once = true.
Proof.
  intros Seen Fits.
  destruct (flight_distances _ _ Seen ltac:(lia)) as (BaseAt & Shift & _).
  destruct (joint_distance d Fits) as (Near & Start & End).
  unfold hull_covered.
  cbn [relay_write relay_use raw_access relay_facts flat_map f_p f_lo f_hi f_r
       second_fact read_fact access_size_align width_bytes].
  rewrite BaseAt, Shift, Near, Start, End.
  cbn [andb existsb app].
  destruct (0 + d <=? 0), (0 + 8 <=? 8 + d); reflexivity.
Qed.

Lemma use_read once d q :
  sees_flight once d -> -2147483648 <= d <= 2147483647 -> d <> 0 ->
  covering RForward once (relay_bucket d) 0 0 8 Write 1 (relay_use q) =
    Some (TAtom "chk0",0).
Proof.
  intros Seen Fits Apart.
  assert (NoDirect : find_subsuming (relay_bucket d) 0 0 8 Write 1 = None).
  { cbn [find_subsuming relay_bucket second_fact read_fact f_q f_lo f_hi f_r f_al].
    rewrite no_read_grant. destruct (subsumes _ _ _ _ _ _ _ _) eqn:T; [|reflexivity].
    apply shifted_word in T. lia. }
  unfold covering. rewrite NoDirect, nearest_read by assumption.
  change (map snd (relay_bucket d)) with relay_facts.
  change (renamed_access (relay_use q) (f_q read_fact) 0) with (relay_write Base).
  change (f_q read_fact) with (TAtom "chk0").
  change (f_p read_fact) with (operand Base).
  change (f_lo read_fact) with 0. change (f_al read_fact) with 1.
  rewrite (relay_hull _ _ Seen Fits).
  destruct (joint_distance d Fits) as (Near & Start & End).
  cbn [relay_bucket flat_map second_fact read_fact f_lo f_hi f_r].
  rewrite Near, !Z.sub_0_r, Start, End.
  cbn [andb existsb app].
  destruct (0 + d <=? 0), (8 <=? 8+d); reflexivity.
Qed.

Theorem relay_covered once d to q :
  sees_flight once d -> -2147483648 <= d <= 2147483647 ->
  covering RForward once (relay_bucket d) (delta d to) 0 8 Write 1 (relay_use q) =
    Some (twin_name (relay_at d to),0).
Proof.
  intros Seen Fits. unfold relay_at. destruct (d =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d. now destruct to.
  - apply Z.eqb_neq in Zero. destruct to.
    + exact (use_read _ _ _ Seen Fits Zero).
    + unfold covering. cbn [delta find_subsuming relay_bucket second_fact f_q f_lo f_hi f_r f_al].
      now rewrite Z.sub_diag.
Qed.

Example missing_writer :
  let i := relay_use (numbered 2) in
  let once := relay_once 1 [Base] in
  covering RForward once [(0,read_fact)] 0 0 8 Write 1 i = None /\
  covering RForward once [(1,second_fact)] 0 0 8 Write 1 i = None /\
  covering RForward once (relay_bucket 1) 0 0 8 Write 1 i = Some (TAtom "chk0",0) /\
  covering RPlain once (relay_bucket 1) 0 0 8 Write 1 i = None.
Proof. vm_compute. repeat split. Qed.

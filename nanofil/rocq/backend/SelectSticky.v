(** SSE converts a signed long to a floating-point number. For an
    unsigned long in the upper half of the range, the compiler halves
    the input and folds its discarded bit into the new low bit. This
    preserves the distinction between a tie and a value just above it. *)

From Stdlib Require Import ZArith Lia Bool.
From Nanofil Require Import Ieee.
Local Open Scope Z_scope.

Definition sticky x := Z.lor (Z.shiftr x 1) (Z.land x 1).

Lemma sticky_parts x : sticky x = 2 * (x / 4) + (if x mod 4 =? 0 then 0 else 1).
Proof.
  pose proof (Z.div_mod (sticky x) 2 ltac:(lia)) as Split.
  assert (High : sticky x / 2 = x / 4).
  { change (sticky x / 2^1 = x / 2^2). rewrite <- !Z.shiftr_div_pow2 by lia.
    unfold sticky. rewrite Z.shiftr_lor,Z.shiftr_land,Z.shiftr_shiftr by lia.
    change (Z.shiftr 1 1) with 0. now rewrite Z.land_0_r,Z.lor_0_r. }
  assert (Low : sticky x mod 2 = (if x mod 4 =? 0 then 0 else 1)).
  { change (sticky x mod 2^1 = (if x mod 4 =? 0 then 0 else 1)). rewrite <- Z.land_ones by lia.
    unfold sticky. rewrite Z.land_lor_distr_l,Z.land_ones,Z.land_ones,Z.shiftr_div_pow2 by lia.
    change (Z.lor (x / 2 mod 2) (Z.land x (Z.ones 1) mod 2) = (if x mod 4 =? 0 then 0 else 1)).
    rewrite Z.land_ones by lia. change (2^1) with 2. rewrite Z.mod_mod by lia.
    assert (Bit : forall y, y mod 2 = 0 \/ y mod 2 = 1) by (intro y; pose proof (Z.mod_pos_bound y 2 ltac:(lia)); lia).
    pose proof (Z.div_mod x 2 ltac:(lia)). pose proof (Z.div_mod (x/2) 2 ltac:(lia)).
    pose proof (Z.div_mod x 4 ltac:(lia)). pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
    destruct (Bit (x/2)) as [A|A], (Bit x) as [B|B]; rewrite A,B;
      destruct (Z.eqb_spec (x mod 4) 0); first [reflexivity|lia]. }
  now rewrite High,Low in Split.
Qed.

Lemma sticky_range x : 2^63 <= x < 2^64 -> 2^62 <= sticky x < 2^63.
Proof. intro Range. rewrite sticky_parts. pose proof (Z.div_mod x 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 4 ltac:(lia)). destruct (_ =? _); lia. Qed.

Lemma sticky_round x m : 0 < m -> round_even (sticky x) (4*m) = round_even x (8*m).
Proof.
  intro M. set (q := x / (8*m)). set (r := x mod (8*m)).
  assert (Range : 0 <= r < 8*m) by (apply Z.mod_pos_bound; lia).
  assert (Eq : x = 8*m*q + r) by (apply Z.div_mod; lia).
  pose proof (Z.div_mod x 4 ltac:(lia)). pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
  pose proof (Z.div_mod r 4 ltac:(lia)). pose proof (Z.mod_pos_bound r 4 ltac:(lia)).
  set (b := if x mod 4 =? 0 then 0 else 1). set (s := 2*(r/4)+b).
  assert (S : sticky x = 4*m*q + s).
  { rewrite sticky_parts. fold b. unfold s. replace (x/4) with (2*m*q+r/4) by lia. ring. }
  assert (Bounds : 0 <= s < 4*m /\ (2*s = 4*m <-> 2*r = 8*m) /\ (4*m < 2*s <-> 8*m < 2*r)).
  { unfold s,b. destruct (x mod 4 =? 0) eqn:E; [apply Z.eqb_eq in E|apply Z.eqb_neq in E]; lia. }
  unfold round_even. rewrite <- (Z.div_unique _ _ _ _ (or_introl (proj1 Bounds)) S),
    <- (Z.mod_unique _ _ _ _ (or_introl (proj1 Bounds)) S). fold q r.
  assert (Gt : (4*m <? 2*s) = (8*m <? 2*r)) by (apply Bool.eq_true_iff_eq; rewrite !Z.ltb_lt; tauto).
  assert (Tie : (2*s =? 4*m) = (2*r =? 8*m)) by (apply Bool.eq_true_iff_eq; rewrite !Z.eqb_eq; tauto).
  now rewrite Gt,Tie.
Qed.

(** The significand can round up to the next power of two. In that
    case the excess bit increments the exponent in the packed word. *)
Definition packed k e q := (e + bias k - 1) * 2^frac_bits k + q.

Lemma normal_round k n e : integer_bit k = 0 -> frac_bits k < e < bias k ->
  2^e <= n < 2^(e+1) ->
  round_ratio k 0 n 1 = packed k e (round_even n (2^(e-frac_bits k))) /\
  2^frac_bits k <= round_even n (2^(e-frac_bits k)) <= 2^(frac_bits k+1).
Proof.
  intros I E Range. assert (F : 0 < frac_bits k) by (destruct k; cbn; lia).
  assert (N : 0 < n) by (pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)); lia).
  assert (Scale : forall d, 0 < d -> scale n 1 (-d) = (n,2^d)).
  { intros d D. unfold scale. rewrite (proj2 (Z.leb_gt 0 (-d)) ltac:(lia)),Z.opp_involutive,Z.shiftl_mul_pow2 by lia.
    now rewrite Z.mul_1_l. }
  assert (D : 0 < 2^(e-frac_bits k)) by (apply Z.pow_pos_nonneg; lia).
  assert (Q : 2^frac_bits k <= n / 2^(e-frac_bits k) < 2^(frac_bits k+1)).
  { split; [apply Z.div_le_lower_bound|apply Z.div_lt_upper_bound]; try lia; rewrite <- Z.pow_add_r by lia.
    - replace (e-frac_bits k+frac_bits k) with e by lia. lia.
    - replace (e-frac_bits k+(frac_bits k+1)) with (e+1) by lia. lia. }
  assert (R : 2^frac_bits k <= round_even n (2^(e-frac_bits k)) <= 2^(frac_bits k+1)).
  { unfold round_even. destruct (_ || _); lia. }
  split; [|exact R]. unfold round_ratio,ilog.
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),(proj2 (Z.leb_gt n 0) N).
  change (1 <=? 0) with false. change (Z.log2 1) with 0. cbv iota zeta.
  rewrite Z.sub_0_r,(Z.log2_unique n e ltac:(lia) Range),Scale by lia. cbv iota zeta.
  rewrite (proj2 (Z.ltb_ge n (2^e)) ltac:(lia)),Z.max_l,Scale by lia. cbv iota zeta.
  remember (round_even _ _) as q. unfold packed,exponent_shift. rewrite I,Z.add_0_r.
  assert (Zero : sign_bits k 0 = 0) by (destruct k; reflexivity). rewrite Zero.
  destruct (Z.leb_spec (2^(frac_bits k+1)) q).
  - replace q with (2^(frac_bits k+1)) by lia.
    rewrite Z.shiftr_div_pow2,Z.pow_add_r by lia. rewrite Z.div_mul by lia. cbv iota zeta.
    rewrite (proj2 (Z.ltb_ge (bias k) (e+1)) ltac:(lia)),Z.ltb_irrefl. cbv iota zeta.
    rewrite !Z.shiftl_mul_pow2 by lia. ring.
  - cbv iota zeta. rewrite (proj2 (Z.ltb_ge (bias k) e) ltac:(lia)),(proj2 (Z.ltb_ge q (2^frac_bits k)) ltac:(lia)). cbv iota zeta.
    rewrite !Z.shiftl_mul_pow2 by lia. ring.
Qed.

Lemma normal_decode k e q : integer_bit k = 0 -> 0 <= e <= bias k ->
  2^frac_bits k <= q < 2^(frac_bits k+1) -> decode k (packed k e q) = (0,Finite q (e-frac_bits k)).
Proof.
  intros I E Q. assert (F : 0 < frac_bits k) by (destruct k; cbn; lia).
  assert (X : 0 < exp_bits k) by (destruct k; cbn; lia).
  assert (B : 0 < e + bias k < 2^exp_bits k - 1) by (destruct k; cbn in *; lia).
  set (m := 2^frac_bits k). set (n := packed k e q).
  assert (N : n = m * (e+bias k) + (q-m)) by (unfold n,packed,m; ring).
  rewrite Z.pow_add_r in Q by lia. fold m in Q.
  assert (R : 0 <= q-m < m) by lia.
  assert (Small : 0 <= n < 2^(frac_bits k+exp_bits k)).
  { rewrite Z.pow_add_r by lia. fold m. nia. }
  unfold decode,exponent_shift. rewrite I,Z.add_0_r,!Z.shiftr_div_pow2 by lia.
  unfold m in *. rewrite (Z.div_small n _ Small), <- (Z.div_unique _ _ _ _ (or_introl R) N).
  assert (Mask : forall a b, 0 <= b -> Z.land a (2^b-1) = a mod 2^b).
  { intros a b H. rewrite <- Z.land_ones,Z.ones_equiv by lia. reflexivity. }
  rewrite !Mask by lia.
  rewrite <- (Z.mod_unique _ _ _ _ (or_introl R) N),(Z.mod_small (e+bias k)) by lia.
  rewrite (proj2 (Z.eqb_neq (e+bias k) (2^exp_bits k-1)) ltac:(lia)),
    (proj2 (Z.eqb_neq (e+bias k) 0) ltac:(lia)). f_equal. f_equal; lia.
Qed.

Lemma normal_double k e q : integer_bit k = 0 -> frac_bits k < e -> e+1 < bias k ->
  2^frac_bits k <= q < 2^(frac_bits k+1) ->
  ieee_binary k FAdd (packed k e q) (packed k e q) = packed k (e+1) q.
Proof.
  intros I E B Q. assert (F : 0 < frac_bits k) by (destruct k; cbn; lia).
  unfold ieee_binary. rewrite (normal_decode k e q I ltac:(lia) Q).
  cbv iota zeta beta delta [binary binary_add signed_ratio finite_ratio scale].
  rewrite (proj2 (Z.leb_le 0 (e-frac_bits k)) ltac:(lia)). cbv iota zeta.
  rewrite Z.shiftl_mul_pow2 by lia.
  set (d := 2^(e+1-frac_bits k)). assert (D : 0 < d) by (unfold d; apply Z.pow_pos_nonneg; lia).
  replace ((1-2*0)*(q*2^(e-frac_bits k))*1+(1-2*0)*(q*2^(e-frac_bits k))*1) with (q*d).
  2: { unfold d. replace (e+1-frac_bits k) with (e-frac_bits k+1) by lia. rewrite Z.pow_add_r by lia. ring. }
  assert (Range : 2^(e+1) <= q*d < 2^(e+1+1)).
  { assert (A : forall i, 0 <= i -> 2^i*d = 2^(i+(e+1-frac_bits k))) by (intros; unfold d; now rewrite Z.pow_add_r by lia).
    split.
    - pose proof (Z.mul_le_mono_nonneg_r _ _ d ltac:(lia) (proj1 Q)) as L. rewrite A in L by lia.
      now replace (frac_bits k+(e+1-frac_bits k)) with (e+1) in L by lia.
    - pose proof (proj1 (Z.mul_lt_mono_pos_r d _ _ D) (proj2 Q)) as L. rewrite A in L by lia.
      now replace (frac_bits k+1+(e+1-frac_bits k)) with (e+1+1) in L by lia. }
  assert (Pos : 0 < q*d) by (pose proof (Z.pow_pos_nonneg 2 (e+1) ltac:(lia) ltac:(lia)); lia).
  rewrite (proj2 (Z.ltb_ge (q*d) 0) ltac:(lia)),(proj2 (Z.eqb_neq (q*d) 0) ltac:(lia)),Z.abs_eq by lia.
  change (round_ratio k 0 (q*d) 1 = packed k (e+1) q). rewrite (proj1 (normal_round k (q*d) (e+1) I ltac:(lia) Range)).
  fold d. unfold round_even. rewrite Z.div_mul,Z.mod_mul by lia.
  rewrite (proj2 (Z.ltb_ge d (2*0)) ltac:(lia)),(proj2 (Z.eqb_neq (2*0) d) ltac:(lia)). reflexivity.
Qed.

Theorem sticky_agrees k x : integer_bit k = 0 -> 2^63 <= x < 2^64 ->
  let y := ieee_from_int k (sticky x) in ieee_binary k FAdd y y = ieee_from_int k x.
Proof.
  intros I Range y. pose proof (sticky_range _ Range) as Half.
  assert (Size : frac_bits k < 62 /\ 65 < bias k) by (destruct k; cbn in *; lia).
  unfold y,ieee_from_int. rewrite (proj2 (Z.ltb_ge x 0) ltac:(lia)),(proj2 (Z.ltb_ge (sticky x) 0) ltac:(lia)),!Z.abs_eq by lia.
  destruct (normal_round k (sticky x) 62 I ltac:(lia) Half) as [H Q].
  rewrite H,(proj1 (normal_round k x 63 I ltac:(lia) Range)).
  assert (Same : round_even (sticky x) (2^(62-frac_bits k)) = round_even x (2^(63-frac_bits k))).
  { destruct k; try discriminate; [exact (sticky_round x (2^37) ltac:(lia))|exact (sticky_round x (2^8) ltac:(lia))]. }
  rewrite <- Same. remember (round_even _ _) as q.
  destruct (Z.eq_dec q (2^(frac_bits k+1))) as [->|Ne].
  - destruct k; try discriminate; reflexivity.
  - apply (normal_double k 62 q I); lia.
Qed.

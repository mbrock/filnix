(** To convert a large floating-point value to an unsigned long,
    the compiler subtracts the signed limit first. Below twice that
    limit the difference is exact. Above it the difference can round,
    but even the rounded value overflows a signed long. *)

From Stdlib Require Import ZArith Lia Bool.
From Nanofil Require Import Ieee Ops.
From Backend Require Import SelectSticky LocatedFloat.
Local Open Scope Z_scope.

Lemma pack_integer k n e a c : integer_bit k = 0 -> 0 < n -> e = Z.log2 n ->
  scale n 1 (frac_bits k-e) = (a,c) ->
  let q := round_even a c in
  2^frac_bits k <= q <= 2^(frac_bits k+1) /\
  round_ratio k 0 n 1 = if bias k <? e then infinity k 0 else packed k e q.
Proof.
  intros I N E Scale q. assert (F : 0 < frac_bits k < 63 /\ 64 < bias k) by (destruct k; cbn in *; lia).
  pose proof (Z.log2_spec n N) as Range. rewrite <- E in Range.
  assert (P : 0 <= e) by (rewrite E; apply Z.log2_nonneg).
  destruct (scaled n 1 _ _ _ N ltac:(lia) Scale) as (A & C & _ & Num & Den).
  assert (U : forall i, 0 <= i -> c * 2^i = 2^(Z.max (-(frac_bits k-e)) 0+i)).
  { intros i H. rewrite Den,Z.mul_1_l,Z.pow_add_r by lia. reflexivity. }
  assert (Bounds : 2^frac_bits k <= a / c < 2^(frac_bits k+1)).
  { split; [apply Z.div_le_lower_bound|apply Z.div_lt_upper_bound]; try lia; rewrite U,Num by lia.
    - replace (Z.max (-(frac_bits k-e)) 0+frac_bits k) with (e+Z.max (frac_bits k-e) 0) by lia.
      rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia|lia].
    - replace (Z.max (-(frac_bits k-e)) 0+(frac_bits k+1)) with (e+1+Z.max (frac_bits k-e) 0) by lia.
      rewrite Z.pow_add_r by lia. apply Z.mul_lt_mono_pos_r; [apply Z.pow_pos_nonneg; lia|lia]. }
  assert (Q : 2^frac_bits k <= q <= 2^(frac_bits k+1)) by (unfold q,round_even; destruct (_ || _); lia).
  split; [exact Q|]. unfold round_ratio,ilog.
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),(proj2 (Z.leb_gt n 0) N).
  change (1 <=? 0) with false. change (Z.log2 1) with 0. cbv iota zeta. rewrite Z.sub_0_r, <- E.
  assert (First : scale n 1 (-e) = (n,2^e)).
  { unfold scale. destruct (Z.leb_spec 0 (-e)); [replace e with 0 by lia; now rewrite Z.shiftl_0_r|].
    rewrite Z.opp_involutive,Z.shiftl_mul_pow2 by lia. now rewrite Z.mul_1_l. }
  rewrite First. cbv iota zeta. rewrite (proj2 (Z.ltb_ge n (2^e)) ltac:(lia)),Z.max_l by lia.
  replace (-(e-frac_bits k)) with (frac_bits k-e) by lia. rewrite Scale. cbv iota zeta. fold q.
  unfold packed,exponent_shift. rewrite I,Z.add_0_r.
  assert (Zero : sign_bits k 0 = 0) by (destruct k; reflexivity). rewrite Zero.
  destruct (Z.leb_spec (2^(frac_bits k+1)) q).
  - replace q with (2^(frac_bits k+1)) by lia.
    rewrite Z.shiftr_div_pow2,Z.pow_add_r by lia. rewrite Z.div_mul by lia. cbv iota zeta.
    destruct (Z.ltb_spec (bias k) (e+1)),(Z.ltb_spec (bias k) e); try lia; try reflexivity.
    + replace e with (bias k) by lia. destruct k; try discriminate; reflexivity.
    + rewrite Z.ltb_irrefl. cbv iota zeta. rewrite !Z.shiftl_mul_pow2 by lia. ring.
  - cbv iota zeta. destruct (bias k <? e); [reflexivity|].
    rewrite (proj2 (Z.ltb_ge q (2^frac_bits k)) ltac:(lia)). cbv iota zeta.
    rewrite !Z.shiftl_mul_pow2 by lia. ring.
Qed.

Lemma power_factor i j : 0 <= i <= j -> (2^i | 2^j).
Proof. intro H. exists (2^(j-i)). rewrite <- Z.pow_add_r by lia. f_equal; lia. Qed.

Lemma exact_difference k n : integer_bit k = 0 -> 0 <= n < 2^63 -> (2^(63-frac_bits k) | n) ->
  ieee_to_int k (round_ratio k 0 n 1) = Some n.
Proof.
  intros I N Div. destruct (Z.eq_dec n 0) as [->|Ne]; [destruct k; reflexivity|].
  assert (F : 0 < frac_bits k < 63 /\ 64 < bias k) by (destruct k; cbn in *; lia).
  set (e := Z.log2 n). assert (E : 0 <= e < 63).
  { split; [apply Z.log2_nonneg|apply Z.log2_lt_pow2; lia]. }
  destruct (scale n 1 (frac_bits k-e)) as [a c] eqn:S.
  destruct (pack_integer k n e a c I ltac:(lia) eq_refl S) as [Q Pack].
  destruct (scaled n 1 _ _ _ ltac:(lia) ltac:(lia) S) as (A & C & _ & Num & Den).
  rewrite Z.mul_1_l in Den. assert (D : (c | n)).
  { eapply Z.divide_trans; [|exact Div]. rewrite Den; apply power_factor; lia. }
  destruct D as [q D]. set (b := 2^Z.max (frac_bits k-e) 0) in *.
  assert (R : round_even a c = q*b).
  { replace a with (q*b*c) by (rewrite Num,D; ring). unfold round_even. rewrite Z.div_mul,Z.mod_mul by lia.
    rewrite (proj2 (Z.ltb_ge c (2*0)) ltac:(lia)),(proj2 (Z.eqb_neq (2*0) c) ltac:(lia)). reflexivity. }
  rewrite R in Q,Pack. assert (Top : q*b < 2^(frac_bits k+1)).
  { apply Z.mul_lt_mono_pos_r with (p:=c); [lia|]. replace (q*b*c) with (n*b) by (rewrite D; ring).
    rewrite Den, <- Z.pow_add_r by lia. replace (frac_bits k+1+Z.max (-(frac_bits k-e)) 0)
      with (e+1+Z.max (frac_bits k-e) 0) by lia. rewrite Z.pow_add_r by lia.
    apply Z.mul_lt_mono_pos_r; [unfold b; apply Z.pow_pos_nonneg; lia|apply (proj2 (Z.log2_spec n ltac:(lia)))]. }
  unfold ieee_to_int. rewrite Pack,(proj2 (Z.ltb_ge (bias k) e) ltac:(lia)),(normal_decode k e (q*b) I ltac:(lia) ltac:(lia)).
  cbv iota zeta beta delta [finite_ratio scale].
  destruct (Z.leb_spec 0 (e-frac_bits k)); cbv iota zeta; change (1-2*0) with 1; rewrite Z.mul_1_l,Z.shiftl_mul_pow2 by lia; f_equal.
  - unfold b. rewrite Z.max_r,Z.div_1_r by lia. rewrite Z.max_l in Den by lia. rewrite D,Den.
    replace (-(frac_bits k-e)) with (e-frac_bits k) by lia. ring.
  - rewrite Z.max_r in Den by lia. unfold b. rewrite Z.max_l,Z.mul_1_l by lia.
    replace (-(e-frac_bits k)) with (frac_bits k-e) by lia. rewrite Z.div_mul by (apply Z.pow_nonzero; lia).
    rewrite D,Den. now rewrite Z.mul_1_r.
Qed.

Lemma large_packed k e q : integer_bit k = 0 -> 63 <= e <= bias k ->
  2^frac_bits k <= q < 2^(frac_bits k+1) ->
  signed_truncation (2^63) (ieee_to_int k (packed k e q)) = 2^63.
Proof.
  intros I E Q. assert (F : 0 < frac_bits k < 63) by (destruct k; cbn in *; lia).
  unfold ieee_to_int. rewrite (normal_decode k e q I ltac:(lia) Q).
  cbv iota zeta beta delta [finite_ratio scale]. rewrite (proj2 (Z.leb_le 0 (e-frac_bits k)) ltac:(lia)).
  cbv iota zeta beta delta [signed_truncation]. change (1-2*0) with 1. rewrite Z.mul_1_l,Z.div_1_r,Z.shiftl_mul_pow2 by lia.
  assert (High : 2^63 <= q*2^(e-frac_bits k)).
  { eapply Z.le_trans with (m:=2^(frac_bits k+(e-frac_bits k))); [apply Z.pow_le_mono_r; lia|].
    rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia|lia]. }
  now rewrite (proj2 (Z.ltb_ge _ _) High),andb_false_r.
Qed.

Lemma subtract_round k n : integer_bit k = 0 -> 0 <= n -> (2^(63-frac_bits k) | n) ->
  signed_truncation (2^63) (ieee_to_int k (round_ratio k 0 n 1)) = signed_truncation (2^63) (Some n).
Proof.
  intros I N Div. destruct (Z_lt_dec n (2^63)) as [Low|High]; [now rewrite exact_difference by auto|].
  assert (F : 0 < frac_bits k < 63 /\ 64 < bias k) by (destruct k; cbn in *; lia).
  set (e := Z.log2 n). assert (E : 63 <= e) by (apply Z.log2_le_pow2; lia).
  destruct (scale n 1 (frac_bits k-e)) as [a c] eqn:S.
  destruct (pack_integer k n e a c I ltac:(lia) eq_refl S) as [Q Pack].
  replace (signed_truncation (2^63) (Some n)) with (2^63) by
    (unfold signed_truncation; now rewrite (proj2 (Z.ltb_ge n (2^63)) ltac:(lia)),andb_false_r).
  rewrite Pack. destruct (Z.ltb_spec (bias k) e); [destruct k; reflexivity|].
  destruct (Z.eq_dec (round_even a c) (2^(frac_bits k+1))) as [->|Ne]; [|apply large_packed; lia].
  destruct (Z.eq_dec e (bias k)) as [->|Ne]; [destruct k; try discriminate; reflexivity|].
  replace (packed k e (2^(frac_bits k+1))) with (packed k (e+1) (2^frac_bits k)) by
    (unfold packed; rewrite Z.pow_add_r by lia; ring).
  apply large_packed; try lia. split; [lia|apply Z.pow_lt_mono_r; lia].
Qed.

(** A significand has one more bit than the fraction field. A value
    at least as large as the signed limit must therefore have enough
    trailing zeros to make the subtraction exact within range. *)
Lemma high_ratio k x s q p n d : integer_bit k = 0 -> fits k x ->
  decode k x = (s,Finite q p) -> signed_ratio s q p = (n,d) -> 2^63*d <= n ->
  d = 1 /\ (2^(63-frac_bits k) | n-2^63).
Proof.
  intros I X D R High. assert (F : 0 < frac_bits k < 63) by (destruct k; cbn in *; lia).
  destruct (decoded _ _ _ _ X D) as [Sign Pos]. change (0 <= q) in Pos.
  assert (Q : q < 2^(frac_bits k+1)).
  { unfold decode,exponent_shift in D. rewrite I,Z.add_0_r in D.
    assert (M : Z.land x (2^frac_bits k-1) < 2^frac_bits k).
    { change (Z.land x (Z.pred (2^frac_bits k)) < 2^frac_bits k).
      rewrite <- Z.ones_equiv,Z.land_ones by lia. apply Z.mod_pos_bound,Z.pow_pos_nonneg; lia. }
    rewrite Z.pow_add_r by lia. repeat match type of D with context [if ?t then _ else _] => destruct t end;
      try discriminate; injection D; lia. }
  unfold signed_ratio,finite_ratio in R. destruct (scale q 1 p) as [a c] eqn:S. injection R as <- <-.
  destruct (scale_positive q 1 p a c Pos ltac:(lia) S) as [A C].
  change (2^63*c <= (1-2*s)*a) in High.
  change (c = 1 /\ (2^(63-frac_bits k) | (1-2*s)*a-2^63)).
  assert (Zero : s = 0) by (destruct (Z.eq_dec s 1) as [->|]; lia). subst s.
  change (1-2*0) with 1 in *. rewrite Z.mul_1_l in *.
  unfold scale in S. destruct (Z.leb_spec 0 p).
  - injection S as <- <-. rewrite Z.shiftl_mul_pow2 in * by lia. split; [reflexivity|].
    assert (P : 63-frac_bits k <= p).
    { destruct (Z_lt_dec p (63-frac_bits k)); [|lia].
      pose proof (proj1 (Z.mul_lt_mono_pos_r (2^p) _ _ (Z.pow_pos_nonneg 2 p ltac:(lia) ltac:(lia))) Q) as B.
      rewrite <- Z.pow_add_r in B by lia. pose proof (Z.pow_le_mono_r 2 (frac_bits k+1+p) 63 ltac:(lia) ltac:(lia)). lia. }
    apply Z.divide_sub_r; [apply Z.divide_mul_r|]; apply power_factor; lia.
  - injection S as <- <-. pose proof (Z.pow_le_mono_r 2 (frac_bits k+1) 63 ltac:(lia) ltac:(lia)). lia.
Qed.

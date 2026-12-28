(** A cast can copy a floating-point bit pattern into an integer
    register without masking it. We show that the IEEE operations
    already produce a pattern of the right width, even when rounding
    carries into the exponent or the result is a NaN. *)

From Stdlib Require Import ZArith Lia Bool.
From Nanofil Require Import Ieee.
Local Open Scope Z_scope.

Definition fits k x := 0 <= x < 2^(exponent_shift k + exp_bits k + 1).

Lemma scaled n d t a c : 0 < n -> 0 < d -> scale n d t = (a,c) ->
  0 < a /\ 0 < c /\ Z.log2 a - Z.log2 c = Z.log2 n - Z.log2 d + t /\
  a = n * 2^(Z.max t 0) /\ c = d * 2^(Z.max (-t) 0).
Proof.
  intros N D. unfold scale. destruct (0 <=? t) eqn:T; intro E; injection E as <- <-.
  - apply Z.leb_le in T. rewrite Z.shiftl_mul_pow2, Z.log2_mul_pow2 by lia.
    rewrite Z.max_l, Z.max_r by lia. pose proof (Z.pow_pos_nonneg 2 t ltac:(lia) T). nia.
  - apply Z.leb_gt in T. rewrite Z.shiftl_mul_pow2, Z.log2_mul_pow2 by lia.
    rewrite Z.max_r, Z.max_l by lia. pose proof (Z.pow_pos_nonneg 2 (-t) ltac:(lia) ltac:(lia)). nia.
Qed.

Lemma ratio_upper n d t u a c b h j : 0 < n -> 0 < d -> 0 <= j -> t <= u+j ->
  scale n d t = (a,c) -> scale n d u = (b,h) -> b < h -> a < c * 2^j.
Proof.
  intros N D J T S R B.
  destruct (scaled _ _ _ _ _ N D S) as (_ & _ & _ & -> & ->).
  destruct (scaled _ _ _ _ _ N D R) as (_ & _ & _ & -> & ->).
  apply Z.mul_lt_mono_pos_r with (p:=2^Z.max u 0) ; [apply Z.pow_pos_nonneg; lia|].
  eapply Z.lt_le_trans with (m:=d * 2^Z.max (-u) 0 * 2^Z.max t 0).
  - rewrite Z.mul_shuffle0. apply Z.mul_lt_mono_pos_r; [apply Z.pow_pos_nonneg; lia|exact B].
  - rewrite <- !Z.mul_assoc, <- !Z.pow_add_r by lia.
    apply Z.mul_le_mono_nonneg_l; [lia|apply Z.pow_le_mono_r; lia].
Qed.

(** Rounding can add one to the largest significand. If that happens,
    the next exponent is large enough for a normal number. *)
Lemma rounded k n d b h e a c : 0 < n -> 0 < d ->
  scale n d (-(Z.log2 n - Z.log2 d)) = (b,h) ->
  e = (if b <? h then Z.log2 n - Z.log2 d - 1 else Z.log2 n - Z.log2 d) ->
  scale n d (-(Z.max e (1-bias k) - frac_bits k)) = (a,c) ->
  0 <= round_even a c <= 2^(frac_bits k+1) /\
  (2^(frac_bits k+1) <= round_even a c -> 1-bias k <= e+1).
Proof.
  intros N D R E S. destruct (scaled _ _ _ _ _ N D S) as (A & C & L & _).
  assert (F : 0 < frac_bits k) by (destruct k; cbn; lia).
  assert (Q : 0 <= a/c <= round_even a c /\ round_even a c <= a/c + 1).
  { pose proof (Z.div_pos a c ltac:(lia) C). unfold round_even. destruct (_ || _); lia. }
  assert (Less : forall j, 0 <= j -> Z.log2 a < j + Z.log2 c -> a/c < 2^j).
  { intros j J H. apply Z.div_lt_upper_bound; auto.
    apply Z.nle_gt. intro Bad. apply Z.log2_le_mono in Bad. rewrite Z.log2_mul_pow2 in Bad by lia. lia. }
  destruct (b <? h) eqn:T.
  - assert (B : a/c < 2^(frac_bits k+1)).
    { apply Z.div_lt_upper_bound; auto. eapply ratio_upper; [exact N|exact D|lia| |exact S|exact R|now apply Z.ltb_lt]. lia. }
    split; [lia|]. intro Big. apply Z.nlt_ge. intro Small.
    specialize (Less (frac_bits k) ltac:(lia) ltac:(lia)). rewrite Z.pow_add_r in Big by lia.
    pose proof (Z.pow_pos_nonneg 2 (frac_bits k) ltac:(lia) ltac:(lia)). lia.
  - pose proof (Less (frac_bits k+1) ltac:(lia) ltac:(lia)). split; [lia|].
    intro Big. apply Z.nlt_ge. intro Small.
    specialize (Less (frac_bits k) ltac:(lia) ltac:(lia)). rewrite Z.pow_add_r in Big by lia.
    pose proof (Z.pow_pos_nonneg 2 (frac_bits k) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma sign_fits k s : 0 <= s <= 1 -> fits k (sign_bits k s).
Proof. intro S. unfold fits, sign_bits. destruct k; rewrite Z.shiftl_mul_pow2 by (cbn; lia); cbn; lia. Qed.

Lemma infinity_fits k s : 0 <= s <= 1 -> fits k (infinity k s).
Proof. intro S. unfold fits, infinity, sign_bits. destruct k; rewrite !Z.shiftl_mul_pow2 by (cbn; lia); cbn; lia. Qed.

Lemma ratio_fits k s n d : 0 <= s <= 1 -> 0 <= n -> 0 < d -> fits k (round_ratio k s n d).
Proof.
  intros Sign N D. unfold round_ratio. destruct (n =? 0) eqn:Z; [now apply sign_fits|].
  apply Z.eqb_neq in Z. unfold ilog.
  rewrite (proj2 (Z.leb_gt n 0) ltac:(lia)), (proj2 (Z.leb_gt d 0) D).
  destruct (scale _ _ _) as [b h] eqn:R. cbv zeta iota.
  remember (if b <? h then Z.log2 n - Z.log2 d - 1 else Z.log2 n - Z.log2 d) as e.
  destruct (scale n d (- (Z.max e (1-bias k) - frac_bits k))) as [a c] eqn:U. cbv zeta iota.
  destruct (rounded k n d b h e a c ltac:(lia) D R Heqe U) as [Q Carry].
  remember (round_even a c) as q. clear - Sign Q Carry.
  destruct (if 2 ^ (frac_bits k + 1) <=? q then (Z.shiftr q 1, e + 1) else (q, Z.max e (1 - bias k))) as [m p] eqn:Fields.
  assert (B : 0 <= m < 2^(frac_bits k+1) /\ 1 - bias k <= p).
  { destruct (_ <=? q) eqn:T; injection Fields as <- <-.
    - apply Z.leb_le in T. specialize (Carry T). rewrite Z.shiftr_div_pow2 by lia.
      assert (q = 2^(frac_bits k+1)) by lia. subst q. split; [destruct k; cbn; lia|exact Carry].
    - apply Z.leb_gt in T. split; [lia|apply Z.le_max_r]. }
  destruct (bias k <? p) eqn:Over; [now apply infinity_fits|]. apply Z.ltb_ge in Over.
  clear Fields Q Carry. unfold fits, sign_bits. destruct (m <? _) eqn:T;
    [apply Z.ltb_lt in T|apply Z.ltb_ge in T]; destruct k;
    rewrite !Z.shiftl_mul_pow2 by (cbn; lia); cbn in *; lia.
Qed.

Lemma bits_log n x : 0 < n -> (0 <= x < 2^n <-> 0 <= x /\ Z.log2 x < n).
Proof.
  intros N. destruct (Z_lt_ge_dec 0 x) as [X|X]; [rewrite Z.log2_lt_pow2 by lia; tauto|].
  destruct (Z.eq_dec x 0); [subst; pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)); cbn; lia|lia].
Qed.

Lemma bits_or n x y : 0 < n -> 0 <= x < 2^n -> 0 <= y < 2^n ->
  0 <= Z.lor x y < 2^n /\ 0 <= Z.lxor x y < 2^n.
Proof.
  intro N. rewrite !bits_log by assumption. intros [A B] [C D].
  rewrite Z.lor_nonneg, Z.lxor_nonneg, Z.log2_lor by lia. pose proof (Z.log2_lxor _ _ A C). lia.
Qed.

(** Quieting a NaN sets a bit inside the existing significand. *)
Lemma quiet_fits k x : fits k x -> fits k (quiet k x).
Proof.
  intro H. unfold quiet. refine (proj1 (bits_or _ _ _ _ H _)); destruct k; cbn; lia.
Qed.

Lemma scale_positive n d t a b : 0 <= n -> 0 < d -> scale n d t = (a,b) -> 0 <= a /\ 0 < b.
Proof.
  intros N D. unfold scale. destruct (0 <=? t) eqn:T; intro E; injection E as <- <-.
  - split; [now apply Z.shiftl_nonneg|exact D].
  - apply Z.leb_gt in T. rewrite Z.shiftl_mul_pow2 by lia.
    pose proof (Z.pow_pos_nonneg 2 (-t) ltac:(lia) ltac:(lia)). nia.
Qed.

Definition magnitude t := match t with Finite n _ => 0 <= n | _ => True end.
Lemma decoded k x s t : fits k x -> decode k x = (s,t) -> 0 <= s <= 1 /\ magnitude t.
Proof.
  unfold fits, decode. intros X E. injection E as <- <-. split.
  - rewrite Z.shiftr_div_pow2 by (destruct k; cbn; lia).
    split; [apply Z.div_pos|apply Z.lt_succ_r, Z.div_lt_upper_bound]; destruct k; cbn in *; lia.
  - repeat match goal with |- context[if ?c then _ else _] => destruct c end;
      cbn [magnitude]; try exact I.
    + apply Z.land_nonneg. left. lia.
    + assert (0 <= Z.land x (2 ^ frac_bits k - 1)) by (apply Z.land_nonneg; left; lia).
      destruct k; cbn [frac_bits] in *; lia.
Qed.

Lemma invalid_fits k : fits k (invalid k).
Proof. apply quiet_fits, infinity_fits. lia. Qed.

Lemma add_fits k sa ta sb tb : 0 <= sa <= 1 -> magnitude ta -> 0 <= sb <= 1 -> magnitude tb ->
  fits k (binary_add k sa ta sb tb).
Proof.
  intros A X B Y. destruct ta as [| |na pa], tb as [| |nb pb]; cbn [binary_add magnitude] in *;
    try apply invalid_fits; try (apply infinity_fits; lia).
  - destruct (negb _); [apply invalid_fits|apply infinity_fits; lia].
  - unfold signed_ratio, finite_ratio. destruct (scale na _ _) as [a c] eqn:C, (scale nb _ _) as [b d] eqn:D.
    pose proof (scale_positive _ 1 _ _ _ X ltac:(lia) C).
    pose proof (scale_positive _ 1 _ _ _ Y ltac:(lia) D).
    apply ratio_fits; [repeat match goal with |- context[if ?t then _ else _] => destruct t end; lia|lia|nia].
Qed.

Lemma binary_fits k o sa ta sb tb : 0 <= sa <= 1 -> magnitude ta -> 0 <= sb <= 1 -> magnitude tb ->
  fits k (binary o k sa ta sb tb).
Proof.
  intros A X B Y. assert (S : 0 <= Z.lxor sa sb <= 1).
  { destruct (bits_or 1 sa sb ltac:(lia) ltac:(lia) ltac:(lia)); lia. }
  destruct o; cbn [binary]; try solve [apply add_fits; auto; lia].
  all: repeat match goal with |- fits _ (if ?t then _ else _) => destruct t eqn:? end;
    try solve [apply invalid_fits|apply infinity_fits; assumption|apply sign_fits; assumption].
  all: destruct ta as [| |na pa], tb as [| |nb pb]; try apply invalid_fits;
    cbn [magnitude] in *; unfold finite_ratio;
    destruct (scale na _ _) as [a c] eqn:C, (scale nb _ _) as [b d] eqn:D;
    pose proof (scale_positive _ 1 _ _ _ X ltac:(lia) C);
    pose proof (scale_positive _ 1 _ _ _ Y ltac:(lia) D).
  - apply ratio_fits; nia.
  - assert (nb <> 0) by (intro E; subst; discriminate).
    pose proof (scaled nb 1 _ _ _ ltac:(lia) ltac:(lia) D). apply ratio_fits; nia.
Qed.

Lemma ieee_binary_fits k o a b : fits k a -> fits k b -> fits k (ieee_binary k o a b).
Proof.
  intros A B. unfold ieee_binary. destruct (decode k a) as [sa ta] eqn:X, (decode k b) as [sb tb] eqn:Y.
  destruct (decoded _ _ _ _ A X), (decoded _ _ _ _ B Y).
  destruct ta, tb; try solve [apply binary_fits; assumption|apply quiet_fits; assumption].
  destruct k; [exact (quiet_fits _ _ A)|exact (quiet_fits _ _ A)|]. unfold x87_nan. apply quiet_fits.
  repeat match goal with |- context[if ?t then _ else _] => destruct t end; assumption.
Qed.

Lemma convert_fits k j x : fits k x -> fits j (ieee_convert k j x).
Proof.
  intro X. unfold ieee_convert. destruct (decode k x) as [s t] eqn:E.
  destruct (decoded _ _ _ _ X E) as [S M]. destruct t as [| |n p].
  - now apply infinity_fits.
  - apply quiet_fits. refine (proj1 (bits_or _ _ _ _ (infinity_fits j _ S) _)); [destruct j; cbn; lia|].
    replace (2^frac_bits k - 1) with (Z.ones (frac_bits k)) by (rewrite Z.ones_equiv; lia).
    rewrite Z.land_ones by (destruct k; cbn; lia).
    pose proof (Z.mod_pos_bound x (2^frac_bits k) ltac:(destruct k; cbn; lia)).
    unfold exponent_shift. destruct k,j; cbn [frac_bits exp_bits integer_bit] in *;
      repeat match goal with |- context[if ?c then _ else _] => destruct c eqn:T; try discriminate T end;
      rewrite ?Z.shiftl_mul_pow2, ?Z.shiftr_div_pow2 by lia; cbn in H |- *; try lia.
    all: split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia.
  - unfold finite_ratio. destruct (scale _ _ _) as [a b] eqn:R.
    destruct (scale_positive n 1 p _ _ M ltac:(lia) R). now apply ratio_fits.
Qed.

Lemma sqrt_fits k x : fits k x -> fits k (ieee_sqrt k x).
Proof.
  intro X. unfold ieee_sqrt. destruct (decode k x) as [s [| |n p]] eqn:E.
  - destruct (s =? 1); [apply invalid_fits|assumption].
  - now apply quiet_fits.
  - destruct n; [assumption| |]; destruct (s =? 1); try apply invalid_fits.
    all: destruct (Z.even p); cbv iota zeta;
      match goal with |- context[Z.sqrt ?m] => pose proof (Z.sqrt_nonneg m); remember (Z.sqrt m) as q end;
      destruct (q*q =? _); cbv iota zeta;
      match goal with |- context[scale ?a ?b ?t] => destruct (scale a b t) as [u v] eqn:U;
        destruct (scale_positive a b t u v ltac:(lia) ltac:(lia) U); apply ratio_fits; lia end.
Qed.

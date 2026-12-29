(** The unsigned conversion compares its input with the signed limit.
    An unordered comparison takes the direct path, so a NaN returns
    the indefinite integer. Positive infinity takes the subtraction
    path, where complementing the top bit turns that integer into zero. *)

From Stdlib Require Import ZArith Lia Bool.
From Nanofil Require Import Ieee Ops Syntax.
From Backend Require Import Amd64Word Amd64Checks LocatedFloat SelectSubtract.
Local Open Scope Z_scope.

Definition limit k := ieee_from_int k (2^63).
Definition below k x := (ieee_compare k FUnord x (limit k) =? 1) || (ieee_compare k FLt x (limit k) =? 1).
Definition trunc k x := signed_truncation (2^63) (ieee_to_int k x).
Definition restore n := wrap S64 (Z.lxor (wrap S64 n) (2^63)).

Lemma restore_high n : 0 <= n <= 2^63 -> restore n = wrap S64 (n+2^63).
Proof.
  intro N. destruct (Z.eq_dec n (2^63)) as [->|Ne]; [reflexivity|].
  unfold restore. rewrite (wrap_small S64 n) by (cbn; lia). rewrite Z.add_nocarry_lxor; [reflexivity|].
  apply Z.eqb_eq. rewrite mask_clear by lia. apply negb_true_iff,Z.testbit_false; [lia|].
  now rewrite Z.div_small by lia.
Qed.

Lemma positive_inf k x : integer_bit k = 0 -> decode k x = (0,Inf) -> x = infinity k 0.
Proof.
  intro I. unfold decode,exponent_shift. rewrite I,Z.add_0_r.
  assert (F : 0 < frac_bits k /\ 0 < exp_bits k) by (destruct k; cbn; lia).
  assert (Mask : forall a b, 0 <= b -> Z.land a (2^b-1) = a mod 2^b).
  { intros a b H. rewrite <- Z.land_ones,Z.ones_equiv by lia. reflexivity. }
  rewrite !Mask,!Z.shiftr_div_pow2,Z.pow_add_r, <- Z.div_div by (try apply Z.pow_nonzero; try apply Z.pow_pos_nonneg; lia).
  destruct (Z.eqb_spec (x / 2^frac_bits k mod 2^exp_bits k) (2^exp_bits k-1));
    [destruct (Z.eqb_spec (x mod 2^frac_bits k) 0)|destruct (_ =? _)]; try discriminate.
  injection 1 as Sign.
  pose proof (Z.div_mod x (2^frac_bits k) ltac:(apply Z.pow_nonzero; lia)).
  pose proof (Z.div_mod (x/2^frac_bits k) (2^exp_bits k) ltac:(apply Z.pow_nonzero; lia)).
  destruct k; try discriminate; cbn [exp_bits frac_bits] in *; vm_compute in I |- *; lia.
Qed.

Lemma limit_finite k x s q p a d : integer_bit k = 0 -> fits k x -> decode k x = (s,Finite q p) ->
  finite_ratio q p = (a,d) ->
  let n := (1-2*s)*a in let z := (1-2*s)*(a/d) in
  if n <? 2^63*d then (2^63 <=? z) = false else
    (2^63 <=? z) = true /\ restore (trunc k (ieee_binary k FSub x (limit k))) =
      wrap S64 (signed_truncation (2^63) (Some (z-2^63))+2^63).
Proof.
  intros I X D R n z. destruct (decoded _ _ _ _ X D) as [Sign Pos].
  destruct (scale_positive q 1 p a d Pos ltac:(lia) R) as [A B].
  assert (S : signed_ratio s q p = (n,d)) by (unfold signed_ratio; now rewrite R).
  destruct (Z.ltb_spec n (2^63*d)) as [Low|High].
  - apply Z.leb_gt. unfold z,n in *. destruct (Z.eq_dec s 0) as [->|Ne].
    + change (1-2*0) with 1 in *. rewrite Z.mul_1_l in *. apply Z.div_lt_upper_bound; lia.
    + pose proof (Z.div_pos a d A B). replace s with 1 by lia. lia.
  - destruct (high_ratio _ _ _ _ _ _ _ I X D S High) as [-> Div]. unfold z. rewrite Z.div_1_r. fold n.
    split; [apply Z.leb_le; lia|].
    assert (Limit : decode k (limit k) = (0,Finite (2^frac_bits k) (63-frac_bits k))) by (destruct k; try discriminate; reflexivity).
    assert (Neg : signed_ratio (1-0) (2^frac_bits k) (63-frac_bits k) = (-2^63,1)) by
      (destruct k; [vm_compute; reflexivity|vm_compute; reflexivity|discriminate I]).
    unfold ieee_binary. rewrite D,Limit. cbv iota zeta beta delta [binary binary_add]. rewrite S,Neg. cbv iota zeta.
    replace (n*1 + -2^63*1) with (n-2^63) by ring.
    assert (SignBit : (s =? 1) = false) by (apply Z.eqb_neq; intro E; unfold n in High; rewrite E in High; lia).
    rewrite (proj2 (Z.ltb_ge (n-2^63) 0) ltac:(lia)),SignBit,andb_false_r,Z.abs_eq by lia.
    unfold trunc. change (1*1) with 1. rewrite subtract_round by (try assumption; lia).
    apply restore_high. unfold signed_truncation. destruct (_ && _)%bool eqn:E; [apply andb_true_iff in E as [_ E]; apply Z.ltb_lt in E|]; lia.
Qed.

Theorem unsigned_agrees k x : integer_bit k = 0 -> fits k x ->
  (if below k x then wrap S64 (trunc k x) else restore (trunc k (ieee_binary k FSub x (limit k)))) =
  wrap S64 (sse_integer k Unsigned L x (2^64)).
Proof.
  intros I X. assert (Limit : decode k (limit k) = (0,Finite (2^frac_bits k) (63-frac_bits k))) by
    (destruct k; try discriminate; reflexivity).
  assert (Ratio : signed_ratio 0 (2^frac_bits k) (63-frac_bits k) = (2^63,1)) by
    (destruct k; [vm_compute; reflexivity|vm_compute; reflexivity|discriminate I]).
  unfold below,ieee_compare,sse_integer. destruct (decode k x) as [s t] eqn:D. rewrite Limit.
  assert (NotInf : x <> infinity k 0 \/ (s = 0 /\ t = Inf)).
  { destruct (Z.eq_dec x (infinity k 0)) as [->|]; [right|auto].
    assert (InfBits : decode k (infinity k 0) = (0,Inf)) by (destruct k; reflexivity).
    rewrite InfBits in D. now injection D as <- <-. }
  destruct t as [| |q p].
  - destruct (decoded _ _ _ _ X D) as [Sign _]. destruct (Z.eq_dec s 0) as [->|Ne].
    + rewrite (positive_inf _ _ I D). destruct k; [vm_compute; reflexivity|vm_compute; reflexivity|discriminate I].
    + replace s with 1 in D |- * by lia. unfold trunc,ieee_to_int. rewrite D,(proj2 (Z.eqb_neq x (infinity k 0)) ltac:(tauto)). reflexivity.
  - unfold trunc,ieee_to_int. rewrite D,(proj2 (Z.eqb_neq x (infinity k 0)) ltac:(intuition discriminate)). reflexivity.
  - destruct (finite_ratio q p) as [a d] eqn:R. pose proof (limit_finite _ _ _ _ _ _ _ I X D R) as H.
    assert (S : signed_ratio s q p = ((1-2*s)*a,d)) by (unfold signed_ratio; now rewrite R).
    rewrite S,Ratio. cbv iota zeta in H |- *. rewrite Z.mul_1_r.
    unfold ieee_to_int at 1. rewrite D,R. cbv iota zeta.
    destruct (Z.compare_spec ((1-2*s)*a) (2^63*d)) as [Eq|Lt|Gt].
    + rewrite (proj2 (Z.ltb_ge ((1-2*s)*a) (2^63*d)) ltac:(lia)) in H. rewrite (proj1 H). exact (proj2 H).
    + rewrite (proj2 (Z.ltb_lt _ _) Lt) in H. rewrite H. unfold trunc,ieee_to_int. now rewrite D,R.
    + rewrite (proj2 (Z.ltb_ge ((1-2*s)*a) (2^63*d)) ltac:(lia)) in H. rewrite (proj1 H). exact (proj2 H).
Qed.

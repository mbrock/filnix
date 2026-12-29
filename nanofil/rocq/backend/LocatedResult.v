(** When an instruction writes a [[temporary]], its result must fit
    the destination even if the next instruction omits a narrowing
    move. We prove this for each operation that returns a value.
    Calls and fresh allocations bind their results separately. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics Machine Steps Validate.
From Backend Require Import LocatedFloat LocatedMemory.
Import ListNotations.
Local Open Scope Z_scope.

(** A function can receive a pointer as an integer, so its address
    must fit in 64 bits. We need no such bound for pointers used only
    to justify a call or a memory access. A [[limit]] can take the
    place of a long integer without representing a number. *)
Definition form k x := match k, x with
  | (W | Single), WInt n => 0 <= n < 2^32
  | (L | Double), WInt n => 0 <= n < 2^64
  | Extended, WInt n => 0 <= n < 2^80
  | L, WLimit _ _ => True
  | P, WPtr p => pointer_bound p
  | (A | F), WPtr _ => True
  | _, _ => False
  end.

Lemma compare_range c k x y b : cond_bit c k x y = Some b -> 0 <= b <= 1.
Proof. intro H. destruct c; unfold cond_bit in H; try discriminate; cases H; injection H as <-; lia. Qed.

Lemma comparison_range c k x y : 0 <= float_compare c k x y <= 1.
Proof.
  unfold float_compare, ieee_compare. destruct (fcond_of c); [|lia].
  destruct (decode k x), (decode k y). destruct (condition _ _); lia.
Qed.

Lemma arithmetic_range n x y : 0 < n -> 0 <= x < 2^n -> 0 <= y < 2^n ->
  0 <= Z.land x y < 2^n /\ 0 <= Z.lor x y < 2^n /\ 0 <= Z.lxor x y < 2^n /\
  0 <= unsigned_division Z.div x y < 2^n /\ 0 <= unsigned_division Z.modulo x y < 2^n.
Proof.
  intros N X Y. destruct (bits_or n x y N X Y).
  assert (Z.land x y <= y).
  { apply (Z.ldiff_le _ _ (proj1 Y)). apply Z.bits_inj'. intros i Hi.
    rewrite Z.ldiff_spec, Z.land_spec, Z.bits_0. destruct (Z.testbit x i), (Z.testbit y i); reflexivity. }
  assert (0 <= Z.land x y) by (apply Z.land_nonneg; lia).
  unfold unsigned_division. destruct (y =? 0) eqn:E; [lia|]. apply Z.eqb_neq in E.
  pose proof (Z.mod_pos_bound x y ltac:(lia)). pose proof (Z.div_pos x y ltac:(lia) ltac:(lia)).
  pose proof (Z.div_le_upper_bound x y x ltac:(lia) ltac:(nia)). lia.
Qed.

Lemma shift_range n x y : 0 < n -> 0 <= x < 2^n -> 0 <= x / 2^(y mod n) < 2^n.
Proof.
  intros N X. pose proof (Z.mod_pos_bound y n N).
  pose proof (Z.pow_pos_nonneg 2 (y mod n) ltac:(lia) ltac:(lia)).
  split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia].
Qed.

Ltac split_forms := repeat match goal with
  | H : Forall2 form (_::_) _ |- _ => inversion H; subst; clear H
  | H : Forall2 form [] _ |- _ => inversion H; subst; clear H
  | H : form _ ?x |- _ => is_var x; destruct x
  end; cbn [form pointer_bound ptr_addr] in *; try contradiction.

(** Copies and casts can return an operand unchanged. For these
    operations the argument classes supply the result bound. *)
Lemma alu_form o k cs xs x : op_result_ok o k = true -> op_arg_classes o k = Some cs ->
  Forall2 form cs xs -> alu o k xs = Some x -> form k x.
Proof.
  intros OK C Args H. destruct o; cbn [alu] in H; try discriminate;
    try solve [unfold alu in H; cases H; discriminate];
    destruct k; try discriminate OK; try discriminate C; injection C as <-; split_forms;
    try discriminate H; try solve [injection H as <-; assumption].
  all: try solve [match type of OK with
    | op_result_ok (Cmp _ ?j) _ = true => destruct j; discriminate
    | op_result_ok (Ext ?t) _ = true => destruct t; discriminate end].
  all: unfold alu, shift_factor, signed_division, modulus, class_bits in H; cbv beta iota zeta in H;
    cases H; injection H as <-;
    cbn [form pointer_bound ptr_addr]; try assumption;
    try solve [apply Z.mod_pos_bound; cbn; lia|lia].
  all: try match goal with E : cond_bit _ _ _ _ = Some _ |- _ =>
      pose proof (compare_range _ _ _ _ _ E); lia end.
  all: try match goal with A : 0 <= ?a < 2^?n, B : 0 <= ?b < 2^?n |- _ =>
      pose proof (arithmetic_range n a b ltac:(lia) A B); tauto end.
  all: try solve [apply shift_range; auto; lia].
  all: match goal with E : _ = Some ?z |- 0 <= ?z < _ => cases E; injection E as <-;
    first [apply Z.mod_pos_bound; lia|lia|apply shift_range; auto; lia] end.
Qed.

Ltac loaded_form M := first [exact (load_bound _ _ 4 M ltac:(lia)) |
  exact (load_bound _ _ 8 M ltac:(lia)) |exact (load_bound _ _ 10 M ltac:(lia)) |
  exact (atomic_bound _ _ M) | apply Z.mod_pos_bound; lia].

Lemma load_form t off k m a c x : op_result_ok (RawLoad t off) k = true -> canonical_memory m ->
  int_load_res t k m a c = Some (RVal x) -> form k x.
Proof.
  intros OK M H. destruct t, k; try discriminate OK;
    unfold int_load_res, extended, modulus in H; cbv iota zeta beta in H; cases H;
    injection H as <-; cbn [form]; loaded_form M.
Qed.

Lemma cas_form t off k m a c e n x m' : op_result_ok (RawCas t off) k = true -> canonical_memory m ->
  cas_res t k m a c e n = Some (RVal x,m') -> form k x.
Proof.
  intros OK M H. destruct t,k; try discriminate OK;
    unfold cas_res, extended, modulus in H; cbv iota zeta beta in H; cases H;
    injection H as <- _; cbn [form pointer_bound ptr_addr cas_bytes]; loaded_form M.
Qed.

Lemma va_form k m p x m' : canonical_memory m -> va_arg_res k p m = Some (RVal x,m') -> form k x.
Proof.
  intros M H. unfold va_arg_res in H. destruct k;
    cbv beta iota zeta delta [va_cell class_width] in H; cases H;
    injection H as <- <-; cbn [form pointer_bound ptr_addr width_bytes];
    match goal with E : store_res _ _ _ _ _ = Some (_,_) |- _ =>
      pose proof (stored_memory _ _ _ _ _ _ _ M E) as B; loaded_form B end.
Qed.

Lemma renew_form r p m x : renew_res r p m = Some (RVal x) -> form A x.
Proof.
  intro H. destruct r as [u|why|why]; [injection H as <-; exact I| |discriminate].
  unfold renew_res in H. destruct (ptr_cap p); try (destruct (object_region _ _) as [reg|];
    [destruct (r_life reg)|]); destruct why; discriminate.
Qed.

Lemma int_form o k cs xs m x m' : canonical_memory m -> op_result_ok o k = true ->
  op_arg_classes o k = Some cs -> Forall2 form cs xs ->
  op_res_int o k xs m = Some (OpRes (RVal x) m') -> form k x.
Proof.
  intros M OK C Args H. destruct o; unfold op_res_int in H; cbv beta iota zeta in H; try discriminate;
    try solve [cases H; inversion H; subst; eapply alu_form; eassumption].
  all: unfold additive_res, half_res, checked_res, raw_res in H; cases H; inversion H; subst;
    try exact I; try solve [eapply alu_form; eassumption|eapply renew_form; eassumption|
      eapply load_form; eassumption|eapply pointer_load_bound; eassumption|
      cbn [form pointer_bound ptr_addr]; apply Z.mod_pos_bound; lia|cbn [form]; lia].
  all: try solve [match goal with E : _ = Some ?w |- form ?j ?w =>
    destruct j; cbv beta iota zeta in E; try discriminate; try solve [eapply alu_form; eassumption];
    cases E; injection E as <-; cbn [form pointer_bound ptr_addr]; apply Z.mod_pos_bound; lia end].
  all: match goal with Hc : cas_res _ _ _ _ _ _ _ = Some ?p |- _ =>
    destruct p as [r m1]; cbn [fst snd] in *; subst; eapply cas_form; eassumption end.
Qed.

Lemma neg_fits k x : fits k x -> fits k (ieee_neg k x).
Proof. intro X. refine (proj2 (bits_or _ _ _ _ X (sign_fits k 1 ltac:(lia)))). destruct k; cbn; lia. Qed.

Lemma float_form o k cs xs f z : fmt_of k = Some f -> op_arg_classes o k = Some cs ->
  Forall2 form cs xs -> float_arithmetic o f xs = Some z -> form k (WInt z).
Proof.
  intros K C A E. destruct o; cbn [float_arithmetic] in E; try discriminate;
    destruct k; try discriminate K; injection K as <-; injection C as <-; split_forms;
    injection E as <-; try assumption.
  all: match goal with
  | |- context[ieee_binary ?j ?o ?a ?b] => refine (ieee_binary_fits j o a b _ _); assumption
  | |- context[ieee_neg ?j ?a] => refine (neg_fits j a _); assumption end.
Qed.

Lemma converted_form o k cs a z : op_result_ok o k = true -> op_arg_classes o k = Some cs ->
  Forall2 form cs [WInt a] -> float_convert o k a = Some z -> form k (WInt z).
Proof.
  intros OK C A E. unfold float_convert in E. destruct k; try discriminate E;
    destruct o; try discriminate E; try match type of OK with op_result_ok (ExtF ?j) _ = true => destruct j end;
    try discriminate E; injection C as <-; inversion A; subst; injection E as <-.
  all: match goal with
  | |- context[ieee_convert ?j ?k ?x] => refine (convert_fits j k x _); assumption
  | |- context[ieee_sqrt ?j ?x] => refine (sqrt_fits j x _); assumption end.
Qed.

(** The evaluator dispatches on both the operation and the format.
    Only a successful value result can reach the destination. *)
Lemma result_form o k cs xs m x m' : canonical_memory m -> op_result_ok o k = true ->
  op_arg_classes o k = Some cs -> Forall2 form cs xs ->
  op_res o k xs m = Some (OpRes (RVal x) m') -> form k x.
Proof.
  intros M OK C A H. destruct o; unfold op_res in H; cbv beta iota zeta in H;
    try solve [eapply int_form; eassumption]; cases H; try solve [eapply int_form; eassumption];
    try solve [inversion H; subst; eapply float_form; eassumption];
    try solve [inversion H; subst; eapply converted_form; eassumption].
  all: try solve [match goal with Hc : va_arg_res _ _ _ = Some ?p |- _ => destruct p;
    inversion H; subst; eapply va_form; eassumption end].
  all: try solve [inversion H; subst; match goal with |- form _ (WInt (float_compare ?c ?f ?a ?b)) =>
    pose proof (comparison_range c f a b); destruct k, k0; try discriminate OK; cbn [form]; lia end].
  all: try solve [match goal with E : modulus ?dest = Some _ |- _ =>
    destruct dest; try discriminate OK; injection E as <-; inversion H; subst;
    cbn [form]; apply Z.mod_pos_bound; lia end].
  all: try solve [destruct k; try discriminate OK; unfold float_integer, modulus in H;
    cbv beta iota zeta in H; cases H; inversion H; subst; cbn [form]; apply Z.mod_pos_bound; lia].
  all: try solve [inversion H; subst; destruct k; try discriminate C; injection C as <-; inversion A; subst; assumption].
  all: inversion H; subst; destruct k; try discriminate; match goal with E : fmt_of _ = Some _ |- _ =>
    injection E as <-; unfold ieee_from_int; apply ratio_fits; [destruct (_ <? _); lia|lia|lia] end.
Qed.

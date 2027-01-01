(** A builtin can evaluate several expressions and emit a loop over
    vector lanes. Neither operation may replace the variadic cursor or
    the caller's return destination. We track those operands through
    successful calls and ignore branches that report an error. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerBuiltins CLowerScope CScopeRun.
From Frontend Require CScopeMemory.
Import ListNotations.

Section Builtins.
Hypothesis P : Helpers.
Variable cb : builtin_eval_cb.
Hypothesis Eval : forall e c s, keeps s (be_rval cb e c s).

Create HintDb fixed_scope discriminated.
#[local] Hint Resolve assign atomic atomic_load binary convert copy join load modify aligned store unary
  local_word CScopeMemory.typed CScopeMemory.access CScopeMemory.lanes_read
  CScopeMemory.lanes_write : fixed_scope.

(** Intermediate results either carry a state directly or can report
    an error. In both cases we establish the invariant before we split
    the result, so a later operation can start in that state. *)
Ltac builtin_steps :=
  lazymatch goal with
  | |- keeps _ (LOk _ _) => apply success; builtin_steps
  | |- keeps _ (LErr _) => apply failure
  | |- keeps _ (l_err _ _ _) => apply failure
  | |- CScopeMemory.unchanged _ (_,_) => unfold CScopeMemory.unchanged; cbn [snd]; same
  | |- ?pred (match ?r with _ => _ end) => CScopeMemory.step_case r; builtin_steps
  | |- operands (match ?r with _ => _ end) = _ => CScopeMemory.step_case r; builtin_steps
  | |- operands _ = operands _ => same
  | |- keeps ?s (?fn ?u) => refine (move s u _ _ _);
      [solve [eauto 2 with fixed_scope]|same]
  | |- CScopeMemory.unchanged ?s (?fn ?u) => unfold CScopeMemory.unchanged; transitivity (operands u);
      [change (CScopeMemory.unchanged u (fn u));
       lazymatch goal with
       | |- _ _ (l_here _) => apply here
       | |- _ _ (l_let _ _ _ _) => apply scope,let_scope
       | |- _ _ (l_offset _ _ _) => apply scope,offset
       | |- _ _ (l_label _) => reflexivity
       | |- _ _ (l_fresh _) => reflexivity
       | _ => solve [eauto 2 with fixed_scope] end|same]
  end.

(** The atomic helpers pass through temporary slots and register conversions.
    The shared contract covers the retry loop itself. *)
Lemma keeps_atomic_su_word : forall s p v ctx st0,
  keeps st0 (atomic_su_word s p v ctx st0).
Proof. intros. unfold atomic_su_word. builtin_steps. Qed.
#[local] Hint Resolve keeps_atomic_su_word : fixed_scope.

Lemma keeps_rmw_arg_aligned : forall p ctx st,
  keeps st (rmw_arg_aligned p ctx st).
Proof. intros. unfold rmw_arg_aligned. builtin_steps. Qed.
#[local] Hint Resolve keeps_rmw_arg_aligned : fixed_scope.

Lemma keeps_cas_equal : forall k a b st0,
  CScopeMemory.unchanged st0 (cas_equal k a b st0).
Proof. intros. unfold cas_equal. builtin_steps. Qed.
#[local] Hint Resolve keeps_cas_equal : fixed_scope.

Lemma keeps_to_bits_v : forall bits v st,
  CScopeMemory.unchanged st (to_bits_v bits v st).
Proof. intros. unfold to_bits_v. builtin_steps. Qed.
#[local] Hint Resolve keeps_to_bits_v : fixed_scope.

Lemma keeps_from_bits_v : forall bits b st,
  CScopeMemory.unchanged st (from_bits_v bits b st).
Proof. intros. unfold from_bits_v. builtin_steps. Qed.
#[local] Hint Resolve keeps_from_bits_v : fixed_scope.

Lemma keeps_cas_once : forall t addr e n ctx st0,
  keeps st0 (cas_once t addr e n ctx st0).
Proof. intros. unfold cas_once. builtin_steps. Qed.
#[local] Hint Resolve keeps_cas_once : fixed_scope.

Lemma keeps_atomic_rmw_value : forall family op which t addr v_expr v0 loc ctx st0,
  keeps st0 (atomic_rmw_value family op which t addr v_expr v0 loc ctx st0).
Proof. intros. unfold atomic_rmw_value. builtin_steps. Qed.
#[local] Hint Resolve keeps_atomic_rmw_value : fixed_scope.

(** Floating-point tests and integer overflow checks can split a value
    into several words. Each intermediate operation preserves the scope. *)
Lemma keeps_sign_bits_of : forall xs k st0,
  CScopeMemory.unchanged st0 (sign_bits_of xs k st0).
Proof. fix IH 1. intros. destruct xs; cbn [sign_bits_of]; builtin_steps. Qed.
#[local] Hint Resolve keeps_sign_bits_of : fixed_scope.

Lemma keeps_sign_tops : forall xs ctx st0,
  keeps st0 (sign_tops xs ctx st0).
Proof. fix IH 1. intros. destruct xs; cbn [sign_tops]; builtin_steps. Qed.
#[local] Hint Resolve keeps_sign_tops : fixed_scope.

Lemma keeps_sign_result : forall t op xs ctx st0,
  keeps st0 (sign_result t op xs ctx st0).
Proof. intros. unfold sign_result. builtin_steps. Qed.
#[local] Hint Resolve keeps_sign_result : fixed_scope.

Lemma keeps_sign_args : forall args t ctx st0,
  keeps st0 (sign_args cb args t ctx st0).
Proof. fix IH 1. intros. destruct args; cbn [sign_args]; builtin_steps. Qed.
#[local] Hint Resolve keeps_sign_args : fixed_scope.

Lemma keeps_ld_classes : forall x ctx st0,
  keeps st0 (ld_classes x ctx st0).
Proof. intros. unfold ld_classes. builtin_steps. Qed.
#[local] Hint Resolve keeps_ld_classes : fixed_scope.

Lemma keeps_ld_classified : forall name c st0,
  CScopeMemory.unchanged st0 (ld_classified name c st0).
Proof. intros. unfold ld_classified. builtin_steps. Qed.
#[local] Hint Resolve keeps_ld_classified : fixed_scope.

Lemma keeps_normal_flag : forall k abs_v inf_n min_n st0,
  CScopeMemory.unchanged st0 (normal_flag k abs_v inf_n min_n st0).
Proof. intros. unfold normal_flag. builtin_steps. Qed.
#[local] Hint Resolve keeps_normal_flag : fixed_scope.

Lemma keeps_classified_f : forall name k bits abs_v inf_n min_n st0,
  CScopeMemory.unchanged st0 (classified_f name k bits abs_v inf_n min_n st0).
Proof. intros. unfold classified_f. builtin_steps. Qed.
#[local] Hint Resolve keeps_classified_f : fixed_scope.

Lemma keeps_class_sum : forall fs ctx acc st0,
  keeps st0 (class_sum cb fs ctx acc st0).
Proof. fix IH 1. intros. destruct fs; cbn [class_sum]; builtin_steps. Qed.
#[local] Hint Resolve keeps_class_sum : fixed_scope.

Lemma keeps_float_bits_of_val : forall a v0 ctx st0,
  keeps st0 (float_bits_of_val a v0 ctx st0).
Proof. intros. unfold float_bits_of_val. builtin_steps. Qed.
#[local] Hint Resolve keeps_float_bits_of_val : fixed_scope.

Lemma keeps_popcount64 : forall x st0,
  CScopeMemory.unchanged st0 (popcount64 x st0).
Proof. intros. unfold popcount64. builtin_steps. Qed.
#[local] Hint Resolve keeps_popcount64 : fixed_scope.

Lemma keeps_smear_bits : forall shs x st0,
  CScopeMemory.unchanged st0 (smear_bits shs x st0).
Proof. fix IH 1. intros. destruct shs; cbn [smear_bits]; builtin_steps. Qed.
#[local] Hint Resolve keeps_smear_bits : fixed_scope.

Lemma keeps_bit_count : forall op bits x0 st0,
  CScopeMemory.unchanged st0 (bit_count op bits x0 st0).
Proof. intros. unfold bit_count. builtin_steps. Qed.
#[local] Hint Resolve keeps_bit_count : fixed_scope.

Lemma keeps_swapped_bytes : forall is_ x last y0 st0,
  CScopeMemory.unchanged st0 (swapped_bytes is_ x last y0 st0).
Proof. fix IH 1. intros. destruct is_; cbn [swapped_bytes]; builtin_steps. Qed.
#[local] Hint Resolve keeps_swapped_bytes : fixed_scope.

Lemma keeps_overflow_operand : forall fixed v st,
  keeps st (overflow_operand fixed v st).
Proof. intros. unfold overflow_operand. builtin_steps. Qed.
#[local] Hint Resolve keeps_overflow_operand : fixed_scope.

Lemma keeps_overflow_widen : forall v st0,
  CScopeMemory.unchanged st0 (overflow_widen v st0).
Proof. intros. unfold overflow_widen. builtin_steps. Qed.
#[local] Hint Resolve keeps_overflow_widen : fixed_scope.

Lemma keeps_overflow_exact : forall op x xh y yh st0,
  CScopeMemory.unchanged st0 (overflow_exact op x xh y yh st0).
Proof. intros. unfold overflow_exact. builtin_steps. Qed.
#[local] Hint Resolve keeps_overflow_exact : fixed_scope.

Lemma keeps_checked_arithmetic : forall args op fixed ctx st0,
  keeps st0 (checked_arithmetic cb args op fixed ctx st0).
Proof. intros. unfold checked_arithmetic. builtin_steps. Qed.
#[local] Hint Resolve keeps_checked_arithmetic : fixed_scope.

Lemma keeps_cpu_word : forall sym off ctx st0,
  keeps st0 (cpu_word sym off ctx st0).
Proof. intros. unfold cpu_word. builtin_steps. Qed.
#[local] Hint Resolve keeps_cpu_word : fixed_scope.

Lemma keeps_isel : forall c a b t ctx st0,
  keeps st0 (isel c a b t ctx st0).
Proof. intros. unfold isel. builtin_steps. Qed.
#[local] Hint Resolve keeps_isel : fixed_scope.

Lemma keeps_clamped_v : forall x lo hi t ctx st0,
  keeps st0 (clamped_v x lo hi t ctx st0).
Proof. intros. unfold clamped_v. builtin_steps. Qed.
#[local] Hint Resolve keeps_clamped_v : fixed_scope.

(** A vector conversion reads the lanes, converts each element and
    writes the result into a fresh slot. We prove the recursive cases
    for every input list, including an incomplete final group. *)
Lemma keeps_v_lanes : forall v vt ctx st0,
  keeps st0 (v_lanes v vt ctx st0).
Proof. intros. unfold v_lanes. builtin_steps. Qed.
#[local] Hint Resolve keeps_v_lanes : fixed_scope.

Lemma keeps_lane_converted : forall ls e st0,
  keeps st0 (lane_converted ls e st0).
Proof. fix IH 1. intros. destruct ls; cbn [lane_converted]; builtin_steps. Qed.
#[local] Hint Resolve keeps_lane_converted : fixed_scope.

Lemma keeps_v_made : forall vt ls st0,
  keeps st0 (v_made vt ls st0).
Proof. intros. unfold v_made. builtin_steps. Qed.
#[local] Hint Resolve keeps_v_made : fixed_scope.

Lemma keeps_v_imm : forall a ctx st,
  keeps st (v_imm a ctx st).
Proof. intros. unfold v_imm. builtin_steps. Qed.
#[local] Hint Resolve keeps_v_imm : fixed_scope.

Lemma keeps_clmul_bits_f : forall fuel i a b ctx lo0 hi0 st0,
  keeps st0 (clmul_bits_f fuel i a b ctx lo0 hi0 st0).
Proof. fix IH 1. intros. destruct fuel; cbn [clmul_bits_f]; builtin_steps. Qed.
#[local] Hint Resolve keeps_clmul_bits_f : fixed_scope.

(** A packed string comparison first computes a validity mask, then
    combines the selected lanes. The masks affect the result alone. *)
Lemma keeps_pcmp_nonzero : forall ls p ctx st0,
  keeps st0 (pcmp_nonzero ls p ctx st0).
Proof. fix IH 1. intros. destruct ls; cbn [pcmp_nonzero]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_nonzero : fixed_scope.

Lemma keeps_pcmp_below : forall js a ctx st0,
  keeps st0 (pcmp_below js a ctx st0).
Proof. fix IH 1. intros. destruct js; cbn [pcmp_below]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_below : fixed_scope.

Lemma keeps_pcmp_valid : forall len ls lv ctx st0,
  keeps st0 (pcmp_valid len ls lv ctx st0).
Proof. intros. unfold pcmp_valid. builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_valid : fixed_scope.

Lemma keeps_pcmp_masked : forall xs vs ctx st0,
  keeps st0 (pcmp_masked xs vs ctx st0).
Proof. fix IH 1. intros. destruct xs; cbn [pcmp_masked]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_masked : fixed_scope.

Lemma keeps_pcmp_masked_ranges : forall xs vs ctx st0,
  keeps st0 (pcmp_masked_ranges xs vs ctx st0).
Proof. fix IH 1. intros. destruct xs; cbn [pcmp_masked_ranges]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_masked_ranges : fixed_scope.

Lemma keeps_pcmp_nots : forall vs ctx st0,
  keeps st0 (pcmp_nots vs ctx st0).
Proof. fix IH 1. intros. destruct vs; cbn [pcmp_nots]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_nots : fixed_scope.

Lemma keeps_pcmp_any : forall as_ b ctx acc st0,
  keeps st0 (pcmp_any as_ b ctx acc st0).
Proof. fix IH 1. intros. destruct as_; cbn [pcmp_any]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_any : fixed_scope.

Lemma keeps_pcmp_ranges : forall as_ b ctx acc st0,
  keeps st0 (pcmp_ranges as_ b ctx acc st0).
Proof. fix IH 1. intros. destruct as_; cbn [pcmp_ranges]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_ranges : fixed_scope.

Lemma keeps_pcmp_ordered : forall ks j as_ bs nas ctx acc st0,
  keeps st0 (pcmp_ordered ks j as_ bs nas ctx acc st0).
Proof. fix IH 1. intros. destruct ks; cbn [pcmp_ordered]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_ordered : fixed_scope.

Lemma keeps_pcmp_bit : forall agg j as_ bs vas vbs ctx st0,
  keeps st0 (pcmp_bit agg j as_ bs vas vbs ctx st0).
Proof. intros. unfold pcmp_bit. builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_bit : fixed_scope.

Lemma keeps_pcmp_bits : forall js agg as_ bs vas vbs ctx st0,
  keeps st0 (pcmp_bits js agg as_ bs vas vbs ctx st0).
Proof. fix IH 1. intros. destruct js; cbn [pcmp_bits]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_bits : fixed_scope.

Lemma keeps_pcmp_aggregated : forall agg as0 bs0 vas vbs ctx st0,
  keeps st0 (pcmp_aggregated agg as0 bs0 vas vbs ctx st0).
Proof. intros. unfold pcmp_aggregated. builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_aggregated : fixed_scope.

Lemma keeps_pcmp_xors : forall rs oms ctx st0,
  keeps st0 (pcmp_xors rs oms ctx st0).
Proof. fix IH 1. intros. destruct rs; cbn [pcmp_xors]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_xors : fixed_scope.

Lemma keeps_pcmp_polarity : forall pol r1 vbs ctx st0,
  keeps st0 (pcmp_polarity pol r1 vbs ctx st0).
Proof. intros. unfold pcmp_polarity. builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_polarity : fixed_scope.

Lemma keeps_pcmp_mask : forall bs js ctx m0 st0,
  keeps st0 (pcmp_mask bs js ctx m0 st0).
Proof. fix IH 1. intros. destruct bs; cbn [pcmp_mask]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_mask : fixed_scope.

Lemma keeps_pcmp_units : forall bs ctx st0,
  keeps st0 (pcmp_units bs ctx st0).
Proof. fix IH 1. intros. destruct bs; cbn [pcmp_units]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_units : fixed_scope.

Lemma keeps_pcmp_or_acc : forall bs ctx r0 st0,
  keeps st0 (pcmp_or_acc bs ctx r0 st0).
Proof. fix IH 1. intros. destruct bs; cbn [pcmp_or_acc]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_or_acc : fixed_scope.

Lemma keeps_pcmp_or : forall bs ctx st0,
  keeps st0 (pcmp_or bs ctx st0).
Proof. intros. unfold pcmp_or. builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_or : fixed_scope.

Lemma keeps_pcmp_result : forall out_k msb vt n r2 js r20 van vbn ret ctx st0,
  keeps st0 (pcmp_result out_k msb vt n r2 js r20 van vbn ret ctx st0).
Proof. intros. unfold pcmp_result. builtin_steps. Qed.
#[local] Hint Resolve keeps_pcmp_result : fixed_scope.

Lemma keeps_addsub_lanes : forall as_ bs j ctx st0,
  keeps st0 (addsub_lanes as_ bs j ctx st0).
Proof. fix IH 1. intros. destruct as_; cbn [addsub_lanes]; builtin_steps. Qed.
#[local] Hint Resolve keeps_addsub_lanes : fixed_scope.

Lemma keeps_fma_lanes : forall as_ bs cs sub_even j ctx st0,
  keeps st0 (fma_lanes as_ bs cs sub_even j ctx st0).
Proof. fix IH 1. intros. destruct as_; cbn [fma_lanes]; builtin_steps. Qed.
#[local] Hint Resolve keeps_fma_lanes : fixed_scope.

Lemma keeps_v_halves : forall vs off st0,
  CScopeMemory.unchanged st0 (v_halves vs off st0).
Proof. fix IH 1. intros. destruct vs; cbn [v_halves]; builtin_steps. Qed.
#[local] Hint Resolve keeps_v_halves : fixed_scope.

Lemma keeps_perm2_half : forall j i va vb c st0,
  keeps st0 (perm2_half j i va vb c st0).
Proof. intros. unfold perm2_half. builtin_steps. Qed.
#[local] Hint Resolve keeps_perm2_half : fixed_scope.

Lemma keeps_v_permuted : forall is_ va ctx st0,
  keeps st0 (v_permuted is_ va ctx st0).
Proof. fix IH 1. intros. destruct is_; cbn [v_permuted]; builtin_steps. Qed.
#[local] Hint Resolve keeps_v_permuted : fixed_scope.

Lemma keeps_v_sign_bits : forall ls i bit ctx m0 st0,
  keeps st0 (v_sign_bits ls i bit ctx m0 st0).
Proof. fix IH 1. intros. destruct ls; cbn [v_sign_bits]; builtin_steps. Qed.
#[local] Hint Resolve keeps_v_sign_bits : fixed_scope.

Lemma keeps_shift_each : forall ls kind s in_range ue ctx st0,
  keeps st0 (shift_each ls kind s in_range ue ctx st0).
Proof. fix IH 1. intros. destruct ls; cbn [shift_each]; builtin_steps. Qed.
#[local] Hint Resolve keeps_shift_each : fixed_scope.

Lemma keeps_shifted_lanes : forall kind v c ret ctx st0,
  keeps st0 (shifted_lanes kind v c ret ctx st0).
Proof. intros. unfold shifted_lanes. builtin_steps. Qed.
#[local] Hint Resolve keeps_shifted_lanes : fixed_scope.

Lemma keeps_clamp_all : forall ls lo hi t ctx st0,
  keeps st0 (clamp_all ls lo hi t ctx st0).
Proof. fix IH 1. intros. destruct ls; cbn [clamp_all]; builtin_steps. Qed.
#[local] Hint Resolve keeps_clamp_all : fixed_scope.

Lemma keeps_v_blendv : forall as_ bs ms ctx st0,
  keeps st0 (v_blendv as_ bs ms ctx st0).
Proof. fix IH 1. intros. destruct as_; cbn [v_blendv]; builtin_steps. Qed.
#[local] Hint Resolve keeps_v_blendv : fixed_scope.

Lemma keeps_pair_products : forall as_ bs t ctx st0,
  keeps st0 (pair_products as_ bs t ctx st0).
Proof. fix IH 1. intros. destruct as_; cbn [pair_products]; builtin_steps. Qed.
#[local] Hint Resolve keeps_pair_products : fixed_scope.

Lemma keeps_abs_diff_sum : forall as_ bs ctx s0 st0,
  keeps st0 (abs_diff_sum as_ bs ctx s0 st0).
Proof. fix IH 1. intros. destruct as_; cbn [abs_diff_sum]; builtin_steps. Qed.
#[local] Hint Resolve keeps_abs_diff_sum : fixed_scope.

Lemma keeps_v_mulhi : forall as_ bs shift ctx st0,
  keeps st0 (v_mulhi as_ bs shift ctx st0).
Proof. fix IH 1. intros. destruct as_; cbn [v_mulhi]; builtin_steps. Qed.
#[local] Hint Resolve keeps_v_mulhi : fixed_scope.

Lemma keeps_v_horizontal : forall ls op sat e ctx st0,
  keeps st0 (v_horizontal ls op sat e ctx st0).
Proof. fix IH 1. intros. destruct ls; cbn [v_horizontal]; builtin_steps. Qed.
#[local] Hint Resolve keeps_v_horizontal : fixed_scope.

Lemma keeps_v_averaged : forall as_ bs ctx st0,
  keeps st0 (v_averaged as_ bs ctx st0).
Proof. fix IH 1. intros. destruct as_; cbn [v_averaged]; builtin_steps. Qed.
#[local] Hint Resolve keeps_v_averaged : fixed_scope.

Lemma keeps_signed_lanes : forall as_ bs ctx st0,
  keeps st0 (signed_lanes as_ bs ctx st0).
Proof. fix IH 1. intros. destruct as_; cbn [signed_lanes]; builtin_steps. Qed.
#[local] Hint Resolve keeps_signed_lanes : fixed_scope.

Lemma keeps_shuffled_bytes : forall is_ addr ctx st0,
  keeps st0 (shuffled_bytes is_ addr ctx st0).
Proof. fix IH 1. intros. destruct is_; cbn [shuffled_bytes]; builtin_steps. Qed.
#[local] Hint Resolve keeps_shuffled_bytes : fixed_scope.

Lemma keeps_tested_or : forall as_ bs is_z ctx or0 st0,
  keeps st0 (tested_or as_ bs is_z ctx or0 st0).
Proof. fix IH 1. intros. destruct as_; cbn [tested_or]; builtin_steps. Qed.
#[local] Hint Resolve keeps_tested_or : fixed_scope.

Lemma keeps_v_tested : forall as_ bs is_z ctx st0,
  keeps st0 (v_tested as_ bs is_z ctx st0).
Proof. intros. unfold v_tested. builtin_steps. Qed.
#[local] Hint Resolve keeps_v_tested : fixed_scope.

Lemma keeps_bits_of_v : forall v from_t to_t ctx st0,
  keeps st0 (bits_of_v v from_t to_t ctx st0).
Proof. intros. unfold bits_of_v. builtin_steps. Qed.
#[local] Hint Resolve keeps_bits_of_v : fixed_scope.

Lemma keeps_rounded_even : forall x f ctx st0,
  keeps st0 (rounded_even x f ctx st0).
Proof. intros. unfold rounded_even. builtin_steps. Qed.
#[local] Hint Resolve keeps_rounded_even : fixed_scope.

(** The dispatcher can split a wide vector and invoke itself on both
    halves. The recursive calls use less fuel, and the second starts
    with the scope left by the first. *)
Lemma keeps_vector_op_f : forall fuel name args vs ret ctx st0,
  keeps st0 (vector_op_f fuel name args vs ret ctx st0).
Proof. fix IH 1. intros. destruct fuel; cbn [vector_op_f]; builtin_steps. Qed.
#[local] Hint Resolve keeps_vector_op_f : fixed_scope.

Lemma keeps_vector_args : forall args ps ctx st0,
  keeps st0 (vector_args cb args ps ctx st0).
Proof. fix IH 1. intros. destruct args; cbn [vector_args]; builtin_steps. Qed.
#[local] Hint Resolve keeps_vector_args : fixed_scope.

Lemma keeps_shuffle_picks : forall is_ ls nl ctx st0,
  keeps st0 (shuffle_picks is_ ls nl ctx st0).
Proof. fix IH 1. intros. destruct is_; cbn [shuffle_picks]; builtin_steps. Qed.
#[local] Hint Resolve keeps_shuffle_picks : fixed_scope.

Lemma keeps_elementwise_args : forall args t ctx st0,
  keeps st0 (elementwise_args cb args t ctx st0).
Proof. fix IH 1. intros. destruct args; cbn [elementwise_args]; builtin_steps. Qed.
#[local] Hint Resolve keeps_elementwise_args : fixed_scope.

Lemma keeps_lanes_of_list : forall vs t ctx st0,
  keeps st0 (lanes_of_list vs t ctx st0).
Proof. fix IH 1. intros. destruct vs; cbn [lanes_of_list]; builtin_steps. Qed.
#[local] Hint Resolve keeps_lanes_of_list : fixed_scope.

Lemma keeps_elementwise_one : forall op row e sg bytes ctx st0,
  keeps st0 (elementwise_one op row e sg bytes ctx st0).
Proof. intros. unfold elementwise_one. builtin_steps. Qed.
#[local] Hint Resolve keeps_elementwise_one : fixed_scope.

Lemma keeps_elementwise_rows : forall rows op e sg bytes ctx st0,
  keeps st0 (elementwise_rows rows op e sg bytes ctx st0).
Proof. fix IH 1. intros. destruct rows; cbn [elementwise_rows]; builtin_steps. Qed.
#[local] Hint Resolve keeps_elementwise_rows : fixed_scope.

(** The callback evaluates the source expression. The lane reader
    and the result builder carry its scope to the end of the conversion. *)
Theorem keeps_generic_vector_convert : forall a tn ctx st0,
  keeps st0 (generic_vector_convert cb a tn ctx st0).
Proof. intros. unfold generic_vector_convert. builtin_steps. Qed.

Lemma keeps_generic_vector_op : forall name args t ctx st0,
  keeps st0 (generic_vector_op cb name args t ctx st0).
Proof. intros. unfold generic_vector_op. builtin_steps. Qed.
#[local] Hint Resolve keeps_generic_vector_op : fixed_scope.

Lemma keeps_rvals_discarded : forall args ctx st0,
  keeps st0 (rvals_discarded cb args ctx st0).
Proof. fix IH 1. intros. destruct args; cbn [rvals_discarded]; builtin_steps. Qed.
#[local] Hint Resolve keeps_rvals_discarded : fixed_scope.

Lemma keeps_lower_signbit : forall name a ctx st0,
  keeps st0 (lower_signbit cb name a ctx st0).
Proof. intros. unfold lower_signbit. builtin_steps. Qed.
#[local] Hint Resolve keeps_lower_signbit : fixed_scope.

(** The same argument covers every builtin name and argument list.
    In particular, reading the cursor for a variadic call does not
    replace the operand saved at function entry. *)
Theorem keeps_lower_builtin : forall name args ctx st0,
  keeps st0 (lower_builtin cb name args ctx st0).
Proof. intros. unfold lower_builtin. builtin_steps. Qed.

End Builtins.

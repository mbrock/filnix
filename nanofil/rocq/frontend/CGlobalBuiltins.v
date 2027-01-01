(** A builtin can emit a call, return an operand or fill a vector one
    lane at a time. We check global names along all three paths, including
    the operands that an argument expression hands back to the builtin. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerBuiltins CLowerScope
  CGlobalTerms CLowerGlobals CGlobalState CGlobalEmit CGlobalFrame CGlobalControl.
From Frontend Require CScopeRun.
Import ListNotations.

Definition both {A B} (P : A -> Prop) (Q : B -> Prop) (x : A * B) := P (fst x) /\ Q (snd x).
Definition maybe {A} (P : A -> Prop) (x : option A) := match x with Some v => P v | None => True end.
Definition flags c := clean (ld_nan c) /\ clean (ld_inf c) /\ clean (ld_normal c) /\
  clean (ld_sub c) /\ clean (ld_zero c) /\ clean (ld_isnormal c) /\ clean (ld_neg c).

(** The memory and arithmetic helpers consume operands rather than
    expressions. Each premise checks those operands before the helper
    runs and checks the result only when the helper succeeds. *)
Record Helpers : Prop := {
  slot : forall t s, result clean s (l_local_slot t s);
  assign : forall e v t l s, value v -> result value s (assign_convert e v t l s);
  atomic : forall t x a o s, clean x -> clean a -> result any s (atomic_stored t x a o s);
  atomic_load : forall t p a c s, clean a -> result value s (atomic_su_loaded t p a c s);
  binary : forall o x y c s, value x -> value y -> result value s (binary_op o x y c s);
  convert : forall v t s, value v -> result value s (convert_val v t s);
  copy : forall t a b s, clean a -> clean b -> result any s (copy_object t a b s);
  join : forall t j a v b w s, clean v -> clean w -> result value s (join_arms t j a v b w s);
  load : forall t a c s, clean a -> result value s (loaded_val t a c s);
  modify : forall t a o v c s, clean a -> value v -> result (both value value) s (rmw t a o v c s);
  store : forall t v a s, clean v -> clean a -> result any s (store_typed t v a s);
  unary : forall o v c s, value v -> result value s (unary_op o v c s);
  typed_load : forall t a c s, clean a -> result clean s (load_typed t a c s);
  access : forall k t a s, clean a -> result any s (vector_access k t a s);
  read_lanes : forall t a c s, clean a -> result (Forall clean) s (lanes_loaded t a c s);
  write_lanes : forall t a i xs s, clean a -> Forall clean xs -> result any s (lanes_stored t a i xs s)
}.

Definition done_pair {A} (P : A -> Prop) (p : A * c_func_st) := P (fst p) /\ good (snd p).
Definition pair {A} (P : A -> Prop) s (p : A * c_func_st) := good s -> done_pair P p.
Lemma use_pair {A} (Q : A -> Prop) s r : pair Q s r -> good s -> done_pair Q r.
Proof. auto. Qed.
Lemma put k op xs s : clean op -> Forall clean xs -> pair clean s (l_let k op xs s).
Proof.
  intros O X [B S]. destruct (let_value k op xs s B O X) as [D U].
  split; [exact D|split; [exact U|]]. unfold safe,operands. now rewrite let_scope.
Qed.
Lemma plus a n s : clean a -> pair clean s (l_offset a n s).
Proof.
  intros A [B S]. destruct (CGlobalEmit.offset a n s B A) as [D U].
  split; [exact D|split; [exact U|]]. unfold safe,operands. now rewrite CLowerScope.offset.
Qed.
Lemma new s : pair clean s (l_fresh s).
Proof. intros [B S]. destruct (fresh s B) as [D U]. split; [exact D|now split]. Qed.
Lemma mark s : pair any s (l_label s).
Proof. intros [B S]. split; [exact I|split; [now apply CGlobalEmit.label|exact S]]. Qed.
Lemma current s : pair any s (l_here s).
Proof.
  intros [B S]. split; [exact I|split; [now apply here|]]. unfold safe. now rewrite (CScopeRun.here s).
Qed.
Lemma write i s : clean i -> good s -> good (l_emit i s).
Proof. intros C [B S]. split; [now apply CGlobalEmit.emit|unfold safe,operands; now rewrite CLowerScope.emit]. Qed.
Lemma alignment x c s : result any s (rmw_aligned x c s).
Proof.
  intro G. change (post any (rmw_aligned x c s)). unfold rmw_aligned.
  destruct (type_size_align _ _) as [[w a]|]; [destruct (underaligned_member_b _ _ _)|];
    first [apply error|apply ok; [exact I|exact G]].
Qed.

Lemma lane i xs : Forall value xs -> value (nth_cval i xs).
Proof.
  unfold nth_cval. generalize (Z.to_nat i). intros n H. revert n.
  induction H; intros []; cbn [nth]; auto; unfold vk,ir_const; cbn [value]; assemble.
Qed.
Lemma grouped xs : Forall (Forall value) xs -> Forall (Forall value) (transpose_lanes xs).
Proof.
  destruct xs as [|a [|b [|c xs]]]; intro H; try solve [constructor].
  - apply Forall_cons_iff in H. destruct H as [A _]. apply Forall_map.
    induction A; constructor; auto.
  - apply Forall_cons_iff in H. destruct H as [A B]. apply Forall_cons_iff in B.
    destruct B as [B _]. cbn [transpose_lanes]. revert b B.
    induction A as [|x xs X A IH]; intros [|y ys] B; cbn [pairs_rows]; try solve [constructor].
    apply Forall_cons_iff in B. destruct B. constructor; [assemble|now apply IH].
Qed.
Lemma replace i x xs : value x -> Forall value xs -> Forall value (list_set_nth i x xs).
Proof. intros X A. revert i. induction A; intros []; cbn [list_set_nth]; constructor; auto. Qed.
Lemma last_lane xs : Forall value xs -> value (match list_last xs with Some x => x | None => vk 0 end).
Proof.
  intro H. induction H as [|x xs X A IH]; [unfold list_last,vk,ir_const; cbn [value]; assemble|].
  destruct xs; [exact X|exact IH].
Qed.
Lemma halves n xs : Forall value xs -> both (Forall value) (Forall value) (list_split_at n xs).
Proof.
  intro X. unfold list_split_at. assert (E : Forall value []) by constructor.
  revert E. generalize (@nil c_val) at 1 3. revert xs X. induction n; intros xs X acc A.
  - split; [apply Forall_rev; exact A|exact X].
  - destruct X; [split; [apply Forall_rev; exact A|constructor]|]. apply IHn; auto.
Qed.
Section Builtins.
Hypothesis P : Helpers.
Variable cb : builtin_eval_cb.
Hypothesis Eval : forall e c s, result value s (be_rval cb e c s).

Local Opaque l_local_slot assign_convert atomic_stored atomic_su_loaded binary_op convert_val copy_object
  join_arms loaded_val rmw store_typed unary_op load_typed vector_access lanes_loaded lanes_stored.
Create HintDb builtin_rules discriminated.
#[local] Hint Resolve put plus new mark current alignment slot assign atomic atomic_load binary
  convert copy join load modify store unary typed_load access read_lanes write_lanes : builtin_rules.

Ltac inputs :=
  repeat match goal with
  | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
  | H : both _ _ (_,_) |- _ => unfold both at 1 in H; cbn [fst snd] in H; destruct H
  | H : value (CVal _ _) |- _ => cbn [value] in H
  | H : maybe _ (Some _) |- _ => cbn [maybe] in H
  | H : flags _ |- _ => unfold flags in H; destruct H as (? & ? & ? & ? & ? & ? & ?)
  end.
Ltac data :=
  lazymatch goal with
  | H : ?G |- ?G => exact H
  | |- value (match list_last ?xs with Some x => x | None => vk _ end) => apply last_lane; data
  | |- ?Q (match ?b with _ => _ end) => destruct b; inputs; data
  | |- value (nth_cval _ _) => apply lane; data
  | |- Forall _ (transpose_lanes _) => apply grouped; data
  | |- Forall value (map (fun x => CVal x ?e) ?xs) => apply Forall_map; change (Forall clean xs); data
  | |- Forall value (map _ _) => apply Forall_map,Forall_forall; intros; cbv beta zeta; data
  | |- Forall _ (_ ++ _)%list => apply Forall_app; split; data
  | |- Forall _ (z_repeat _ _) => unfold z_repeat; apply Forall_forall;
      let H := fresh in intros ? H; apply repeat_spec in H; subst; data
  | |- Forall _ (list_set_nth _ _ _) => apply replace; data
  | |- any _ => exact I
  | |- value (CVal _ _) => cbn [value]; data
  | |- value (vk _) => unfold vk; data
  | |- both _ _ (_,_) => unfold both at 1; cbn [fst snd]; split; data
  | |- maybe _ (Some _) => cbn [maybe]; data
  | |- maybe _ None => exact I
  | |- flags _ => unfold flags; cbn; repeat split; data
  | |- Forall _ [] => apply Forall_nil
  | |- Forall _ (_ :: _) => apply Forall_cons; data
  | |- clean (ir_global _) => apply global_name
  | |- clean (TApp _ _) => apply compound; [intros; discriminate|reflexivity|data]
  | |- clean (TList _) => apply sequence; data
  | |- clean (TAtom _) => apply symbol
  | |- clean (Term.TInt _) => apply integer
  | |- clean _ => progress unfold ir_const,ir_call,ir_arg,ir_result,ir_store,ir_asm_fixed,
      ir_edge,ir_branch,ir_goto,ir_fence,ir_unreachable; data
  | |- ?G => fail 1 "operand" G
  end.
Ltac valid :=
  lazymatch goal with
  | H : good ?s |- good ?s => exact H
  | |- good (l_emit _ _) => apply write; [data|valid]
  | |- good (l_term _ _) => apply CGlobalControl.finish; [valid|data]
  | |- good (l_start _ _) => apply CGlobalControl.start; valid
  | |- good (safety_error _ _) => apply safety; valid
  | |- good (match ?b with _ => _ end) => destruct b; valid
  | |- ?G => fail 1 "state" G
  end.

(** We split a call only after proving its contract. A successful
    branch gets both the returned operands and the next state. *)
Ltac property T :=
  lazymatch T with
  | term => constr:(clean)
  | c_val => constr:(value)
  | ld_class_flags => constr:(flags)
  | list ?A => let q := property A in constr:(Forall q)
  | (?A * ?B)%type => let q := property A in let p := property B in constr:(both q p)
  | _ => constr:(@any T)
  end.
#[local] Hint Extern 1 (clean _) => data : builtin_rules.
#[local] Hint Extern 1 (value _) => data : builtin_rules.
#[local] Hint Extern 1 (Forall _ _) => data : builtin_rules.
#[local] Hint Extern 1 (maybe _ _) => data : builtin_rules.
#[local] Hint Extern 1 (flags _) => data : builtin_rules.
Ltac law := solve [eauto 2 with builtin_rules].
Ltac follow r :=
  let T := type of r in let K := fresh "K" in let v := fresh "v" in let u := fresh "u" in
  lazymatch r with
  | list_split_at ?n ?xs => pose proof (halves n xs ltac:(data)); destruct r
  | nth_cval ?i ?xs => pose proof (lane i xs ltac:(data)); destruct r
  | ls_va_args (fs_lscope ?s) =>
    let G := fresh in assert (G : good s) by valid;
    pose proof (proj1 (proj2 G)) as K; change (maybe clean r) in K; destruct r
  | match ?b with _ => _ end => follow b
  | l_err _ _ _ => unfold l_err
  | (_,_) => cbv beta iota zeta
  | ?fn ?s =>
    lazymatch T with
    | l_res ?A => let q := property A in
      assert (K : post q r); [eapply (use_result _ s); [law|valid]|revert K; case r;
        [intros v u K; destruct (K v u eq_refl); clear K|intros]]
    | (?A * c_func_st)%type => let q := property A in
      assert (K : done_pair q r); [eapply (use_pair _ s); [law|valid]|revert K; case r;
        intros v u K; unfold done_pair in K; cbn [fst snd] in K; destruct K]
    | _ => destruct r
    end
  | _ => destruct r
  end.
Ltac steps :=
  inputs;
  lazymatch goal with
  | |- post _ (LOk _ _) => apply ok; [data|valid]
  | |- post _ (LErr _) => apply error
  | |- post _ (l_err _ _ _) => apply error
  | |- done_pair _ (_,_) => unfold done_pair; cbn [fst snd]; split; [data|valid]
  | |- ?pred (match ?r with _ => _ end) => once (follow r); steps
  | |- post _ (?fn ?u) => eapply (use_result _ u); [law|valid]
  | |- done_pair _ (?fn ?u) => eapply (use_pair _ u); [law|valid]
  end.
Ltac begin_call :=
  lazymatch goal with
  | |- result _ _ _ => CGlobalControl.run
  | |- pair _ _ _ => unfold pair; intro
  | |- forall _, _ => intro; begin_call
  end.

(** The atomic helpers pass through temporary slots and register conversions.
    The shared contract covers the retry loop itself. *)
Lemma check_atomic_su_word : forall s p v ctx st0,
  value v -> result clean st0 (atomic_su_word s p v ctx st0).
Proof. begin_call. unfold atomic_su_word; steps. Qed.
#[local] Hint Resolve check_atomic_su_word : builtin_rules.

Lemma check_rmw_arg_aligned : forall p ctx st,
  result any st (rmw_arg_aligned p ctx st).
Proof. begin_call. unfold rmw_arg_aligned; steps. Qed.
#[local] Hint Resolve check_rmw_arg_aligned : builtin_rules.

Lemma check_cas_equal : forall k a b st0,
  clean a -> clean b -> pair clean st0 (cas_equal k a b st0).
Proof. begin_call. unfold cas_equal; steps. Qed.
#[local] Hint Resolve check_cas_equal : builtin_rules.

Lemma check_to_bits_v : forall bits v st,
  clean v -> pair clean st (to_bits_v bits v st).
Proof. begin_call. unfold to_bits_v; steps. Qed.
#[local] Hint Resolve check_to_bits_v : builtin_rules.

Lemma check_from_bits_v : forall bits b st,
  clean b -> pair clean st (from_bits_v bits b st).
Proof. begin_call. unfold from_bits_v; steps. Qed.
#[local] Hint Resolve check_from_bits_v : builtin_rules.

Lemma check_cas_once : forall t addr e n ctx st0,
  clean addr -> clean e -> clean n -> result (both clean clean) st0 (cas_once t addr e n ctx st0).
Proof. begin_call. unfold cas_once; steps. Qed.
#[local] Hint Resolve check_cas_once : builtin_rules.

Lemma check_atomic_rmw_value : forall family op which t addr v_expr v0 loc ctx st0,
  clean addr -> value v0 -> result value st0 (atomic_rmw_value family op which t addr v_expr v0 loc ctx st0).
Proof. begin_call. unfold atomic_rmw_value; steps. Qed.
#[local] Hint Resolve check_atomic_rmw_value : builtin_rules.

(** Floating-point tests and integer overflow checks can split a value
    into several words. We check each word before another operation uses it. *)
Lemma check_sign_bits_of : forall xs k st0,
  (Forall clean) xs -> pair (Forall clean) st0 (sign_bits_of xs k st0).
Proof. fix IH 1. begin_call. destruct xs; cbn [sign_bits_of]; steps. Qed.
#[local] Hint Resolve check_sign_bits_of : builtin_rules.

Lemma check_sign_tops : forall xs ctx st0,
  (Forall clean) xs -> result (both (Forall (both clean clean)) (Forall clean)) st0 (sign_tops xs ctx st0).
Proof. fix IH 1. begin_call. destruct xs; cbn [sign_tops]; steps. Qed.
#[local] Hint Resolve check_sign_tops : builtin_rules.

Lemma check_sign_result : forall t op xs ctx st0,
  (Forall clean) xs -> result clean st0 (sign_result t op xs ctx st0).
Proof. begin_call. unfold sign_result; steps. Qed.
#[local] Hint Resolve check_sign_result : builtin_rules.

Lemma check_sign_args : forall args t ctx st0,
  result (Forall clean) st0 (sign_args cb args t ctx st0).
Proof. fix IH 1. begin_call. destruct args; cbn [sign_args]; steps. Qed.
#[local] Hint Resolve check_sign_args : builtin_rules.

Lemma check_ld_classes : forall x ctx st0,
  clean x -> result flags st0 (ld_classes x ctx st0).
Proof. begin_call. unfold ld_classes; steps. Qed.
#[local] Hint Resolve check_ld_classes : builtin_rules.

Lemma check_ld_classified : forall name c st0,
  flags c -> pair clean st0 (ld_classified name c st0).
Proof. begin_call. unfold ld_classified; steps. Qed.
#[local] Hint Resolve check_ld_classified : builtin_rules.

Lemma check_normal_flag : forall k abs_v inf_n min_n st0,
  clean abs_v -> pair clean st0 (normal_flag k abs_v inf_n min_n st0).
Proof. begin_call. unfold normal_flag; steps. Qed.
#[local] Hint Resolve check_normal_flag : builtin_rules.

Lemma check_classified_f : forall name k bits abs_v inf_n min_n st0,
  clean bits -> clean abs_v -> pair clean st0 (classified_f name k bits abs_v inf_n min_n st0).
Proof. begin_call. unfold classified_f; steps. Qed.
#[local] Hint Resolve check_classified_f : builtin_rules.

Lemma check_class_sum : forall fs ctx acc st0,
  (Forall (both clean any)) fs -> clean acc -> result clean st0 (class_sum cb fs ctx acc st0).
Proof. fix IH 1. begin_call. destruct fs; cbn [class_sum]; steps. Qed.
#[local] Hint Resolve check_class_sum : builtin_rules.

Lemma check_float_bits_of_val : forall a v0 ctx st0,
  value v0 -> result (both (both (both (both any clean) clean) any) any) st0 (float_bits_of_val a v0 ctx st0).
Proof. begin_call. unfold float_bits_of_val; steps. Qed.
#[local] Hint Resolve check_float_bits_of_val : builtin_rules.

Lemma check_popcount64 : forall x st0,
  clean x -> pair clean st0 (popcount64 x st0).
Proof. begin_call. unfold popcount64; steps. Qed.
#[local] Hint Resolve check_popcount64 : builtin_rules.

Lemma check_smear_bits : forall shs x st0,
  clean x -> pair clean st0 (smear_bits shs x st0).
Proof. fix IH 1. begin_call. destruct shs; cbn [smear_bits]; steps. Qed.
#[local] Hint Resolve check_smear_bits : builtin_rules.

Lemma check_bit_count : forall op bits x0 st0,
  clean x0 -> pair clean st0 (bit_count op bits x0 st0).
Proof. begin_call. unfold bit_count; steps. Qed.
#[local] Hint Resolve check_bit_count : builtin_rules.

Lemma check_swapped_bytes : forall is_ x last y0 st0,
  clean x -> (maybe clean) y0 -> pair clean st0 (swapped_bytes is_ x last y0 st0).
Proof. fix IH 1. begin_call. destruct is_; cbn [swapped_bytes]; steps. Qed.
#[local] Hint Resolve check_swapped_bytes : builtin_rules.

Lemma check_overflow_operand : forall fixed v st,
  value v -> result value st (overflow_operand fixed v st).
Proof. begin_call. unfold overflow_operand; steps. Qed.
#[local] Hint Resolve check_overflow_operand : builtin_rules.

Lemma check_overflow_widen : forall v st0,
  value v -> pair (both clean clean) st0 (overflow_widen v st0).
Proof. begin_call. unfold overflow_widen; steps. Qed.
#[local] Hint Resolve check_overflow_widen : builtin_rules.

Lemma check_overflow_exact : forall op x xh y yh st0,
  clean x -> clean xh -> clean y -> clean yh -> pair (both clean clean) st0 (overflow_exact op x xh y yh st0).
Proof. begin_call. unfold overflow_exact; steps. Qed.
#[local] Hint Resolve check_overflow_exact : builtin_rules.

Lemma check_checked_arithmetic : forall args op fixed ctx st0,
  result value st0 (checked_arithmetic cb args op fixed ctx st0).
Proof. begin_call. unfold checked_arithmetic; steps. Qed.
#[local] Hint Resolve check_checked_arithmetic : builtin_rules.

Lemma check_cpu_word : forall sym off ctx st0,
  result clean st0 (cpu_word sym off ctx st0).
Proof. begin_call. unfold cpu_word; steps. Qed.
#[local] Hint Resolve check_cpu_word : builtin_rules.

Lemma check_isel : forall c a b t ctx st0,
  value c -> value a -> value b -> result value st0 (isel c a b t ctx st0).
Proof. begin_call. unfold isel; steps. Qed.
#[local] Hint Resolve check_isel : builtin_rules.

Lemma check_clamped_v : forall x lo hi t ctx st0,
  value x -> result value st0 (clamped_v x lo hi t ctx st0).
Proof. begin_call. unfold clamped_v; steps. Qed.
#[local] Hint Resolve check_clamped_v : builtin_rules.

(** A vector conversion reads the lanes, converts each element and
    writes the result into a fresh slot. We prove the recursive cases
    for every input list, including an incomplete final group. *)
Lemma check_v_lanes : forall v vt ctx st0,
  value v -> result (Forall value) st0 (v_lanes v vt ctx st0).
Proof. begin_call. unfold v_lanes; steps. Qed.
#[local] Hint Resolve check_v_lanes : builtin_rules.

Lemma check_lane_converted : forall ls e st0,
  (Forall value) ls -> result (Forall clean) st0 (lane_converted ls e st0).
Proof. fix IH 1. begin_call. destruct ls; cbn [lane_converted]; steps. Qed.
#[local] Hint Resolve check_lane_converted : builtin_rules.

Lemma check_v_made : forall vt ls st0,
  (Forall value) ls -> result value st0 (v_made vt ls st0).
Proof. begin_call. unfold v_made; steps. Qed.
#[local] Hint Resolve check_v_made : builtin_rules.

Lemma check_v_imm : forall a ctx st,
  result any st (v_imm a ctx st).
Proof. begin_call. unfold v_imm; steps. Qed.
#[local] Hint Resolve check_v_imm : builtin_rules.

Lemma check_clmul_bits_f : forall fuel i a b ctx lo0 hi0 st0,
  value a -> value b -> value lo0 -> value hi0 -> result (both value value) st0 (clmul_bits_f fuel i a b ctx lo0 hi0 st0).
Proof. fix IH 1. begin_call. destruct fuel; cbn [clmul_bits_f]; steps. Qed.
#[local] Hint Resolve check_clmul_bits_f : builtin_rules.

(** A packed string comparison first computes a validity mask, then
    combines the selected lanes. We check the masks as well as the data. *)
Lemma check_pcmp_nonzero : forall ls p ctx st0,
  (Forall value) ls -> value p -> result (Forall value) st0 (pcmp_nonzero ls p ctx st0).
Proof. fix IH 1. begin_call. destruct ls; cbn [pcmp_nonzero]; steps. Qed.
#[local] Hint Resolve check_pcmp_nonzero : builtin_rules.

Lemma check_pcmp_below : forall js a ctx st0,
  value a -> result (Forall value) st0 (pcmp_below js a ctx st0).
Proof. fix IH 1. begin_call. destruct js; cbn [pcmp_below]; steps. Qed.
#[local] Hint Resolve check_pcmp_below : builtin_rules.

Lemma check_pcmp_valid : forall len ls lv ctx st0,
  (Forall value) ls -> (maybe value) lv -> result (Forall value) st0 (pcmp_valid len ls lv ctx st0).
Proof. begin_call. unfold pcmp_valid; steps. Qed.
#[local] Hint Resolve check_pcmp_valid : builtin_rules.

Lemma check_pcmp_masked : forall xs vs ctx st0,
  (Forall value) xs -> (Forall value) vs -> result (Forall value) st0 (pcmp_masked xs vs ctx st0).
Proof. fix IH 1. begin_call. destruct xs; cbn [pcmp_masked]; steps. Qed.
#[local] Hint Resolve check_pcmp_masked : builtin_rules.

Lemma check_pcmp_masked_ranges : forall xs vs ctx st0,
  (Forall value) xs -> (Forall value) vs -> result (Forall value) st0 (pcmp_masked_ranges xs vs ctx st0).
Proof. fix IH 1. begin_call. destruct xs; cbn [pcmp_masked_ranges]; steps. Qed.
#[local] Hint Resolve check_pcmp_masked_ranges : builtin_rules.

Lemma check_pcmp_nots : forall vs ctx st0,
  (Forall value) vs -> result (Forall value) st0 (pcmp_nots vs ctx st0).
Proof. fix IH 1. begin_call. destruct vs; cbn [pcmp_nots]; steps. Qed.
#[local] Hint Resolve check_pcmp_nots : builtin_rules.

Lemma check_pcmp_any : forall as_ b ctx acc st0,
  (Forall value) as_ -> value b -> value acc -> result value st0 (pcmp_any as_ b ctx acc st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [pcmp_any]; steps. Qed.
#[local] Hint Resolve check_pcmp_any : builtin_rules.

Lemma check_pcmp_ranges : forall as_ b ctx acc st0,
  (Forall value) as_ -> value b -> value acc -> result value st0 (pcmp_ranges as_ b ctx acc st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [pcmp_ranges]; steps. Qed.
#[local] Hint Resolve check_pcmp_ranges : builtin_rules.

Lemma check_pcmp_ordered : forall ks j as_ bs nas ctx acc st0,
  (Forall value) as_ -> (Forall value) bs -> (Forall value) nas -> value acc -> result value st0 (pcmp_ordered ks j as_ bs nas ctx acc st0).
Proof. fix IH 1. begin_call. destruct ks; cbn [pcmp_ordered]; steps. Qed.
#[local] Hint Resolve check_pcmp_ordered : builtin_rules.

Lemma check_pcmp_bit : forall agg j as_ bs vas vbs ctx st0,
  (Forall value) as_ -> (Forall value) bs -> (Forall value) vas -> (Forall value) vbs -> result value st0 (pcmp_bit agg j as_ bs vas vbs ctx st0).
Proof. begin_call. unfold pcmp_bit; steps. Qed.
#[local] Hint Resolve check_pcmp_bit : builtin_rules.

Lemma check_pcmp_bits : forall js agg as_ bs vas vbs ctx st0,
  (Forall value) as_ -> (Forall value) bs -> (Forall value) vas -> (Forall value) vbs -> result (Forall value) st0 (pcmp_bits js agg as_ bs vas vbs ctx st0).
Proof. fix IH 1. begin_call. destruct js; cbn [pcmp_bits]; steps. Qed.
#[local] Hint Resolve check_pcmp_bits : builtin_rules.

Lemma check_pcmp_aggregated : forall agg as0 bs0 vas vbs ctx st0,
  (Forall value) as0 -> (Forall value) bs0 -> (Forall value) vas -> (Forall value) vbs -> result (Forall value) st0 (pcmp_aggregated agg as0 bs0 vas vbs ctx st0).
Proof. begin_call. unfold pcmp_aggregated; steps. Qed.
#[local] Hint Resolve check_pcmp_aggregated : builtin_rules.

Lemma check_pcmp_xors : forall rs oms ctx st0,
  (Forall value) rs -> (maybe (Forall value)) oms -> result (Forall value) st0 (pcmp_xors rs oms ctx st0).
Proof. fix IH 1. begin_call. destruct rs; cbn [pcmp_xors]; steps. Qed.
#[local] Hint Resolve check_pcmp_xors : builtin_rules.

Lemma check_pcmp_polarity : forall pol r1 vbs ctx st0,
  (Forall value) r1 -> (Forall value) vbs -> result (Forall value) st0 (pcmp_polarity pol r1 vbs ctx st0).
Proof. begin_call. unfold pcmp_polarity; steps. Qed.
#[local] Hint Resolve check_pcmp_polarity : builtin_rules.

Lemma check_pcmp_mask : forall bs js ctx m0 st0,
  (Forall value) bs -> value m0 -> result value st0 (pcmp_mask bs js ctx m0 st0).
Proof. fix IH 1. begin_call. destruct bs; cbn [pcmp_mask]; steps. Qed.
#[local] Hint Resolve check_pcmp_mask : builtin_rules.

Lemma check_pcmp_units : forall bs ctx st0,
  (Forall value) bs -> result (Forall value) st0 (pcmp_units bs ctx st0).
Proof. fix IH 1. begin_call. destruct bs; cbn [pcmp_units]; steps. Qed.
#[local] Hint Resolve check_pcmp_units : builtin_rules.

Lemma check_pcmp_or_acc : forall bs ctx r0 st0,
  (Forall value) bs -> value r0 -> result value st0 (pcmp_or_acc bs ctx r0 st0).
Proof. fix IH 1. begin_call. destruct bs; cbn [pcmp_or_acc]; steps. Qed.
#[local] Hint Resolve check_pcmp_or_acc : builtin_rules.

Lemma check_pcmp_or : forall bs ctx st0,
  (Forall value) bs -> result value st0 (pcmp_or bs ctx st0).
Proof. begin_call. unfold pcmp_or; steps. Qed.
#[local] Hint Resolve check_pcmp_or : builtin_rules.

Lemma check_pcmp_result : forall out_k msb vt n r2 js r20 van vbn ret ctx st0,
  (Forall value) r2 -> value r20 -> value van -> value vbn -> result value st0 (pcmp_result out_k msb vt n r2 js r20 van vbn ret ctx st0).
Proof. begin_call. unfold pcmp_result; steps. Qed.
#[local] Hint Resolve check_pcmp_result : builtin_rules.

Lemma check_addsub_lanes : forall as_ bs j ctx st0,
  (Forall value) as_ -> (Forall value) bs -> result (Forall value) st0 (addsub_lanes as_ bs j ctx st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [addsub_lanes]; steps. Qed.
#[local] Hint Resolve check_addsub_lanes : builtin_rules.

Lemma check_fma_lanes : forall as_ bs cs sub_even j ctx st0,
  (Forall value) as_ -> (Forall value) bs -> (Forall value) cs -> result (Forall value) st0 (fma_lanes as_ bs cs sub_even j ctx st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [fma_lanes]; steps. Qed.
#[local] Hint Resolve check_fma_lanes : builtin_rules.

Lemma check_v_halves : forall vs off st0,
  (Forall value) vs -> pair (Forall value) st0 (v_halves vs off st0).
Proof. fix IH 1. begin_call. destruct vs; cbn [v_halves]; steps. Qed.
#[local] Hint Resolve check_v_halves : builtin_rules.

Lemma check_perm2_half : forall j i va vb c st0,
  clean va -> clean vb -> clean c -> result any st0 (perm2_half j i va vb c st0).
Proof. begin_call. unfold perm2_half; steps. Qed.
#[local] Hint Resolve check_perm2_half : builtin_rules.

Lemma check_v_permuted : forall is_ va ctx st0,
  (Forall value) is_ -> clean va -> result (Forall value) st0 (v_permuted is_ va ctx st0).
Proof. fix IH 1. begin_call. destruct is_; cbn [v_permuted]; steps. Qed.
#[local] Hint Resolve check_v_permuted : builtin_rules.

Lemma check_v_sign_bits : forall ls i bit ctx m0 st0,
  (Forall value) ls -> value m0 -> result value st0 (v_sign_bits ls i bit ctx m0 st0).
Proof. fix IH 1. begin_call. destruct ls; cbn [v_sign_bits]; steps. Qed.
#[local] Hint Resolve check_v_sign_bits : builtin_rules.

Lemma check_shift_each : forall ls kind s in_range ue ctx st0,
  (Forall value) ls -> value s -> value in_range -> result (Forall value) st0 (shift_each ls kind s in_range ue ctx st0).
Proof. fix IH 1. begin_call. destruct ls; cbn [shift_each]; steps. Qed.
#[local] Hint Resolve check_shift_each : builtin_rules.

Lemma check_shifted_lanes : forall kind v c ret ctx st0,
  value v -> value c -> result value st0 (shifted_lanes kind v c ret ctx st0).
Proof. begin_call. unfold shifted_lanes; steps. Qed.
#[local] Hint Resolve check_shifted_lanes : builtin_rules.

Lemma check_clamp_all : forall ls lo hi t ctx st0,
  (Forall value) ls -> result (Forall value) st0 (clamp_all ls lo hi t ctx st0).
Proof. fix IH 1. begin_call. destruct ls; cbn [clamp_all]; steps. Qed.
#[local] Hint Resolve check_clamp_all : builtin_rules.

Lemma check_v_blendv : forall as_ bs ms ctx st0,
  (Forall value) as_ -> (Forall value) bs -> (Forall value) ms -> result (Forall value) st0 (v_blendv as_ bs ms ctx st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [v_blendv]; steps. Qed.
#[local] Hint Resolve check_v_blendv : builtin_rules.

Lemma check_pair_products : forall as_ bs t ctx st0,
  (Forall value) as_ -> (Forall value) bs -> result (Forall value) st0 (pair_products as_ bs t ctx st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [pair_products]; steps. Qed.
#[local] Hint Resolve check_pair_products : builtin_rules.

Lemma check_abs_diff_sum : forall as_ bs ctx s0 st0,
  (Forall value) as_ -> (Forall value) bs -> value s0 -> result value st0 (abs_diff_sum as_ bs ctx s0 st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [abs_diff_sum]; steps. Qed.
#[local] Hint Resolve check_abs_diff_sum : builtin_rules.

Lemma check_v_mulhi : forall as_ bs shift ctx st0,
  (Forall value) as_ -> (Forall value) bs -> result (Forall value) st0 (v_mulhi as_ bs shift ctx st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [v_mulhi]; steps. Qed.
#[local] Hint Resolve check_v_mulhi : builtin_rules.

Lemma check_v_horizontal : forall ls op sat e ctx st0,
  (Forall value) ls -> result (Forall value) st0 (v_horizontal ls op sat e ctx st0).
Proof. fix IH 1. begin_call. destruct ls; cbn [v_horizontal]; steps. Qed.
#[local] Hint Resolve check_v_horizontal : builtin_rules.

Lemma check_v_averaged : forall as_ bs ctx st0,
  (Forall value) as_ -> (Forall value) bs -> result (Forall value) st0 (v_averaged as_ bs ctx st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [v_averaged]; steps. Qed.
#[local] Hint Resolve check_v_averaged : builtin_rules.

Lemma check_signed_lanes : forall as_ bs ctx st0,
  (Forall value) as_ -> (Forall value) bs -> result (Forall value) st0 (signed_lanes as_ bs ctx st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [signed_lanes]; steps. Qed.
#[local] Hint Resolve check_signed_lanes : builtin_rules.

Lemma check_shuffled_bytes : forall is_ addr ctx st0,
  (Forall value) is_ -> clean addr -> result (Forall value) st0 (shuffled_bytes is_ addr ctx st0).
Proof. fix IH 1. begin_call. destruct is_; cbn [shuffled_bytes]; steps. Qed.
#[local] Hint Resolve check_shuffled_bytes : builtin_rules.

Lemma check_tested_or : forall as_ bs is_z ctx or0 st0,
  (Forall value) as_ -> (Forall value) bs -> value or0 -> result value st0 (tested_or as_ bs is_z ctx or0 st0).
Proof. fix IH 1. begin_call. destruct as_; cbn [tested_or]; steps. Qed.
#[local] Hint Resolve check_tested_or : builtin_rules.

Lemma check_v_tested : forall as_ bs is_z ctx st0,
  (Forall value) as_ -> (Forall value) bs -> result value st0 (v_tested as_ bs is_z ctx st0).
Proof. begin_call. unfold v_tested; steps. Qed.
#[local] Hint Resolve check_v_tested : builtin_rules.

Lemma check_bits_of_v : forall v from_t to_t ctx st0,
  value v -> result value st0 (bits_of_v v from_t to_t ctx st0).
Proof. begin_call. unfold bits_of_v; steps. Qed.
#[local] Hint Resolve check_bits_of_v : builtin_rules.

Lemma check_rounded_even : forall x f ctx st0,
  value x -> result value st0 (rounded_even x f ctx st0).
Proof. begin_call. unfold rounded_even; steps. Qed.
#[local] Hint Resolve check_rounded_even : builtin_rules.

(** The dispatcher can split a wide vector and invoke itself on both
    halves. The recursive calls use less fuel, and the second starts
    with the instructions that the first call emitted. *)
Lemma check_vector_op_f : forall fuel name args vs ret ctx st0,
  (Forall value) vs -> result value st0 (vector_op_f fuel name args vs ret ctx st0).
Proof. fix IH 1. begin_call. destruct fuel; cbn [vector_op_f]; steps. Qed.
#[local] Hint Resolve check_vector_op_f : builtin_rules.

Lemma check_vector_args : forall args ps ctx st0,
  result (Forall value) st0 (vector_args cb args ps ctx st0).
Proof. fix IH 1. begin_call. destruct args; cbn [vector_args]; steps. Qed.
#[local] Hint Resolve check_vector_args : builtin_rules.

Lemma check_shuffle_picks : forall is_ ls nl ctx st0,
  (Forall value) ls -> result (Forall value) st0 (shuffle_picks is_ ls nl ctx st0).
Proof. fix IH 1. begin_call. destruct is_; cbn [shuffle_picks]; steps. Qed.
#[local] Hint Resolve check_shuffle_picks : builtin_rules.

Lemma check_elementwise_args : forall args t ctx st0,
  result (Forall value) st0 (elementwise_args cb args t ctx st0).
Proof. fix IH 1. begin_call. destruct args; cbn [elementwise_args]; steps. Qed.
#[local] Hint Resolve check_elementwise_args : builtin_rules.

Lemma check_lanes_of_list : forall vs t ctx st0,
  (Forall value) vs -> result (Forall (Forall value)) st0 (lanes_of_list vs t ctx st0).
Proof. fix IH 1. begin_call. destruct vs; cbn [lanes_of_list]; steps. Qed.
#[local] Hint Resolve check_lanes_of_list : builtin_rules.

Lemma check_elementwise_one : forall op row e sg bytes ctx st0,
  (Forall value) row -> result value st0 (elementwise_one op row e sg bytes ctx st0).
Proof. begin_call. unfold elementwise_one; steps. Qed.
#[local] Hint Resolve check_elementwise_one : builtin_rules.

Lemma check_elementwise_rows : forall rows op e sg bytes ctx st0,
  (Forall (Forall value)) rows -> result (Forall value) st0 (elementwise_rows rows op e sg bytes ctx st0).
Proof. fix IH 1. begin_call. destruct rows; cbn [elementwise_rows]; steps. Qed.
#[local] Hint Resolve check_elementwise_rows : builtin_rules.

(** The callback evaluates the source expression. The lane reader
    checks the source address before the conversion builds a new vector. *)
Theorem vector : forall a tn ctx st0,
  result value st0 (generic_vector_convert cb a tn ctx st0).
Proof. begin_call. unfold generic_vector_convert; steps. Qed.
#[local] Hint Resolve vector : builtin_rules.

Lemma check_generic_vector_op : forall name args t ctx st0,
  result value st0 (generic_vector_op cb name args t ctx st0).
Proof. begin_call. unfold generic_vector_op; steps. Qed.
#[local] Hint Resolve check_generic_vector_op : builtin_rules.

Lemma check_rvals_discarded : forall args ctx st0,
  result any st0 (rvals_discarded cb args ctx st0).
Proof. fix IH 1. begin_call. destruct args; cbn [rvals_discarded]; steps. Qed.
#[local] Hint Resolve check_rvals_discarded : builtin_rules.

Lemma check_lower_signbit : forall name a ctx st0,
  result value st0 (lower_signbit cb name a ctx st0).
Proof. begin_call. unfold lower_signbit; steps. Qed.
#[local] Hint Resolve check_lower_signbit : builtin_rules.

(** The same argument covers every builtin name and argument list.
    The variadic start builtin takes its cursor from the scope, so the
    proof uses the guarantee that the saved cursor is clean. *)
Theorem builtin : forall name args ctx st0,
  result value st0 (lower_builtin cb name args ctx st0).
Proof. begin_call. unfold lower_builtin; steps. Qed.
#[local] Hint Resolve builtin : builtin_rules.

End Builtins.

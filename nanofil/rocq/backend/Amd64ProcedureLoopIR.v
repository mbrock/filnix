(** The counter loop has one checked store on every visit.
    We follow the final IR from the call frame and compare
    each write with the word observed in the native trace.
    Both executions return one for every initial counter. *)

From Stdlib Require Import String ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Syntax Maps Values Memory Ops Semantics Runtime Run Chain.
From Nanofil Require Transport Validate.
From Backend Require Import Asm Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Compiled
  Amd64HalfReachExamples Amd64Procedure Amd64ProcedureLoopExamples Amd64ProcedureLoopCount.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition repeat_test :=
  Let (TAtom "chk0") A (Check 0 8 Write 1) [Tmp (TAtom "p")].
Definition repeat_store := RawStore Wl 0 (Tmp (TAtom "i")) (Tmp (TAtom "chk0")).
Definition repeat_sub := Let (TAtom "next") L Sub [Tmp (TAtom "i");Const 1].
Definition repeat_cmp := Let (TAtom "more") W (Cmp Ne L) [Tmp (TAtom "next");Const 0].
Definition repeat_jump := JBranch (Tmp (TAtom "more")) (Poll (TAtom "body")) (To (TAtom "exit")).
Definition repeat_body := [repeat_test;repeat_store;repeat_sub;repeat_cmp].
Definition repeat_phi := Phi (TAtom "i") L
  [(TAtom "entry",Tmp (TAtom "n"));(TAtom "body",Tmp (TAtom "next"))].
Definition checked_repeat :=
  mkFunc (TAtom "count_down") (TAtom "export") (RClass L) [(P,TAtom "p");(L,TAtom "n")]
    [mkBlock (TAtom "entry") [] [] (JGoto (To (TAtom "body")));
     mkBlock (TAtom "body") [repeat_phi] repeat_body repeat_jump;
     mkBlock (TAtom "exit") [] [] (JRet (Tmp (TAtom "i")))].
Definition repeat_module := [IFunc checked_repeat].
Definition repeat_ge := mkGenv repeat_module [] InterpRuntime.free.
Definition repeat_args n := [half_pointer 8192;WInt (wrap S64 n)].
Definition before_count n := put (TAtom "n") (WInt (wrap S64 n)) (half_input true).
Definition repeat_initial n :=
  mkFrame checked_repeat (before_count n) [] None (Enter (TAtom "entry") None).
Definition count_start n :=
  mkConfig (repeat_initial n) [] half_memory (Z.of_nat (back_edges n) + 3).

Lemma repeat_function n :
  final_module CMCombined unchecked_repeat = Some repeat_module /\
  Validate.valid repeat_module = Some true /\
  find_fn repeat_ge (TAtom "count_down") = Some (Semantics.Defined checked_repeat) /\
  call_frame checked_repeat (repeat_args n) = Some (repeat_initial n).
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|now split]. Qed.

(** ## The observable IR steps

    Each event captures three states of the same execution.
    The first is about to check the pointer. The second runs
    the raw store. The third supplies the resulting bytes. *)

Record ir_visit := mkVisit {
  checking : config;
  writing : config;
  after_write : config;
  stored : Z
}.

Definition checked_visit v :=
  let check := checking v in
  let raw := writing v in
  let post := after_write v in
  fr_fn (c_frame check) = checked_repeat /\ fr_doomed (c_frame check) = None /\
  fr_at (c_frame check) = Exec (TAtom "body") repeat_body repeat_jump /\
  lookup (TAtom "p") (fr_env (c_frame check)) = Some (half_pointer 8192) /\
  access_res (c_mem check) 8192 (Obj (global_id 8192)) 8 Write 1 = Some ok /\
  step repeat_ge check = Next raw /\
  fr_at (c_frame raw) = Exec (TAtom "body") [repeat_store;repeat_sub;repeat_cmp] repeat_jump /\
  value_x repeat_ge (fr_env (c_frame raw)) A (Tmp (TAtom "chk0")) = Some (half_pointer 8192) /\
  value_x repeat_ge (fr_env (c_frame raw)) L (Tmp (TAtom "i")) = Some (WInt (stored v)) /\
  step repeat_ge raw = Next post /\
  c_mem post = store_bytes (c_mem check) 8192 8 (stored v) /\
  load_bytes (c_mem post) 8192 8 = stored v.

(** An entry, jump, subtraction or comparison can advance
    the path without producing an event. Every store requires
    an event with both of its interpreter steps. *)

Definition ir_unmarked c :=
  match fr_at (c_frame c) with
  | Enter _ _ | Exec _ [] _ => true
  | Exec _ (Let _ _ Sub _ :: _) _ | Exec _ (Let _ _ (Cmp Ne L) _ :: _) _ => true
  | _ => false
  end.

Inductive count_path : config -> nat -> list ir_visit -> config -> Prop :=
| path_here c : count_path c O [] c
| path_control c next k visits last :
    ir_unmarked c = true -> step repeat_ge c = Next next ->
    count_path next k visits last -> count_path c (S k) visits last
| path_visit v k visits last :
    checked_visit v -> count_path (after_write v) k visits last ->
    count_path (checking v) (S (S k)) (v :: visits) last.

Definition body_at e m fuel ins :=
  mkConfig (mkFrame checked_repeat e [] None (Exec (TAtom "body") ins repeat_jump)) [] m fuel.
Definition header e m fuel := body_at e m fuel repeat_body.
Definition after_test e := put (TAtom "chk0") (half_pointer 8192) e.
Definition header_visit e m fuel x :=
  mkVisit (header e m fuel)
    (body_at (after_test e) m fuel [repeat_store;repeat_sub;repeat_cmp])
    (body_at (after_test e) (store_bytes m 8192 8 x) fuel [repeat_sub;repeat_cmp]) x.

Local Lemma stored_word m x :
  0 <= x < size_modulus S64 ->
  load_bytes (store_bytes m 8192 8 x) 8192 8 = x.
Proof.
  intro Fit.
  change (load_bytes (store_bytes m 8192 8 x) 8192 (Z.of_nat (size_bytes S64)) = x).
  rewrite <- read_at_load_bytes.
  - change (read_at S64 (write_at S64 (m_bytes m) 8192 x) 8192 = x).
    rewrite read_write_at_same. now apply wrap_small.
  - intros i Range. cbn [m_bytes store_bytes].
    assert ((8192 <=? 8192 + i) && (8192 + i <? 8192 + 8) = true).
    { change (0 <= i < 8) in Range. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
    rewrite H. unfold byte_of. apply Z.mod_pos_bound. lia.
Qed.

Definition body_ready e m x :=
  lookup (TAtom "p") e = Some (half_pointer 8192) /\
  lookup (TAtom "i") e = Some (WInt x) /\
  access_res m 8192 (Obj (global_id 8192)) 8 Write 1 = Some ok.

Local Lemma value_count e x :
  lookup (TAtom "i") e = Some (WInt x) -> 0 <= x < size_modulus S64 ->
  value_x repeat_ge (after_test e) L (Tmp (TAtom "i")) = Some (WInt x).
Proof.
  intros I Fit. unfold after_test. cbn [value_x]. rewrite lookup_put_name.
  change (match lookup (TAtom "i") e with
    | Some v => word_at_class L v | None => None end = Some (WInt x)).
  rewrite I. change (Some (WInt (wrap S64 x)) = Some (WInt x)).
  now rewrite wrap_small.
Qed.

Lemma header_checked e m fuel x :
  body_ready e m x -> 0 <= x < size_modulus S64 -> checked_visit (header_visit e m fuel x).
Proof.
  intros (P & I & Access) Fit.
  pose proof (value_count _ _ I Fit) as Value.
  unfold checked_visit. cbn [header_visit checking writing after_write stored header
    body_at c_frame fr_env fr_fn fr_doomed fr_at c_mem].
  repeat split; try reflexivity; try assumption.
  - cbn [step body_at header c_frame c_mem fr_at fr_doomed repeat_body repeat_test inst_step
      op_arg_classes map2_option value_x fr_env]. rewrite P.
    cbn [op_res op_res_int word_at_class half_pointer ptr_addr ptr_cap].
    change (raw_address 8192 0) with 8192. rewrite Z.sub_0_r. now rewrite Access.
  - cbn [step body_at header c_frame c_mem fr_at fr_doomed repeat_store inst_step
      width_value_class fr_env]. rewrite Value.
    cbn [value_x after_test store_res word_at_class].
    change (lookup (TAtom "chk0") (after_test e)) with (Some (half_pointer 8192)).
    cbn [half_pointer ptr_addr ptr_cap width_bytes].
    change (raw_address 8192 0) with 8192. now rewrite Access.
  - now apply stored_word.
Qed.

(** ## Following the back edge

    The subtraction produces a 64-bit word. The comparison
    turns that word into a branch condition. The interpreter
    follows the poll edge without a runtime intervention,
    matching the clear poll flag on the native thread. *)

Definition next_env e y := put (TAtom "next") (WInt y) (after_test e).
Definition branch_env e y :=
  put (TAtom "more") (WInt (if y =? 0 then 0 else 1)) (next_env e y).
Definition target_at e m fuel l :=
  mkConfig (mkFrame checked_repeat e [] None (Enter l (Some (TAtom "body")))) [] m fuel.

Local Lemma count_subtract e m fuel x :
  lookup (TAtom "i") e = Some (WInt x) -> 0 <= x < size_modulus S64 ->
  step repeat_ge (body_at (after_test e) m fuel [repeat_sub;repeat_cmp]) =
    Next (body_at (next_env e (wrap S64 (x-1))) m fuel [repeat_cmp]).
Proof.
  intros I Fit. cbn [step body_at c_frame c_mem fr_at fr_doomed
    repeat_sub inst_step fr_env op_arg_classes map2_option].
  rewrite (value_count _ _ I Fit). reflexivity.
Qed.

Local Lemma count_compare e m fuel y :
  0 <= y < size_modulus S64 ->
  step repeat_ge (body_at (next_env e y) m fuel [repeat_cmp]) =
    Next (body_at (branch_env e y) m fuel []).
Proof.
  intro Fit. cbn [step body_at c_frame c_mem fr_at fr_doomed
    repeat_cmp inst_step fr_env op_arg_classes map2_option].
  assert (NextWord : value_x repeat_ge (next_env e y) L (Tmp (TAtom "next")) = Some (WInt y)).
  { change (Some (WInt (wrap S64 y)) = Some (WInt y)). now rewrite wrap_small. }
  rewrite NextWord.
  change (value_x repeat_ge (next_env e y) L (Const 0)) with (Some (WInt 0)).
  cbn [op_res op_res_int fmt_of alu cond_bit]. unfold branch_env.
  destruct (y =? 0); reflexivity.
Qed.

Local Lemma count_jump e m fuel y :
  step repeat_ge (body_at (branch_env e y) m fuel []) =
    Next (target_at (branch_env e y) m fuel (if y =? 0 then TAtom "exit" else TAtom "body")).
Proof. unfold branch_env. destruct (y =? 0); reflexivity. Qed.

Definition incoming_env e y := put (TAtom "i") (WInt y) (branch_env e y).

Local Lemma count_continue e m fuel y :
  0 < fuel -> 0 <= y < size_modulus S64 ->
  step repeat_ge (target_at (branch_env e y) m fuel (TAtom "body")) =
    Next (header (incoming_env e y) m (fuel-1)).
Proof.
  intros Positive Fit. cbn [step target_at c_frame c_fuel fr_at].
  rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)).
  change (Next (header (incoming_env e y) m (fuel-1))) with
    (Next (header (put (TAtom "i") (WInt y) (branch_env e y)) m (fuel-1))).
  replace (WInt y) with (WInt (wrap S64 y)) by now rewrite wrap_small.
  reflexivity.
Qed.

Local Lemma incoming_ready e m x y :
  body_ready e m x ->
  body_ready (incoming_env e y) (store_bytes m 8192 8 x) y.
Proof.
  intros (Ptr & _ & Access). split; [|exact (conj eq_refl Access)].
  unfold incoming_env, branch_env, next_env, after_test.
  rewrite !lookup_put_name. exact Ptr.
Qed.

Definition decremented e m fuel x :=
  let y := wrap S64 (x-1) in
  target_at (branch_env e y) (store_bytes m 8192 8 x) fuel
    (if y =? 0 then TAtom "exit" else TAtom "body").

Local Lemma count_visit e m fuel x k visits last :
  body_ready e m x -> 0 <= x < size_modulus S64 ->
  count_path (decremented e m fuel x) k visits last ->
  count_path (header e m fuel) (5+k) (header_visit e m fuel x :: visits) last.
Proof.
  intros Ready Fit Tail. apply (path_visit _ _ _ _ (header_checked _ _ fuel _ Ready Fit)).
  eapply path_control; [reflexivity|apply count_subtract; [exact (proj1 (proj2 Ready))|exact Fit]|].
  eapply path_control; [reflexivity|apply count_compare, wrap_range|].
  eapply path_control; [reflexivity|apply count_jump|exact Tail].
Qed.

Definition count_exit e m :=
  mkConfig (mkFrame checked_repeat e [] None (Exec (TAtom "exit") [] (JRet (Tmp (TAtom "i")))))
    [] m 0.

Local Lemma count_finish e m :
  body_ready e m 1 ->
  exists last,
    count_path (decremented e m 1 1) 1 [] last /\
    step repeat_ge last = Done (Ret (WInt 1)) /\ load_bytes (c_mem last) 8192 8 = 1.
Proof.
  intros (_ & I & _). exists (count_exit (branch_env e 0) (store_bytes m 8192 8 1)).
  split.
  - eapply path_control; [reflexivity| |apply path_here]. reflexivity.
  - split.
    + cbn [step count_exit jump_step c_frame fr_env fr_fn fr_at fr_doomed checked_repeat
        fn_ret value_x]. unfold branch_env, next_env, after_test. rewrite !lookup_put_name.
      rewrite I. reflexivity.
    + cbn [c_mem count_exit]. apply stored_word. change (0 <= 1 < 2 ^ 64). lia.
Qed.

(** ## Matching payloads

    The IR observation evaluates the raw store operands in the
    environment where the store runs. It reads back the eight
    bytes at that address from the next memory. The native
    observation takes the same fields from the trace reader. *)

Definition ir_observation v :=
  let e := fr_env (c_frame (writing v)) in
  match value_x repeat_ge e A (Tmp (TAtom "chk0")), value_x repeat_ge e L (Tmp (TAtom "i")) with
  | Some (WPtr p), Some (WInt x) =>
      let a := raw_address (ptr_addr p) 0 in
      Some (a,x,load_bytes (c_mem (after_write v)) a 8)
  | _, _ => None
  end.
Definition native_observation (event : write_event) :=
  let '(_,a,x,v) := event in Some (a,x,v).

Lemma visit_observation v :
  checked_visit v -> ir_observation v = Some (8192,stored v,stored v).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & Address & Value & _ & _ & Stored).
  unfold ir_observation. cbv zeta. rewrite Address, Value.
  cbn [half_pointer ptr_addr]. change (raw_address 8192 0) with 8192.
  now rewrite Stored.
Qed.

Definition visits_cost k := (k * 6 + 6)%nat.

Lemma ir_visits k e m :
  Z.of_nat k < size_modulus S64 ->
  body_ready e m (visit_word k) ->
  exists visits last,
    count_path (header e m (Z.of_nat k + 1)) (visits_cost k) visits last /\
    map ir_observation visits = map native_observation (visit_stores k) /\
    step repeat_ge last = Done (Ret (WInt 1)) /\ load_bytes (c_mem last) 8192 8 = 1.
Proof.
  revert e m. induction k as [|k IH]; intros e m Fit Ready.
  - destruct (count_finish _ _ Ready) as (last & Exit & Done).
    exists [header_visit e m 1 (visit_word 0)], last. split.
    + exact (count_visit _ _ _ _ _ _ _ Ready (wrap_range S64 _) Exit).
    + split; [|exact Done]. cbn [map].
      rewrite (visit_observation _ (header_checked _ _ 1 _ Ready (wrap_range S64 _))).
      reflexivity.
  - set (x := visit_word (S k)) in *.
    set (fuel := Z.of_nat (S k) + 1).
    assert (Dec : wrap S64 (x - 1) = visit_word k).
    { unfold x, visit_word. rewrite wrap_sub_l, Nat2Z.inj_succ. f_equal. lia. }
    assert (More : (visit_word k =? 0) = false).
    { apply Z.eqb_neq. unfold visit_word. rewrite Nat2Z.inj_succ in Fit.
      rewrite wrap_small by lia. lia. }
    destruct (IH _ _ ltac:(lia) (incoming_ready _ _ _ (visit_word k) Ready))
      as (visits & last & Path & Writes & Done).
    exists (header_visit e m fuel x :: visits), last. split.
    + assert (Cost : visits_cost (S k) = (5 + S (visits_cost k))%nat)
        by (unfold visits_cost; lia).
      rewrite Cost. apply count_visit; [exact Ready|apply wrap_range|].
      unfold decremented. rewrite Dec, More.
      eapply path_control; [reflexivity|apply count_continue; [lia|apply wrap_range]|].
      replace (fuel - 1) with (Z.of_nat k + 1) by lia. exact Path.
    + split; [|exact Done]. cbn [map visit_stores].
      rewrite (visit_observation _ (header_checked _ _ fuel _ Ready (wrap_range S64 _))), Writes.
      reflexivity.
Qed.

(** ## Reaching each check from the call frame

    The entry block binds the arguments. The first [[phi]]
    chooses the initial count from the caller. Later visits
    use the result of the subtraction instead. *)

Definition first_env n := put (TAtom "i") (WInt (wrap S64 n)) (before_count n).
Definition ir_steps k := (3 + visits_cost k)%nat.

Local Lemma ir_enter n visits last :
  let k := back_edges n in
  count_path (header (first_env n) half_memory (Z.of_nat k + 1)) (visits_cost k) visits last ->
  count_path (count_start n) (ir_steps k) visits last.
Proof.
  cbv zeta. intros Tail. set (k := Z.of_nat (back_edges n)) in *.
  set (entry := mkConfig (mkFrame checked_repeat (before_count n) [] None
    (Exec (TAtom "entry") [] (JGoto (To (TAtom "body"))))) [] half_memory (k+2)).
  assert (Enter : step repeat_ge (count_start n) = Next entry).
  { unfold count_start. fold k. cbn [step c_frame c_fuel fr_at repeat_initial].
    rewrite (proj2 (Z.eqb_neq (k+3) 0) ltac:(lia)). unfold entry.
    replace (k+2) with (k+3-1) by lia. reflexivity. }
  eapply path_control; [reflexivity|exact Enter|].
  set (body := mkConfig (mkFrame checked_repeat (before_count n) [] None
    (Semantics.Enter (TAtom "body") (Some (TAtom "entry")))) [] half_memory (k+2)).
  apply (path_control _ body); [reflexivity|reflexivity|].
  eapply path_control; [reflexivity| |exact Tail].
  cbn [step body c_frame c_fuel fr_at].
  rewrite (proj2 (Z.eqb_neq (k+2) 0) ltac:(lia)).
  unfold first_env. replace (k+1) with (k+2-1) by lia.
  replace (WInt (wrap S64 n)) with (WInt (wrap S64 (wrap S64 n))) by now rewrite wrap_wrap.
  reflexivity.
Qed.

Definition reached_visit start v :=
  checked_visit v /\
  mreachable repeat_ge (start,16384) (checking v,16384) /\
  mreachable repeat_ge (start,16384) (writing v,16384) /\
  mreachable repeat_ge (start,16384) (after_write v,16384).

Lemma visits_reached start c cost visits last :
  count_path c cost visits last ->
  mreachable repeat_ge (start,16384) (c,16384) ->
  Forall (reached_visit start) visits /\
  mreachable repeat_ge (start,16384) (last,16384).
Proof.
  intro Path. induction Path as [c|c next k vs last _ Step _ IH|v k vs last Visit _ IH]; intro Reach.
  - split; [constructor|exact Reach].
  - apply IH. eapply rt_trans; [exact Reach|]. now apply rt_step, mstep_next.
  - pose proof Visit as (_ & _ & _ & _ & _ & Test & _ & _ & _ & Raw & _).
    assert (Store : mreachable repeat_ge (start,16384) (writing v,16384)).
    { eapply rt_trans; [exact Reach|]. now apply rt_step, mstep_next. }
    assert (After : mreachable repeat_ge (start,16384) (after_write v,16384)).
    { eapply rt_trans; [exact Store|]. now apply rt_step, mstep_next. }
    destruct (IH After) as (Rest & End). split; [|exact End]. constructor; [|exact Rest].
    exact (conj Visit (conj Reach (conj Store After))).
Qed.

(** ## The reference driver

    The interpreter splits its positive step budget in half
    at each recursive call. We relate that binary budget to
    the length of the path above. This lets us account for
    the final return even when the counter starts at zero. *)

Local Fixpoint drive ge n s :=
  match n with
  | O => inl s
  | S k => match Transport.Model.run_step ge s with
           | inl t => drive ge k t
           | inr r => inr r
           end
  end.

Local Lemma drive_plus ge n m s :
  drive ge (n+m) s =
    match drive ge n s with inl t => drive ge m t | inr r => inr r end.
Proof.
  revert s. induction n as [|n IH]; intro s; [reflexivity|].
  cbn [Nat.add drive]. destruct (Transport.Model.run_step ge s); [apply IH|reflexivity].
Qed.

Local Lemma binary_drive ge p s :
  Transport.Model.run_steps ge p s = drive ge (Pos.to_nat p) s.
Proof.
  revert s. induction p as [p IH|p IH|]; intro s.
  - rewrite Pos2Nat.inj_xI. replace (2 * Pos.to_nat p)%nat
      with (Pos.to_nat p + Pos.to_nat p)%nat by lia.
    cbn [Transport.Model.run_steps drive]. destruct (Transport.Model.run_step ge s); [|reflexivity].
    rewrite drive_plus, !IH. destruct (drive _ _ _); [apply IH|reflexivity].
  - rewrite Pos2Nat.inj_xO. replace (2 * Pos.to_nat p)%nat
      with (Pos.to_nat p + Pos.to_nat p)%nat by lia.
    cbn [Transport.Model.run_steps]. rewrite drive_plus, !IH.
    destruct (drive _ _ _); [apply IH|reflexivity].
  - cbn [Transport.Model.run_steps]. change (Pos.to_nat 1) with 1%nat.
    cbn [drive]. destruct (Transport.Model.run_step ge s); reflexivity.
Qed.

Local Lemma drive_next c d cost :
  step repeat_ge c = Next d ->
  drive repeat_ge (S cost) (c,16384) = drive repeat_ge cost (d,16384).
Proof. intro Step. cbn [drive Transport.Model.run_step]. now rewrite Step. Qed.

Local Lemma drive_path c cost visits last :
  count_path c cost visits last ->
  step repeat_ge last = Done (Ret (WInt 1)) ->
  drive repeat_ge (S cost) (c,16384) = inr (Finished (Ret (WInt 1))).
Proof.
  intro Path. induction Path as [c|c next k vs last _ Step _ IH|v k vs last Visit _ IH]; intro End.
  - cbn [drive Transport.Model.run_step]. now rewrite End.
  - rewrite (drive_next _ _ _ Step). now apply IH.
  - destruct Visit as (_ & _ & _ & _ & _ & Test & _ & _ & _ & Raw & _).
    rewrite (drive_next _ _ _ Test), (drive_next _ _ _ Raw). now apply IH.
Qed.

(** We give [run_steps] the exact number of transitions and
    one more step for the return. The default gas limit of
    [Run.Driver.run] would truncate the longest runs. *)
Definition repeat_ir n :=
  Transport.Model.run_steps repeat_ge (Pos.of_nat (S (ir_steps (back_edges n))))
    (count_start n,16384).

Theorem repeat_ir_run n :
  repeat_ir n = inr (Finished (Ret (WInt 1))) /\
  exists visits last,
    count_path (count_start n) (ir_steps (back_edges n)) visits last /\
    Forall (reached_visit (count_start n)) visits /\
    mreachable repeat_ge (count_start n,16384) (last,16384) /\
    step repeat_ge last = Done (Ret (WInt 1)) /\ load_bytes (c_mem last) 8192 8 = 1 /\
    map ir_observation visits = map native_observation (visit_stores (back_edges n)).
Proof.
  destruct (back_edge_count n) as (Fit & First).
  assert (Ready : body_ready (first_env n) half_memory (visit_word (back_edges n))).
  { rewrite First. repeat split. }
  destruct (ir_visits _ _ _ Fit Ready) as (visits & last & Body & Observed & Done & Last).
  pose proof (ir_enter n _ _ Body) as Path.
  destruct (visits_reached _ _ _ _ _ Path (rt_refl _ _ _)) as (Reached & End).
  split.
  - unfold repeat_ir. rewrite binary_drive, Nat2Pos.id by lia.
    exact (drive_path _ _ _ _ Path Done).
  - exists visits,last. exact (conj Path (conj Reached (conj End (conj Done (conj Last Observed))))).
Qed.

(** ## Every corresponding pair of stores

    Both traces record a store at index zero even when the
    counter starts at zero. In that case the first subtraction
    wraps and the loop executes two to the power of 64 times.
    Indexing visits lets us recover the reached check and the
    matching native instruction at any one of those positions. *)

Lemma visit_at k i :
  (i <= k)%nat ->
  nth_error (visit_stores k) i = Some (put_count (visit_word (k-i))).
Proof.
  revert i. induction k as [|k IH]; intros [|i] Bound; try lia; try reflexivity.
  cbn [visit_stores nth_error Nat.sub]. apply IH. lia.
Qed.

Definition matching_visit n visits trace i :=
  let word := visit_word (back_edges n-i) in
  exists v, nth_error visits i = Some v /\ reached_visit (count_start n) v /\
    stored v = word /\ ir_observation v = Some (8192,word,word) /\
    nth_error (writes_from (repeat_machine n) trace) i = Some (count_store,8192,word,word).

Local Lemma all_matched n visits trace :
  Forall (reached_visit (count_start n)) visits ->
  map ir_observation visits = map native_observation (visit_stores (back_edges n)) ->
  writes_from (repeat_machine n) trace = visit_stores (back_edges n) ->
  forall i, (i <= back_edges n)%nat -> matching_visit n visits trace i.
Proof.
  intros Reach Observed Writes i Bound.
  pose proof (f_equal (fun l => nth_error l i) Observed) as At.
  cbn beta in At. rewrite !nth_error_map, visit_at in At by exact Bound.
  destruct (nth_error visits i) as [v|] eqn:Here; [|discriminate].
  pose proof (proj1 (Forall_forall _ _) Reach _ (nth_error_In _ _ Here)) as Reached.
  cbn [option_map] in At. injection At as Match.
  pose proof (visit_observation _ (proj1 Reached)) as Source.
  unfold matching_visit. exists v. split; [exact Here|]. split; [exact Reached|].
  split.
  - rewrite Source in Match. injection Match. auto.
  - split; [exact Match|]. rewrite Writes. exact (visit_at _ _ Bound).
Qed.

Theorem repeat_agreement hs n :
  repeat_ir n = inr (Finished (Ret (WInt 1))) /\
  exists visits last t trace,
    count_path (count_start n) (ir_steps (back_edges n)) visits last /\
    step repeat_ge last = Done (Ret (WInt 1)) /\
    repeat_run hs n = Some (Returned 16384,t,trace) /\
    get_reg S64 RAX t = 0 /\ get_reg S64 RDX t = 1 /\
    load_bytes (c_mem last) 8192 8 = 1 /\
    read_at S64 (bytes t) 8192 = load_bytes (c_mem last) 8192 8 /\
    Forall (reached_visit (count_start n)) visits /\
    Forall permitted_write (writes_from (repeat_machine n) trace) /\
    map ir_observation visits = map native_observation (writes_from (repeat_machine n) trace) /\
    Z.of_nat (List.length visits) = (if wrap S64 n =? 0 then size_modulus S64 else wrap S64 n) /\
    (forall i, (i <= back_edges n)%nat -> matching_visit n visits trace i).
Proof.
  destruct (repeat_ir_run n) as (IR & visits & last & Path & Reach & _ & Return & Word & Seen).
  destruct (count_down_all hs n) as
    (t & trace & Run & Writes & Count & Permit & D & A & _ & _ & _ & _ & _ & Final).
  split; [exact IR|]. exists visits,last,t,trace. split; [exact Path|].
  split; [exact Return|]. split; [exact Run|]. split; [exact A|]. split; [exact D|].
  split; [exact Word|]. split; [now rewrite Final, Word|]. split; [exact Reach|].
  split; [exact Permit|].
  assert (Match : map ir_observation visits = map native_observation (writes_from (repeat_machine n) trace))
    by now rewrite Writes.
  split; [exact Match|]. split.
  - rewrite <- (length_map ir_observation), Match, length_map. exact Count.
  - exact (all_matched _ _ _ Reach Seen Writes).
Qed.

Theorem compiled_repeat_agreement n :
  exists ps outputs,
    compile_allocated_checks CMCombined unchecked_repeat = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [repeat_code] /\
    final_module CMCombined unchecked_repeat = Some repeat_module /\
    call_frame checked_repeat (repeat_args n) = Some (repeat_initial n) /\
    repeat_ir n = inr (Finished (Ret (WInt 1))) /\
    forall hs, exists visits last t trace,
      count_path (count_start n) (ir_steps (back_edges n)) visits last /\
      repeat_run hs n = Some (Returned 16384,t,trace) /\
      get_reg S64 RDX t = 1 /\ read_at S64 (bytes t) 8192 = load_bytes (c_mem last) 8192 8 /\
      map ir_observation visits = map native_observation (writes_from (repeat_machine n) trace) /\
      (forall i, (i <= back_edges n)%nat -> matching_visit n visits trace i).
Proof.
  destruct compiled_repeat as (ps & outputs & _ & Compiled & All & First & _).
  destruct (repeat_function n) as (Final & _ & _ & Entry).
  exists ps,outputs. split; [exact Compiled|]. split; [exact All|]. split; [exact First|].
  split; [exact Final|]. split; [exact Entry|]. split; [exact (proj1 (repeat_ir_run n))|].
  intro hs. destruct (repeat_agreement hs n) as
    (_ & visits & last & t & trace & Path & _ & Run & _ & D & _ & Word & _ & _ & Match & _ & Each).
  exists visits,last,t,trace. exact (conj Path (conj Run (conj D (conj Word (conj Match Each))))).
Qed.

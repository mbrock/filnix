(** A ghost home can hold any value until the function first writes
    it. The [[validator]] checks that a definition [[dominance|dominates]]
    each use, so the two executions agree whenever they read a
    [[temporary]]. We keep this agreement for suspended callers too,
    except for the results that the callee has yet to return. *)

From Stdlib Require Import String List Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Semantics Machine
  Validate Dominance Sites Walk Steps Invariant Single.
From Backend Require Import Abi Located LocatedAllocation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which names have values

    A definition comes into scope when the instruction or [[phi]]
    that defines it finishes. On an edge we still need the predecessor's
    values to evaluate the incoming phi operands. *)

Definition scope (f : func) l k (D : name -> Prop) :=
  (variadic_func f = true -> D va_snapshot) /\
  forall n s d, In (n, s, d) (def_positions f) ->
    site_dominates (fn_doms f) l k s = true -> D n.

Definition extend (D : name -> Prop) (ds : list name) := fun n => D n \/ In n ds.

Definition incoming (b : block) from (D : name -> Prop) :=
  forall p d k pairs n, from = Some p -> In (Phi d k pairs) (b_phis b) ->
    lookup p pairs = Some (Tmp n) -> D n.

Inductive ready (f : func) (D : name -> Prop) : point -> Prop :=
| snapshot_ready xs b bs : fn_blocks f = b :: bs -> variadic_func f = true ->
    (forall p, In p (fn_params f) -> D (snd p)) -> ready f D (Snapshot xs (b_label b))
| enter_ready l from : is_reachable (fn_doms f) l = true -> scope f l (-1) D ->
    (forall b, find_block l (fn_blocks f) = Some b -> incoming b from D) ->
    ready f D (Enter l from)
| exec_ready b k ins : find_block (b_label b) (fn_blocks f) = Some b ->
    is_reachable (fn_doms f) (b_label b) = true ->
    skipn k (b_insts b) = ins -> (k <= length (b_insts b))%nat ->
    scope f (b_label b) (Z.of_nat k) D -> ready f D (Exec (b_label b) ins (b_jump b)).

Lemma facts md f : valid md = Some true -> In (IFunc f) md ->
  exists b bs, fn_blocks f = b :: bs /\ block_intervals (b :: bs) = Some (fn_doms f) /\
    no_dups (map b_label (fn_blocks f)) = true /\ definitions_dominate f (fn_doms f) = true /\
    forallb (valid_block md f (temp_defs f)) (fn_blocks f) = true.
Proof.
  unfold valid, valid_items. intros V M. destruct (existsb _ md); [discriminate|].
  injection V as V. apply andb_true_iff in V as [_ V]. apply forallb_forall with (x:=IFunc f) in V; auto.
  change (valid_func md f = true) in V. unfold valid_func in V. unfold fn_doms.
  destruct (fn_blocks f) as [|b bs] eqn:B; try discriminate.
  destruct (block_intervals (b :: bs)) eqn:I; try discriminate.
  repeat rewrite andb_true_iff in V. exists b, bs. repeat split; tauto.
Qed.

Lemma at_start md f b bs D : valid md = Some true -> In (IFunc f) md ->
  fn_blocks f = b :: bs -> (forall p, In p (fn_params f) -> D (snd p)) ->
  (variadic_func f = true -> D va_snapshot) -> ready f D (Enter (b_label b) None).
Proof.
  intros V M B Params Va. destruct (facts _ _ V M) as (a & rest & A & Dom & _).
  rewrite B in A. injection A as <- <-. constructor.
  - exact (dom_entry _ _ _ Dom).
  - split; auto. intros n s d Pos H. unfold def_positions in Pos.
    apply in_app_or in Pos as [P|P].
    + apply in_map_iff in P as (p & E & I). injection E as <- <- <-. auto.
    + apply in_flat_map in P as (c & _ & P). unfold block_positions in P.
      assert (J : exists l j, s = SAt l j /\ -1 <= j).
      { apply in_app_or in P as [P|P].
        - apply in_map_iff in P as ([x k ps] & E & _). injection E as <- <- <-. eauto with zarith.
        - destruct (inst_positions_in _ _ _ _ _ _ P) as (k & i & _ & -> & _). eauto with zarith. }
      destruct J as (l & j & -> & Bound). simpl in H.
      destruct (name_eqb l (b_label b)) eqn:E; [apply Z.ltb_lt in H; lia|].
      rewrite (dom_entry_top _ _ _ Dom _ H), name_eqb_refl in E. discriminate.
  - unfold incoming. intros. discriminate.
Qed.

Lemma position f n l j d : In (n, SAt l j, d) (def_positions f) ->
  exists b, In b (fn_blocks f) /\ b_label b = l /\
    ((j = -1 /\ In n (map phi_name (b_phis b))) \/
     exists k i, j = Z.of_nat k /\ nth_error (b_insts b) k = Some i /\
       In n (map fst (inst_temp_defs i))).
Proof.
  unfold def_positions. intros H. apply in_app_or in H as [H|H].
  - apply in_map_iff in H as (p & E & _). discriminate.
  - apply in_flat_map in H as (b & B & H). exists b. split; auto.
    unfold block_positions in H. apply in_app_or in H as [H|H].
    + apply in_map_iff in H as ([x c ps] & E & I). injection E as <- <- <-.
      split; auto. left. split; auto. exact (in_map phi_name _ _ I).
    + destruct (inst_positions_in _ _ _ _ _ _ H) as (k & i & K & E & _ & N).
      injection E as -> ->. split; auto. right. exists k, i. auto.
Qed.

Lemma advance md f b k D ds : valid md = Some true -> In (IFunc f) md ->
  find_block (b_label b) (fn_blocks f) = Some b -> scope f (b_label b) k D ->
  (k = -1 /\ ds = map phi_name (b_phis b)) \/
  (exists j i, k = Z.of_nat j /\ nth_error (b_insts b) j = Some i /\ ds = map fst (inst_temp_defs i)) ->
  scope f (b_label b) (k+1) (extend D ds).
Proof.
  intros V M B [Va S] Step. split; [unfold extend; auto|]. intros n s d P H.
  apply site_next in H as [->|H]; [|left; eauto]. right.
  destruct (facts _ _ V M) as (a & bs & _ & _ & U & _).
  destruct (position _ _ _ _ _ P) as (c & C & L & Def).
  rewrite (find_block_unique _ _ _ _ U B C L) in Def.
  destruct Step as [[-> ->]|(j & i & -> & I & ->)];
    destruct Def as [[E N]|(q & x & E & X & N)]; try lia; auto.
  assert (j = q) by lia. subst q. congruence.
Qed.

Lemma dominated f D l k n : scope f l k D -> dominated_use (temp_sites f) (fn_doms f) l k n = true -> D n.
Proof.
  intros [_ S]. unfold dominated_use. destruct (nm_find _ _) as [ss|] eqn:H; [|discriminate].
  intros U. apply existsb_exists in U as (s & I & U).
  destruct (temp_sites_sound _ _ _ _ H I) as (d & P). eauto.
Qed.

Lemma operands md f D pt : valid md = Some true -> In (IFunc f) md -> ready f D pt ->
  forall n, In n (next_uses pt) -> D n.
Proof.
  intros V M R n U. destruct R as [| |b k ins B Reach K Bound S]; try contradiction.
  destruct (facts _ _ V M) as (a & bs & _ & _ & _ & Dom & _).
  unfold definitions_dominate in Dom. apply forallb_forall with (x:=b) in Dom;
    [|exact (proj1 (find_block_in _ _ _ B))].
  rewrite Reach in Dom. apply andb_true_iff in Dom as [Dom _].
  apply (dominated _ _ _ _ _ S). rewrite <- K in U. clear K S B Reach.
  remember (b_insts b) as xs in *. clear Heqxs.
  remember 0 as j in Dom. replace (Z.of_nat k) with (j + Z.of_nat k) by lia. clear Heqj.
  revert j xs Bound Dom U. induction k; intros j xs Bound H Used.
  - rewrite Nat2Z.inj_0, Z.add_0_r. destruct xs; cbn in H, Used;
      try apply andb_true_iff in H as [H _]; eapply forallb_forall; eauto.
  - destruct xs; [simpl in Bound; lia|]. apply andb_true_iff in H as [_ H].
    replace (j + Z.of_nat (S k)) with (j + 1 + Z.of_nat k) by lia.
    eapply IHk; [simpl in Bound; exact (le_S_n _ _ Bound)|exact H|exact Used].
Qed.

Lemma cross md f b D l : valid md = Some true -> In (IFunc f) md ->
  find_block (b_label b) (fn_blocks f) = Some b -> is_reachable (fn_doms f) (b_label b) = true ->
  scope f (b_label b) (Z.of_nat (length (b_insts b))) D -> In l (jump_succs (b_jump b)) ->
  ready f D (Enter l (Some (b_label b))).
Proof.
  intros V M B R S T. destruct (facts _ _ V M) as (a & bs & A & Dom & U & Uses & _).
  pose proof (proj1 (find_block_in _ _ _ B)) as I.
  assert (Edge : edge (a :: bs) (b_label b) l) by (rewrite <- A; exists b; auto).
  pose proof U as Ua. rewrite A in Ua.
  pose proof (dom_closed _ _ _ Dom _ _ Ua R Edge) as Reach. constructor; auto.
  - destruct S as [Va S]. split; auto. intros n s d P H. apply (S n s d P).
    destruct s as [|x j]; auto. simpl in *.
    destruct (name_eqb x l) eqn:E.
    + apply Z.ltb_lt in H. destruct (position _ _ _ _ _ P) as (c & _ & _ & [[? _]|(? & ? & ? & _)]); lia.
    + destruct (dom_edge _ _ _ Dom _ _ _ Ua R Edge H) as [->|H']; [rewrite name_eqb_refl in E; discriminate|].
      destruct (name_eqb x (b_label b)) eqn:X; auto. apply name_eqb_true in X. subst x.
      destruct (position _ _ _ _ _ P) as (c & C & L & Def).
      rewrite (find_block_unique _ _ _ _ U B C L) in Def. apply Z.ltb_lt.
      destruct Def as [[-> _]|(k & i & -> & K & _)]; [lia|].
      assert (k < length (b_insts b))%nat by (apply nth_error_Some; congruence). lia.
  - intros c C p x k ps n E Ph Pair. injection E as <-.
    destruct (find_block_in _ _ _ C) as [Ic L]. subst l.
    unfold definitions_dominate in Uses. apply forallb_forall with (x:=c) in Uses; auto.
    rewrite Reach in Uses. apply andb_true_iff in Uses as [_ H].
    apply forallb_forall with (x:=Phi x k ps) in H; auto.
    destruct (lookup_some_in _ _ _ _ Pair) as (y & Eq & Y). apply name_eqb_true in Eq. subst y.
    apply forallb_forall with (x:=(b_label b,Tmp n)) in H; auto.
    cbn [fst snd] in H. rewrite R in H. unfold nm_of_list in H. rewrite nm_find_fold_add in H.
    rewrite (lookup_rev_unique _ _ (b_label b) (Z.of_nat (length (b_insts b)))) in H.
    + eapply dominated; eauto.
    + rewrite map_map. exact U.
    + apply in_map_iff. exists b. auto.
Qed.

(** ## Reading operands and writing results

    The two environments can list names in different orders and give
    different answers for names outside the current scope. Each result
    adds its name to the set on which the environments agree. *)

Definition agree (D : name -> Prop) (e v : env) := forall n, D n -> lookup n e = lookup n v.

Lemma bind_one D e v n x : agree D e v -> agree (extend D [n]) (put n x e) (put n x v).
Proof.
  intros A y H. rewrite !lookup_put_name. destruct (name_eqb y n) eqn:E; auto.
  apply name_eqb_false in E. apply A. destruct H as [H|[->|[]]]; auto; contradiction.
Qed.

Lemma values ge e v vs : agree (fun n => In n (value_temps vs)) e v ->
  forall x, In x vs -> forall k, value_x ge e k x = value_x ge v k x.
Proof.
  intros A [n| |] I k; try reflexivity. simpl. rewrite (A n (value_temps_in _ _ I)). reflexivity.
Qed.

Lemma vector ge e v vs : agree (fun n => In n (value_temps vs)) e v ->
  forall ks, map2_option (value_x ge e) ks vs = map2_option (value_x ge v) ks vs.
Proof.
  induction vs as [|x xs IH]; intros A [|k ks]; try reflexivity.
  cbn [map2_option]. rewrite (values _ _ _ _ A x (or_introl eq_refl) k), IH; auto.
  intros n H. apply A. unfold value_temps. simpl. apply in_or_app. auto.
Qed.

Lemma arguments ge e v fn args : agree (fun n => In n (value_temps (fn :: map arg_value args))) e v ->
  map_option (arg_x ge e) args = map_option (arg_x ge v) args.
Proof.
  induction args as [|[k x] args IH]; intros A; auto. cbn [map_option arg_x].
  rewrite (values _ _ _ _ A x (or_intror (or_introl eq_refl)) k), IH; auto.
  intros n H. apply A. unfold value_temps in *. simpl in *. apply in_app_or in H.
  rewrite !in_app_iff. tauto.
Qed.

Lemma flight_inputs ge e v args tail :
  agree (fun n => In n (value_temps (map flight_arg_value args ++ tail))) e v ->
  map_option (flight_arg_x ge e) args = map_option (flight_arg_x ge v) args.
Proof.
  induction args as [|a args IH]; intros A; auto. cbn [map_option]. rewrite IH.
  - pose proof (values ge _ _ _ A (flight_arg_value a) (or_introl eq_refl)) as E.
    destruct a; cbn [flight_arg_value flight_arg_x] in *; rewrite E; auto.
  - intros n H. apply A. unfold value_temps. simpl. apply in_or_app. auto.
Qed.

(** A fold that binds several names evaluates each right hand side
    against the same inputs in both runs. In particular, no phi reads
    a value written by an earlier phi on the same edge. *)
Definition both {X} (R : X -> X -> Prop) a b :=
  match a, b with Some x, Some y => R x y | None, None => True | _, _ => False end.

Lemma bind_many {X} (key : X -> name) (a b : env -> X -> option env) xs D e v :
  agree D e v -> (forall x, In x xs -> forall E u w, agree E u w ->
    both (agree (extend E [key x])) (a u x) (b w x)) ->
  both (agree (extend D (map key xs)))
    (fold_left (fun acc x => let* z := acc in a z x) xs (Some e))
    (fold_left (fun acc x => let* z := acc in b z x) xs (Some v)).
Proof.
  revert D e v. induction xs as [|x xs IH]; intros D e v A F; cbn [fold_left map].
  - intros n [H|[]]. auto.
  - pose proof (F x (or_introl eq_refl) _ _ _ A) as Hx.
    destruct (a e x), (b v x); try contradiction.
    + specialize (IH _ _ _ Hx (fun t I => F t (or_intror I))).
      destruct (fold_left _ xs (Some e0)), (fold_left _ xs (Some e1)); try exact IH.
      intros n H. apply IH. unfold extend in *. simpl in *. tauto.
    + rewrite !fold_env_none. exact I.
Qed.

Lemma phis ge b from D e v : agree D e v -> incoming b from D ->
  both (agree (extend D (map phi_name (b_phis b))))
    (phis_env ge (b_phis b) from e) (phis_env ge (b_phis b) from v).
Proof.
  intros A H. destruct from as [p|]; unfold phis_env.
  - apply bind_many; auto. intros [d k ps] Ph E u w B. simpl.
    destruct (lookup p ps) as [x|] eqn:L; [|exact I].
    assert (Eq : value_x ge e k x = value_x ge v k x).
    { destruct x as [n| |]; try reflexivity. simpl. now rewrite (A n (H _ _ _ _ _ eq_refl Ph L)). }
    rewrite Eq. destruct (value_x ge v k x); [now apply bind_one|exact I].
  - destruct (b_phis b); [intros n [N|[]]; auto|exact I].
Qed.

Lemma results r o D e v : agree D e v ->
  both (agree (extend D (result_names r))) (returned_env r o e) (returned_env r o v).
Proof.
  intros A. destruct o, r; cbn [returned_env result_names]; try exact I;
    try solve [intros n [N|[]]; auto].
  - destruct (word_at_class _ _); [now apply bind_one|exact I].
  - destruct (negb _) eqn:H; [exact I|]. apply negb_false_iff, Nat.eqb_eq in H.
    replace (map fst rs) with (map (fun p => fst (fst p)) (combine rs xs)).
    2: { revert xs H. induction rs; intros [|x xs] H; simpl in *; try discriminate; auto.
         f_equal. apply IHrs. lia. }
    apply bind_many; auto. intros x _ E u w B. destruct (word_at_class _ _); [now apply bind_one|exact I].
Qed.

(** An allocation may choose any fresh address. The continuations
    agree when we supply the same address to both. *)
Inductive outputs (D : name -> Prop) : inst_out -> inst_out -> Prop :=
| continuing e v ls m : agree D e v -> outputs D (IContinue e ls m) (IContinue v ls m)
| stopping o : outputs D (IStop o) (IStop o)
| calling g xs pd : outputs D (ICall g xs pd) (ICall g xs pd)
| outside g : outputs D (ICallOutside g) (ICallOutside g)
| allocating q k h :
    (forall base, let '(e, ls, m) := k base in let '(v, ls', m') := h base in
      agree D e v /\ ls = ls' /\ m = m') -> outputs D (IFresh q k) (IFresh q h).

Definition after D i := extend D (map fst (inst_temp_defs i)).

Local Ltac finish_out :=
  repeat first [ exact I | solve [constructor; try apply bind_one; auto; intros ? [?|[]]; auto]
    | match goal with |- context [match ?x with _ => _ end] => destruct x end ].

Lemma instruction ge md f e v ls why pt m i D :
  valid_inst md (temp_defs f) i = true -> agree D e v ->
  agree (fun n => In n (inst_uses i)) e v ->
  (forall d args, i = Let d P VaArgs args -> lookup va_snapshot e = lookup va_snapshot v) ->
  both (outputs (after D i)) (inst_step ge (mkFrame f e ls why pt) m i)
                              (inst_step ge (mkFrame f v ls why pt) m i).
Proof.
  intros Valid A U Va. destruct i; cbn [inst_uses] in U.
  - destruct (special_let o) eqn:Special.
    + destruct o; try discriminate Special; destruct k; cbn [inst_step fr_env fr_locals]; try exact I;
        destruct args as [|arg0 [|y args]]; try exact I.
      all: try rewrite (values ge _ _ _ U arg0 (or_introl eq_refl)).
      all: try rewrite (Va d _ eq_refl).
      all: unfold bind_res; finish_out.
    + rewrite !inst_step_let by exact Special. cbn [fr_env fr_locals].
      destruct (op_arg_classes o k) as [ks|]; [|exact I]. rewrite (vector ge _ _ _ U).
      destruct (map2_option _ _ _) as [xs|]; [|exact I].
      destruct (op_res o k xs m) as [[r m'| |q h]|]; try exact I; try constructor.
      * destruct r; constructor. now apply bind_one.
      * intros base. destruct (h base). split; [now apply bind_one|auto].
  - cbn [inst_step fr_env fr_locals]. rewrite (flight_inputs ge _ _ _ _ U).
    destruct lower; cbn [flight_cap].
    + finish_out.
    + rewrite (values ge _ _ _ U p (in_or_app _ [p] p (or_intror (or_introl eq_refl)))). finish_out.
  - cbn [inst_step fr_env fr_locals]. destruct (width_value_class w); [|exact I].
    rewrite (values ge _ _ _ U _ (or_introl eq_refl)), (values ge _ _ _ U _ (or_intror (or_introl eq_refl))).
    unfold store_out. finish_out.
  - cbn [inst_step fr_env fr_locals].
    rewrite (values ge _ _ _ U _ (or_introl eq_refl)), (values ge _ _ _ U _ (or_intror (or_introl eq_refl))).
    finish_out.
  - destruct callee; try exact I. cbn [inst_step fr_env fr_locals]. rewrite (arguments ge _ _ _ _ U).
    unfold external_call. finish_out.
  - cbn [inst_step fr_env fr_locals]. rewrite (arguments ge _ _ _ _ U), (values ge _ _ _ U _ (or_introl eq_refl)).
    finish_out.
  - cbn [inst_step fr_env fr_locals]. destruct (lookup x ls) as [[|]|]; try exact I.
    constructor. intros base. split; [intros n [N|[]]; auto|auto].
  - constructor. intros n [N|[]]. auto.
  - constructor. intros n [N|[]]. auto.
  - constructor. intros n [N|[]]. auto.
  - assert (Inputs : map_option (fun rv => value_x ge e W (snd rv)) ins =
                     map_option (fun rv => value_x ge v W (snd rv)) ins).
    { clear Valid Va. induction ins as [|x xs IH]; auto. cbn [map_option].
      rewrite (values ge _ _ _ U _ (or_introl eq_refl)), IH; auto.
      intros n N. apply U. unfold value_temps. simpl. apply in_or_app. auto. }
    destruct m0; cbn [inst_step fr_env fr_locals]; try rewrite Inputs; finish_out.
    all: destruct outs; [apply continuing; intros n [N|[]]; auto|cbn in Valid; rewrite !andb_false_r in Valid; discriminate].
Qed.

(** ## Matching the two steps

    Before writing any homes, we run the IR evaluator on two
    configurations. One uses the IR environments and the other uses
    the environments read from the stores. The change in stack depth
    tells us which store receives the results. *)

Definition covered (f : func) (D : name -> Prop) :=
  forall n, D n -> In n (map fst (function_temps f)).

Inductive stack (md : module) : list (frame * pending) -> list (frame * pending) -> Prop :=
| empty_stack : stack md [] []
| suspended f e v ls why pt pd cs ds D :
    In (IFunc f) md -> agree D e v ->
    covered f (extend D (result_names (pd_res pd))) ->
    ready f (extend D (result_names (pd_res pd))) pt -> stack md cs ds ->
    stack md ((mkFrame f e ls why pt,pd)::cs) ((mkFrame f v ls why pt,pd)::ds).

Inductive move (md : module) (f : func) (v : env) :
    list (frame * pending) -> list (frame * pending) -> config -> config -> Prop :=
| local_move cs ds D e' v' ls why pt m fuel :
    ready f D pt -> covered f D -> agree D e' v' ->
    move md f v cs ds (mkConfig (mkFrame f e' ls why pt) cs m fuel)
                       (mkConfig (mkFrame f v' ls why pt) ds m fuel)
| push_move cs ds g xs fr e ls why pt pd m fuel :
    In (IFunc g) md -> call_frame g xs = Some fr ->
    stack md ((mkFrame f e ls why pt,pd)::cs) ((mkFrame f v ls why pt,pd)::ds) ->
    move md f v cs ds (mkConfig fr ((mkFrame f e ls why pt,pd)::cs) m fuel)
                       (mkConfig fr ((mkFrame f v ls why pt,pd)::ds) m fuel)
| pop_move cs ds g e0 v0 ls why pt pd D e' v' m fuel :
    In (IFunc g) md -> stack md cs ds -> ready g D pt -> covered g D -> agree D e' v' ->
    move md f v ((mkFrame g e0 ls why pt,pd)::cs) ((mkFrame g v0 ls why pt,pd)::ds)
       (mkConfig (mkFrame g e' ls why pt) cs m fuel) (mkConfig (mkFrame g v' ls why pt) ds m fuel).

Inductive together (R : config -> config -> Prop) : step_result -> step_result -> Prop :=
| next_pair c d : R c d -> together R (Next c) (Next d)
| done_pair o : together R (Done o) (Done o)
| stuck_pair why : together R (Stuck why) (Stuck why)
| fresh_pair q k h : (forall base, R (k base) (h base)) -> together R (Fresh q k) (Fresh q h).

Section Eval.
Context (ge : genv) (f : func) (e v : env) (ls : list (name * option Z))
        (why : option reason) (cs ds : list (frame * pending)) (m : Memory.mem) (fuel : Z).
Let md := ge_module ge.
Let left_at pt := mkConfig (mkFrame f e ls why pt) cs m fuel.
Let right_at pt := mkConfig (mkFrame f v ls why pt) ds m fuel.
Let R := move md f v cs ds.

Lemma returns pt o : stack md cs ds ->
  together R (return_step (left_at pt) o) (return_step (right_at pt) o).
Proof.
  unfold R, left_at, right_at, return_step. cbn [c_frame c_mem fr_locals c_callers c_fuel].
  intros Stack. destruct (invalidate_locals ls m); [|constructor].
  destruct Stack as [|g u w ls' why' pt' pd cs' ds' D M A C Ready St]; [constructor|].
  cbn [fr_env fr_fn fr_locals fr_at fr_doomed].
  assert (Resume : forall out,
    together (move md f v ((mkFrame g u ls' why' pt',pd)::cs') ((mkFrame g w ls' why' pt',pd)::ds'))
      (or_stuck "return" (let* z := returned_env (pd_res pd) out u in
        Some (Next (mkConfig (mkFrame g z ls' why' pt') cs' m0 fuel))))
      (or_stuck "return" (let* z := returned_env (pd_res pd) out w in
        Some (Next (mkConfig (mkFrame g z ls' why' pt') ds' m0 fuel))))).
  { intros out. pose proof (results (pd_res pd) out _ _ _ A) as H.
    destruct (returned_env _ _ u), (returned_env _ _ w); try contradiction; constructor.
    eapply pop_move; eauto. }
  destruct o; cbn [fr_env fr_fn fr_locals fr_at fr_doomed];
    repeat first [apply Resume | solve [constructor] |
      match goal with |- context [match ?x with _ => _ end] => destruct x end].
Qed.

Lemma jumps l j D : stack md cs ds -> agree D e v -> covered f D ->
  agree (fun n => In n (jump_uses j)) e v ->
  (forall t, In t (Validate.jump_targets j) -> ready f D (Enter (edge_label t) (Some l))) ->
  together R (jump_step ge (left_at (Exec l [] j)) l j) (jump_step ge (right_at (Exec l [] j)) l j).
Proof.
  intros St A C U Targets. set (pt := Exec l [] j).
  assert (Edge : forall t, In t (Validate.jump_targets j) ->
    together R (edge_step (left_at pt) l t) (edge_step (right_at pt) l t)).
  { intros t I. specialize (Targets t I). unfold edge_step, left_at, right_at, R, continue_at, with_point.
    cbn. destruct t, why; constructor; eapply local_move; eauto. }
  unfold jump_step. cbn [left_at right_at c_frame fr_env fr_doomed fr_fn c_mem].
  pose proof (fun o => returns pt o St) as Return.
  destruct j; cbn [jump_uses] in U; destruct why; try solve [constructor | apply Return | apply Edge; simpl; auto].
  all: try match goal with |- context [fn_ret f] => destruct (fn_ret f); try solve [constructor] end.
  all: try rewrite (values ge _ _ _ U _ (or_introl eq_refl)).
  all: try rewrite (vector ge _ _ _ U).
  all: repeat first [solve [constructor | cbn [or_stuck]; apply Return | cbn [or_stuck]; apply Edge; simpl; auto] |
    match goal with |- context [match ?x with _ => _ end] => destruct x end].
Qed.

(** A failed lookahead check can still bind a pointer and leave the
    frame [[doomed]]. Both runs bind the same pointer in that case. *)
Lemma execute l i rest j D :
  let pt := Exec l (i :: rest) j in
  valid_inst md (temp_defs f) i = true -> In (IFunc f) md -> stack md cs ds ->
  agree D e v -> agree (fun n => In n (inst_uses i)) e v ->
  (forall d args, i = Let d P VaArgs args -> lookup va_snapshot e = lookup va_snapshot v) ->
  covered f (after D i) -> ready f (after D i) (Exec l rest j) ->
  together R (step ge (left_at pt)) (step ge (right_at pt)).
Proof.
  intros pt Valid M St A U Va C NextReady.
  pose proof (instruction ge _ _ _ _ ls why pt m _ _ Valid A U Va) as H.
  unfold step. cbn [left_at right_at c_frame fr_at c_mem fr_doomed].
  unfold pt in *. destruct (match why with Some w => if ahead_transparent i then None else Some w | None => None end);
    [constructor|].
  destruct (inst_step ge (mkFrame f e _ _ _) m i) as [x|] eqn:X,
           (inst_step ge (mkFrame f v _ _ _) m i) as [y|] eqn:Y; try contradiction; [|constructor].
  cbn [both] in H. destruct H as [u w loc mem' Ag|o|g xs pd|g|q k h K].
  - assert (Same : forall z env0, doomed_result ge (mkFrame f z ls why (Exec l (i::rest) j)) m i
          (IContinue env0 loc mem') = Some (IContinue env0 loc mem',why)).
    { intros. destruct i; try reflexivity. destruct k; try reflexivity. destruct o; try reflexivity.
      destruct args as [|? [|? ?]]; reflexivity. }
    rewrite !Same. constructor. eapply local_move; eauto.
  - unfold doomed_result. cbn [fr_env fr_doomed fr_locals].
    destruct i; try destruct k; try (destruct o0); try solve [destruct o; try constructor;
      destruct why; try constructor; destruct why0; constructor].
    destruct args as [|arg0 [|y args]]; destruct o; try constructor;
      try solve [destruct why; try constructor; destruct why0; constructor].
    destruct why0; try constructor. cbn [inst_uses] in U.
    rewrite (values ge _ _ _ U arg0 (or_introl eq_refl)). destruct (value_x _ _ _ _); constructor.
    eapply local_move; [exact NextReady|exact C|now apply bind_one].
  - destruct (inst_step_call_pending _ _ _ _ _ _ _ X) as [(cl & args & ->)|(cl & args & ->)];
      cbn [doomed_result fst snd inst_next or_stuck fr_env fr_locals fr_fn fr_doomed
           left_at right_at c_frame c_callers c_mem c_fuel];
      destruct (call_frame g xs) eqn:Frame; constructor.
    all: eapply push_move; [exact (proj1 (inst_step_call_shape _ _ _ _ _ _ _ X))|exact Frame|].
    all: eapply suspended with (D:=D); eauto; unfold after in *; rewrite ?call_defs, ?raw_call_defs in *; auto.
  - destruct i; try constructor. destruct k; try constructor. destruct o; try constructor.
    destruct args as [|? [|? ?]]; constructor.
  - assert (Same : forall z kont, doomed_result ge (mkFrame f z ls why (Exec l (i::rest) j)) m i
          (IFresh q kont) = Some (IFresh q kont,why)).
    { intros. destruct i; try reflexivity. destruct k0; try reflexivity. destruct o; try reflexivity.
      destruct args as [|? [|? ?]]; reflexivity. }
    rewrite !Same. constructor. intros base. specialize (K base). cbn [inst_next fst snd or_stuck].
    destruct (k base) as [[u loc] mem1], (h base) as [[w loc'] mem2].
    destruct K as [Ag [-> ->]]. eapply local_move; eauto.
Qed.

Lemma evaluate D pt : valid md = Some true -> In (IFunc f) md -> stack md cs ds ->
  agree D e v -> covered f D -> ready f D pt ->
  together R (step ge (left_at pt)) (step ge (right_at pt)).
Proof.
  intros V M St A C Ready.
  assert (U : agree (fun n => In n (next_uses pt)) e v).
  { intros n I. apply A. exact (operands _ _ _ _ V M Ready n I). }
  destruct Ready as [xs b bs B Va Params|l from Reach S Inp|b k ins B Reach K Bound S].
  - assert (Start : ready f (extend D [va_snapshot]) (Enter (b_label b) None)).
    { eapply at_start; [exact V|exact M|exact B| |]; unfold extend; simpl; auto. }
    assert (Cov : covered f (extend D [va_snapshot])).
    { intros n [N|[<-|[]]]; auto. unfold function_temps, body_params. rewrite Va, !map_app.
      apply in_or_app. left. apply in_or_app. right. simpl. auto. }
    cbn [step left_at right_at c_frame fr_at fr_env fr_fn fr_doomed fr_locals c_mem c_callers c_fuel].
    destruct xs; [constructor; eapply local_move; [exact Start|exact Cov|now apply bind_one]|].
    destruct (negb _); constructor. intros base. eapply local_move; [exact Start|exact Cov|now apply bind_one].
  - cbn [step left_at right_at c_frame fr_at fr_env fr_fn fr_doomed fr_locals c_mem c_callers c_fuel].
    destruct (fuel =? 0); [constructor|]. destruct (find_block l (fn_blocks f)) as [b|] eqn:B; [|constructor].
    pose proof (phis ge _ _ _ _ _ A (Inp b eq_refl)) as H.
    destruct (phis_env _ _ _ e), (phis_env _ _ _ v); try contradiction; constructor.
    destruct (find_block_in _ _ _ B) as [I L]. subst l.
    eapply local_move; [| |exact H].
    + eapply exec_ready with (k:=0%nat); eauto; [lia|].
      exact (advance _ _ _ (-1) _ _ V M B S (or_introl (conj eq_refl eq_refl))).
    + intros n [N|N]; auto. apply in_map_iff in N as ([x c ps] & <- & Ph).
      apply in_map_iff. exists (x,c). split; auto. unfold function_temps. apply in_or_app. right.
      apply in_flat_map. exists b. split; auto. apply in_or_app. left.
      apply in_map_iff. exists (Phi x c ps). auto.
  - destruct ins as [|i rest].
    + apply jumps with (D:=D); auto. intros t T.
      rewrite (skipn_nil_length _ _ _ K Bound) in S. eapply cross; eauto using target_succ.
    + destruct (skipn_cons _ _ _ _ _ K) as (Nth & Skip & Bound').
      pose proof (proj1 (find_block_in _ _ _ B)) as I.
      pose proof (nth_error_In _ _ Nth) as Inst.
      eapply execute with (D:=D); eauto.
      * destruct (facts _ _ V M) as (a & bs & _ & _ & _ & _ & Blocks).
        apply forallb_forall with (x:=b) in Blocks; auto. unfold valid_block in Blocks.
        repeat rewrite andb_true_iff in Blocks. destruct Blocks as [[[_ H] _] _]. eapply forallb_forall; eauto.
      * intros x args ->. apply A, (proj1 S). unfold variadic_func. apply orb_true_iff. right.
        apply existsb_exists. exists b. split; auto. apply existsb_exists. eauto.
      * intros n [N|N]; auto. apply in_map_iff in N as (p & <- & P).
        apply in_map. unfold function_temps. apply in_or_app. right. apply in_flat_map.
        exists b. split; auto. apply in_or_app. right. apply in_flat_map. eauto.
      * eapply exec_ready with (k:=Datatypes.S k); eauto. rewrite Nat2Z.inj_succ, <- Z.add_1_r.
        apply (advance _ _ _ _ _ _ V M B S). right. eauto.
Qed.

End Eval.

(** ## Reading the store after a step

    A name can occur several times in the list of definitions. When
    the step writes that name, [writes] constrains every occurrence. Otherwise
    the two ghost cells for that name keep their contents. *)

Local Abbreviation gv f st := (view (ghost_placement f) st).

Lemma view_read pm st n x : In n (map fst (pm_temps pm)) ->
  (forall k, In (n,k) (pm_temps pm) -> read_temp pm st n k = x) ->
  lookup n (view pm st) = x.
Proof.
  unfold view. generalize (pm_temps pm). intros ts. induction ts as [|[a k] ts IH]; [contradiction|].
  cbn [map flat_map fst snd In]. intros N H. destruct (name_eqb n a) eqn:E.
  - apply name_eqb_true in E. subst a. rewrite (H k (or_introl eq_refl)).
    destruct x; [simpl; now rewrite name_eqb_refl|].
    clear N IH. induction ts as [|[a c] ts IH]; auto. cbn [flat_map fst snd].
    destruct (name_eqb n a) eqn:E.
    + apply name_eqb_true in E. subst a. rewrite (H c (or_intror (or_introl eq_refl))).
      apply IH. simpl in *. intuition.
    + destruct (read_temp pm st a c); simpl; try rewrite E; apply IH; simpl in *; intuition.
  - destruct (read_temp pm st a k); simpl; try rewrite E; apply IH; auto;
      apply name_eqb_false in E; intuition congruence.
Qed.

Lemma view_kept f st st' n : (forall bit, st' (HGhost n bit) = st (HGhost n bit)) ->
  lookup n (gv f st') = lookup n (gv f st).
Proof.
  intros H. unfold view. generalize (pm_temps (ghost_placement f)). intros ts.
  induction ts as [|[a k] ts IH]; auto. cbn [flat_map fst snd].
  destruct (name_eqb n a) eqn:E.
  - apply name_eqb_true in E. subst a.
    assert (Same : read_temp (ghost_placement f) st' n k = read_temp (ghost_placement f) st n k)
      by (destruct k; simpl; now rewrite !H).
    rewrite Same. destruct (read_temp _ st n k); cbn [app lookup]; [now rewrite name_eqb_refl|exact IH].
  - destruct (read_temp _ st' _ _), (read_temp _ st _ _); cbn [app lookup]; rewrite ?E; exact IH.
Qed.

Lemma view_same f st st' : (forall h, st' h = st h) -> gv f st' = gv f st.
Proof.
  intros H. unfold view. apply flat_map_ext. intros [n k]. destruct k; simpl; now rewrite !H.
Qed.

Lemma answer_dec (x y : option word) : {x = y} + {x <> y}.
Proof.
  assert (Names : forall a b : name, {a = b} + {a <> b}).
  { intros a b. destruct (name_eqb a b) eqn:E; [left; now apply name_eqb_true|right; now apply name_eqb_false]. }
  repeat first [apply Names | apply Z.eq_dec | decide equality].
Qed.

Lemma written f D defs e v st st' : covered f D -> agree D e v ->
  writes (ghost_placement f) defs (gv f st) v st st' -> agree D e (gv f st').
Proof.
  intros C A [W Keep] n N. rewrite (A n N). symmetry.
  destruct (Validate.mem n defs) eqn:Def.
  { apply mem_in in Def. apply view_read; [auto|]. intros k I. apply W; auto. }
  destruct (answer_dec (lookup n v) (lookup n (gv f st))) as [Eq|Diff].
  - assert (~ In n defs) by (rewrite <- mem_in; congruence).
    rewrite Eq. apply view_kept. intros bit. apply Keep. intros a k _ Changed [E|[_ E]];
      simpl in E; injection E as -> _; tauto.
  - apply view_read; [auto|]. intros k I. apply W; auto.
Qed.

Lemma param_bound (ps : list (class * name)) (xs : list word) (e : env) n :
  (length ps <= length xs)%nat -> (In n (map snd ps) \/ lookup n e <> None) ->
  lookup n (fold_left (fun acc px => put (snd (fst px)) (snd px) acc) (combine ps xs) e) <> None.
Proof.
  revert xs e. induction ps as [|p ps IH]; intros xs e L H; [destruct H as [[]|H]; auto|].
  destruct xs; simpl in L; [lia|]. cbn [combine fold_left fst snd]. apply IH; [lia|].
  rewrite lookup_put_name. destruct (name_eqb n (snd p)) eqn:E; [right; discriminate|].
  apply name_eqb_false in E. simpl in H. intuition.
Qed.

Inductive invariant (md : module) : config -> lconfig -> Prop :=
| linked f e st ls why pt cs ds m fuel D :
    In (IFunc f) md -> stack md cs (callers_of ghost_layout ds) ->
    ready f D pt -> covered f D -> agree D e (gv f st) ->
    invariant md (mkConfig (mkFrame f e ls why pt) cs m fuel)
                 (mkLConfig (mkLFrame f st ls why pt) ds m fuel).

Lemma initial md f xs fr st cs ds m fuel : valid md = Some true -> In (IFunc f) md ->
  call_frame f xs = Some fr -> loaded (ghost_placement f) (fr_env fr) st ->
  stack md cs (callers_of ghost_layout ds) ->
  invariant md (mkConfig fr cs m fuel) (mkLConfig (placed fr st) ds m fuel).
Proof.
  intros V M Frame. unfold call_frame in Frame. destruct (Nat.ltb _ _) eqn:L; [discriminate|].
  apply Nat.ltb_ge in L. destruct (fn_blocks f) as [|b bs] eqn:B; [discriminate|].
  injection Frame as <-. intros Load St. set (D := fun n => In n (map snd (fn_params f))).
  assert (Cov : covered f D).
  { intros n N. unfold function_temps, body_params. rewrite map_app, map_map. apply in_or_app. left.
    destruct (variadic_func f); [rewrite map_app; apply in_or_app; left|]; exact N. }
  eapply linked with (D:=D); auto; cbn [fr_fn fr_at fr_env].
  - destruct (variadic_func f) eqn:Va; [eapply snapshot_ready|eapply at_start];
      eauto; unfold D; intros; try congruence; apply in_map; auto.
  - intros n N. pose proof (param_bound (fn_params f) (firstn (length (fn_params f)) xs) [] n) as H.
    specialize (H ltac:(rewrite length_firstn; lia) (or_introl N)).
    cbn [fr_env] in Load. symmetry. apply view_read; auto. intros k I.
    destruct (lookup n (fold_left _ _ _)) eqn:E; [eapply Load; eauto|contradiction].
Qed.

(** ## Following a located run

    The ghost layout loses no cells, even at a poll or a call.
    We can therefore use the same view before each step and at the
    point where the run stops. *)

Lemma before f pt st st' : loses (lost_before ghost_layout f pt) st st' -> gv f st' = gv f st.
Proof. destruct pt as [| |l [|i rest] j]; intros H; apply view_same, loses_nothing; exact H. Qed.

Lemma local_write f pt st s1 s2 s3 D e v : covered f D -> agree D e v ->
  loses (lost_during ghost_layout f pt) st s1 ->
  writes (ghost_placement f) (point_defs f pt) (gv f st) v s1 s2 ->
  loses (lost_after ghost_layout f pt) s2 s3 -> agree D e (gv f s3).
Proof.
  intros C A L W H.
  assert (E : gv f s1 = gv f st) by
    (destruct pt as [| |l [|i rest] j]; apply view_same, loses_nothing; exact L).
  assert (F : gv f s3 = gv f s2).
  { apply view_same, loses_nothing. destruct pt as [|l [p|]|]; try exact H.
    unfold lost_after in H. destruct (polls_into _ _ _); exact H. }
  rewrite F. rewrite <- E in W. eapply written; eauto.
Qed.

Lemma follow ge c d d' R : together R (step ge c) (step ge d) -> c_mem c = c_mem d ->
  step_rel ge d d' -> exists c', step_rel ge c c' /\ R c' d'.
Proof.
  intros H Mem Step. destruct Step as [d d' E|d q k base E Fresh].
  - rewrite E in H. inversion H; subst. eauto using step_next.
  - rewrite E in H. inversion H; subst. rewrite <- Mem in Fresh. eauto using step_fresh.
Qed.

Lemma simulate ge c l l' : valid (ge_module ge) = Some true ->
  invariant (ge_module ge) c l -> lstep ge ghost_layout l l' ->
  exists c', step_rel ge c c' /\ invariant (ge_module ge) c' l'.
Proof.
  intros V Inv Step. destruct Step as
    [lf ds m fuel s0 d s1 s2 s3 f pm L S Callers During W After
    |lf ds m fuel s0 d saved pd st f L S Callers Load
    |lf caller pd ds m fuel d s1 s2 pm S Callers L W];
    inversion Inv as [g e s ls why pt cs ds0 m0 fuel0 D M Stack Ready Cov A]; subst;
    cbn [config_of frame_of with_store lc_frame lc_callers lc_mem lc_fuel lf_fn lf_at lf_store
         lf_doomed lf_locals lo_place ghost_layout] in *.
  all: try unfold pm in *; try unfold f in *.
  1,2: rewrite <- (before g pt s s0 L) in A.
  all: pose proof (evaluate ge _ _ _ ls why _ _ m fuel _ _ V M Stack A Cov Ready) as Eval;
    destruct (follow _ _ _ _ _ Eval eq_refl S) as (c' & IR & Move);
    exists c'; split; [exact IR|].
  3: destruct caller as [fn store0 locals doom point0].
  all: inversion Move; subst; cbn [c_callers c_frame c_mem c_fuel fr_env] in *;
    try solve [apply (f_equal (@length _)) in Callers; simpl in Callers; lia |
      apply (f_equal (@length _)) in H; simpl in H;
      try (apply (f_equal (@length _)) in Callers; simpl in Callers); lia].
  - eapply linked; eauto using local_write.
  - injection Callers as <- <-. eapply initial; eauto.
    rewrite (proj1 (call_frame_entry _ _ _ H0)) in Load. exact Load.
  - eapply linked; eauto.
    change (writes (ghost_placement fn) (result_names (pd_res pd)) (gv fn store0) v' s1 s2) in W.
    rewrite <- (view_same fn store0 s1 (loses_nothing _ _ L)) in W. eapply written; eauto.
Qed.

Lemma callers_match md cs ds : stack md cs (callers_of ghost_layout ds) ->
  Forall2 (fun fp lp => same_frame (fst fp) (fst lp) /\ snd fp = snd lp) cs ds.
Proof.
  revert cs. induction ds as [|[[f st ls why pt] pd] ds IH]; intros cs St;
    inversion St; subst; constructor; [repeat split|eauto].
Qed.

Lemma observe ge c l : valid (ge_module ge) = Some true -> invariant (ge_module ge) c l ->
  matches ghost_layout c l /\ forall o, lfinal ge ghost_layout l o -> final ge c o.
Proof.
  intros V [f e st ls why pt cs ds m fuel D M Stack Ready C A]. split.
  - split; [repeat split|]. split; [eapply callers_match; eauto|].
    split; [reflexivity|]. split; [reflexivity|]. cbn. intros s0 n L U.
    rewrite <- (before f pt st s0 L) in A. symmetry. apply A. exact (operands _ _ _ _ V M Ready n U).
  - intros o (s0 & L & Final). cbn in L. rewrite <- (before f pt st s0 L) in A.
    pose proof (evaluate ge _ _ _ ls why _ _ m fuel _ _ V M Stack A C Ready) as Eval.
    unfold final in *. match type of Eval with together _ _ ?r => change (r = Done o) in Final end.
    rewrite Final in Eval. inversion Eval. reflexivity.
Qed.

Lemma run ge l l' : valid (ge_module ge) = Some true -> lreachable ge ghost_layout l l' ->
  forall c, invariant (ge_module ge) c l -> exists c', reachable ge c c' /\ invariant (ge_module ge) c' l'.
Proof.
  intros V Reach. induction Reach as [x y Step|x|x y z _ IH _ JH]; intros c Inv.
  - destruct (simulate _ _ _ _ V Inv Step) as (d & S & I). exists d. split; [now apply rt_step|exact I].
  - exists c. split; [apply rt_refl|exact Inv].
  - destruct (IH _ Inv) as (d & S & I). destruct (JH _ I) as (d' & T & I').
    exists d'. split; [eapply rt_trans; eauto|exact I'].
Qed.

(** Every located run from a loaded ghost store has a matching IR
    run, regardless of the initial contents of the other homes. *)
Theorem ghost_sound : ghost_statement.
Proof.
  intros md V ge f xs m fuel c l <- M (fr & st & Frame & Load & -> & ->) l' Reach.
  destruct (run _ _ _ V Reach _ (initial _ _ _ _ _ [] [] m fuel V M Frame Load (empty_stack _)))
    as (c' & Steps & Inv).
  exists c'. split; [exact Steps|exact (observe _ _ _ V Inv)].
Qed.

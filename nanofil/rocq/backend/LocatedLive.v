(** Two names can share a register when the program finishes reading
    one before it writes the other. We prove that the located program
    follows the IR whenever the layout protects the live names at each
    step. The [[validator]] tells us which names already have definitions.
    We compare only those [[temporary|temporaries]] that are also live. *)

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
    unfold indirect_free, free_return, after. rewrite raw_call_defs.
    repeat first [exact I | solve [constructor] | match goal with
      | |- context [match returned_env _ ?o e with _ => _ end] =>
          pose proof (results r o _ _ _ A) as R;
          destruct (returned_env r o e), (returned_env r o v); [now constructor|contradiction|contradiction|exact I]
      | |- context [match ?x with _ => _ end] => destruct x end].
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

(** A route follows one instruction, one jump or one block entry.
    For a call it connects the call site directly to the point where
    the caller resumes. The last argument lists the results. *)
Inductive route (f : func) : point -> point -> list name -> Prop :=
| snap xs l : route f (Snapshot xs l) (Enter l None) [va_snapshot]
| header l from b : find_block l (fn_blocks f) = Some b ->
    route f (Enter l from) (Exec l (b_insts b) (b_jump b)) (map phi_name (b_phis b))
| instr l i rest j : route f (Exec l (i::rest) j) (Exec l rest j) (map fst (inst_temp_defs i))
| branch l j t : In t (Validate.jump_targets j) ->
    route f (Exec l [] j) (Enter (edge_label t) (Some l)) [].

Definition spares pm n lost := forall k, In (n,k) (pm_temps pm) ->
  forall h, occupies pm n k h -> ~ lost h.

(** A shared [[capability]] slot is safe when both pointers carry
    the same capability. The addresses need not agree. We ask about
    environments reached by the IR alone, so the proof can use the
    history of a parameter and the flights that copy its capability. *)
Definition seen md f pt e := exists ge g xs fr m fuel c,
  ge_module ge = md /\ In (IFunc g) md /\ call_frame g xs = Some fr /\
  reachable ge (mkConfig fr [] m fuel) c /\ fr_fn (c_frame c) = f /\
  fr_at (c_frame c) = pt /\ fr_env (c_frame c) = e.

Definition compatible pm n d e := forall k j h,
  In (n,k) (pm_temps pm) -> In (d,j) (pm_temps pm) ->
  occupies pm n k h -> occupies pm d j h ->
  h = pm_lower pm n /\ h = pm_lower pm d /\ j = P /\
  (forall k', In (n,k') (pm_temps pm) -> k' = P) /\
  exists a b c, lookup n e = Some (WPtr (mkPtr a c)) /\ lookup d e = Some (WPtr (mkPtr b c)).

Definition liveness := func -> point -> name -> Prop.

(** The layout must protect reads before execution, old values across
    execution and all live results across a poll. Only a call that
    suspends its caller needs the extra protection on return. *)
Record live_layout (md : module) (lo : layout) (live : liveness) : Prop := {
  inventory : forall f, In (IFunc f) md -> pm_temps (lo_place lo f) = function_temps f;
  reads : forall f D pt, In (IFunc f) md -> ready f D pt ->
    (forall n, In n (next_uses pt) -> live f pt n) /\
    match pt with
    | Enter l from => forall b, find_block l (fn_blocks f) = Some b -> incoming b from (live f pt)
    | Exec _ (Let _ P VaArgs _ :: _) _ => live f pt va_snapshot
    | _ => True end;
  early : forall f D pt n, In (IFunc f) md -> ready f D pt -> live f pt n ->
    spares (lo_place lo f) n (lost_before lo f pt);
  poll : forall f D pt dst ds n, In (IFunc f) md -> ready f D pt -> route f pt dst ds ->
    live f dst n -> spares (lo_place lo f) n (lost_after lo f pt);
  across : forall f D pt dst ds n, In (IFunc f) md -> ready f D pt -> route f pt dst ds ->
    live f dst n -> ~ In n ds -> live f pt n /\
    spares (lo_place lo f) n (lost_during lo f pt) /\
    (forall d e, In d ds -> seen md f dst e -> compatible (lo_place lo f) n d e);
  resume : forall f D l i rest j n, In (IFunc f) md -> ready f D (Exec l (i::rest) j) ->
    (match i with Call _ _ _ | RawCall _ _ _ => True | _ => False end) ->
    live f (Exec l rest j) n -> ~ In n (map fst (inst_temp_defs i)) ->
    spares (lo_place lo f) n (lo_return lo f)
}.

Definition changes ds (v w : env) := forall n, ~ In n ds -> lookup n w = lookup n v.

Section Simulation.
Context (live : liveness).
Definition kept f pt (D : name -> Prop) n := D n /\ live f pt n.

Definition survives f pt D ds := extend (kept f pt D) ds.

Inductive call_site (f : func) (D : name -> Prop) : point -> point -> list name -> Prop :=
| site l i rest j : ready f D (Exec l (i::rest) j) ->
    (match i with Call _ _ _ | RawCall _ _ _ => True | _ => False end) ->
    call_site f D (Exec l (i::rest) j) (Exec l rest j) (map fst (inst_temp_defs i)).

Inductive stack (md : module) : list (frame * pending) -> list (frame * pending) -> Prop :=
| empty_stack : stack md [] []
| suspended f e v ls why pt pd cs ds D src :
    In (IFunc f) md -> agree (kept f src D) e v -> call_site f D src pt (result_names (pd_res pd)) ->
    covered f (extend D (result_names (pd_res pd))) ->
    ready f (extend D (result_names (pd_res pd))) pt -> stack md cs ds ->
    stack md ((mkFrame f e ls why pt,pd)::cs) ((mkFrame f v ls why pt,pd)::ds).

Inductive move (md : module) (f : func) (v : env) (src : point) :
    list (frame * pending) -> list (frame * pending) -> config -> config -> Prop :=
| local_move cs ds D e' v' ls why pt m fuel defs :
    route f src pt defs -> changes defs v v' ->
    ready f (extend D defs) pt -> covered f (extend D defs) -> agree (survives f src D defs) e' v' ->
    move md f v src cs ds (mkConfig (mkFrame f e' ls why pt) cs m fuel)
                       (mkConfig (mkFrame f v' ls why pt) ds m fuel)
| push_move cs ds g xs fr e ls why pt pd m fuel :
    In (IFunc g) md -> packet_frame g xs = Some fr ->
    stack md ((mkFrame f e ls why pt,pd)::cs) ((mkFrame f v ls why pt,pd)::ds) ->
    move md f v src cs ds (mkConfig fr ((mkFrame f e ls why pt,pd)::cs) m fuel)
                       (mkConfig fr ((mkFrame f v ls why pt,pd)::ds) m fuel)
| pop_move cs ds g e0 v0 ls why pt pd D e' v' m fuel origin :
    let defs := result_names (pd_res pd) in
    In (IFunc g) md -> stack md cs ds -> call_site g D origin pt defs -> changes defs v0 v' ->
    ready g (extend D defs) pt -> covered g (extend D defs) -> agree (survives g origin D defs) e' v' ->
    move md f v src ((mkFrame g e0 ls why pt,pd)::cs) ((mkFrame g v0 ls why pt,pd)::ds)
       (mkConfig (mkFrame g e' ls why pt) cs m fuel) (mkConfig (mkFrame g v' ls why pt) ds m fuel).

Inductive together (R : config -> config -> Prop) : step_result -> step_result -> Prop :=
| next_pair c d : R c d -> together R (Next c) (Next d)
| done_pair o : together R (Done o) (Done o)
| stuck_pair why : together R (Stuck why) (Stuck why)
| fresh_pair q k h : (forall base, R (k base) (h base)) -> together R (Fresh q k) (Fresh q h).

Section Eval.
Context (ge : genv) (f : func) (e v : env) (ls : list (name * option oid))
        (why : option reason) (cs ds : list (frame * pending)) (m : Memory.mem) (fuel : Z).
Let md := ge_module ge.
Let left_at pt := mkConfig (mkFrame f e ls why pt) cs m fuel.
Let right_at pt := mkConfig (mkFrame f v ls why pt) ds m fuel.
Let R pt := move md f v pt cs ds.

Lemma returns pt o : stack md cs ds ->
  together (R pt) (return_step (left_at pt) o) (return_step (right_at pt) o).
Proof.
  unfold R, left_at, right_at, return_step. cbn [c_frame c_mem fr_locals c_callers c_fuel].
  intros Stack. destruct (invalidate_locals ls m); [|constructor].
  destruct Stack as [|g u w ls' why' pt' pd cs' ds' D src M A Site C Ready St]; [constructor|].
  cbn [fr_env fr_fn fr_locals fr_at fr_doomed].
  assert (Resume : forall out,
    together (move md f v pt ((mkFrame g u ls' why' pt',pd)::cs') ((mkFrame g w ls' why' pt',pd)::ds'))
      (or_stuck "return" (let* z := returned_env (pd_res pd) out u in
        Some (Next (mkConfig (mkFrame g z ls' why' pt') cs' m0 fuel))))
      (or_stuck "return" (let* z := returned_env (pd_res pd) out w in
        Some (Next (mkConfig (mkFrame g z ls' why' pt') ds' m0 fuel))))).
  { intros out. pose proof (results (pd_res pd) out _ _ _ A) as H.
    destruct (returned_env _ _ u), (returned_env _ _ w) eqn:E; try contradiction; constructor.
    eapply pop_move with (D:=D) (origin:=src); eauto. intros n N. eapply returned_env_other; eauto. }
  destruct o; cbn [fr_env fr_fn fr_locals fr_at fr_doomed];
    repeat first [apply Resume | solve [constructor] |
      match goal with |- context [match ?x with _ => _ end] => destruct x end].
Qed.

Lemma jumps l j D : stack md cs ds -> agree (kept f (Exec l [] j) D) e v -> covered f D ->
  agree (fun n => In n (jump_uses j)) e v ->
  (forall t, In t (Validate.jump_targets j) -> ready f (extend D []) (Enter (edge_label t) (Some l))) ->
  together (R (Exec l [] j)) (jump_step ge (left_at (Exec l [] j)) l j) (jump_step ge (right_at (Exec l [] j)) l j).
Proof.
  intros St A C U Targets. set (pt := Exec l [] j).
  assert (Edge : forall t, In t (Validate.jump_targets j) ->
    together (R pt) (edge_step (left_at pt) l t) (edge_step (right_at pt) l t)).
  { intros t I. specialize (Targets t I). unfold edge_step, left_at, right_at, R, continue_at, with_point.
    pose proof (branch f l j t I) as Path.
    assert (Cov : covered f (extend D [])) by (intros n [N|[]]; auto).
    assert (Ag : agree (survives f pt D []) e v) by (intros n [N|[]]; auto).
    cbn. destruct t, why; constructor.
    all: eapply local_move with (D:=D) (defs:=[]); eauto; intros n N; reflexivity. }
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
  ready f D pt -> agree (kept f pt D) e v -> agree (fun n => In n (inst_uses i)) e v ->
  (forall d args, i = Let d P VaArgs args -> lookup va_snapshot e = lookup va_snapshot v) ->
  covered f (after D i) -> ready f (after D i) (Exec l rest j) ->
  together (R pt) (step ge (left_at pt)) (step ge (right_at pt)).
Proof.
  intros pt Valid M St Ready A U Va C NextReady.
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
    rewrite !Same. constructor. eapply local_move with (D:=D); [apply instr| |exact NextReady|exact C|exact Ag].
    intros n N. exact (inst_step_env _ _ _ _ _ _ _ Y n N).
  - unfold doomed_result. cbn [fr_env fr_doomed fr_locals].
    destruct i; try destruct k; try (destruct o0); try solve [destruct o; try constructor;
      destruct why; try constructor; destruct why0; constructor].
    destruct args as [|arg0 [|y args]]; destruct o; try constructor;
      try solve [destruct why; try constructor; destruct why0; constructor].
    destruct why0; try constructor. cbn [inst_uses] in U.
    rewrite (values ge _ _ _ U arg0 (or_introl eq_refl)). destruct (value_x _ _ _ _); constructor.
    eapply local_move with (D:=D); [apply instr| |exact NextReady|exact C|now apply bind_one].
    intros n N. apply (lookup_put_not _ _ _ _ [] _ N).
  - destruct (inst_step_call_pending _ _ _ _ _ _ _ X) as [(cl & args & ->)|(cl & args & ->)];
      cbn [doomed_result fst snd inst_next or_stuck fr_env fr_locals fr_fn fr_doomed
           left_at right_at c_frame c_callers c_mem c_fuel];
      destruct (packet_frame g xs) eqn:Frame; constructor.
    all: eapply push_move; [exact (proj1 (inst_step_call_shape _ _ _ _ _ _ _ X))|exact Frame|].
    all: eapply suspended with (D:=D); [exact M|exact A| | | |exact St];
      unfold after in *; rewrite ?call_defs, ?raw_call_defs in *; auto.
    + rewrite <- (call_defs _ cl args). constructor; auto.
    + rewrite <- (raw_call_defs _ cl args). constructor; auto.
  - destruct i; try constructor. destruct k; try constructor. destruct o; try constructor.
    destruct args as [|? [|? ?]]; constructor.
  - assert (Same : forall z kont, doomed_result ge (mkFrame f z ls why (Exec l (i::rest) j)) m i
          (IFresh q kont) = Some (IFresh q kont,why)).
    { intros. destruct i; try reflexivity. destruct k0; try reflexivity. destruct o; try reflexivity.
      destruct args as [|? [|? ?]]; reflexivity. }
    rewrite !Same. constructor. intros base. specialize (K base). cbn [inst_next fst snd or_stuck].
    pose proof (inst_step_fresh_env _ _ _ _ _ _ Y base) as E.
    destruct (k base) as [[u loc] mem1], (h base) as [[w loc'] mem2].
    destruct K as [Ag [-> ->]]. eapply local_move with (D:=D); [apply instr| |exact NextReady|exact C|exact Ag].
    exact E.
Qed.

Lemma evaluate lo D pt : live_layout md lo live -> valid md = Some true -> In (IFunc f) md -> stack md cs ds ->
  agree (kept f pt D) e v -> covered f D -> ready f D pt ->
  together (R pt) (step ge (left_at pt)) (step ge (right_at pt)).
Proof.
  intros Layout V M St A C Ready.
  destruct (reads _ _ _ Layout _ _ _ M Ready) as [Uses Extra].
  assert (U : agree (fun n => In n (next_uses pt)) e v).
  { intros n I. apply A. split; [exact (operands _ _ _ _ V M Ready n I)|auto]. }
  pose proof Ready as Source.
  destruct Ready as [xs b bs B Va Params|l from Reach S Inp|b k ins B Reach K Bound S].
  - assert (Start : ready f (extend D [va_snapshot]) (Enter (b_label b) None)).
    { eapply at_start; [exact V|exact M|exact B| |]; unfold extend; simpl; auto. }
    assert (Cov : covered f (extend D [va_snapshot])).
    { intros n [N|[<-|[]]]; auto. unfold function_temps, body_params. rewrite Va, !map_app.
      apply in_or_app. left. apply in_or_app. right. simpl. auto. }
    cbn [step left_at right_at c_frame fr_at fr_env fr_fn fr_doomed fr_locals c_mem c_callers c_fuel].
    destruct xs; [constructor|destruct (negb _); constructor; intros base].
    all: eapply local_move with (D:=D); [apply snap| |exact Start|exact Cov|now apply bind_one];
      intros n N; apply (lookup_put_not _ _ _ _ [] _ N).
  - cbn [step left_at right_at c_frame fr_at fr_env fr_fn fr_doomed fr_locals c_mem c_callers c_fuel].
    destruct (fuel =? 0); [constructor|]. destruct (find_block l (fn_blocks f)) as [b|] eqn:B; [|constructor].
    assert (Inputs : incoming b from (kept f (Enter l from) D)).
    { intros p d k ps n E Ph L. split; [eapply Inp|eapply Extra]; eauto. }
    pose proof (phis ge _ _ _ _ _ A Inputs) as H.
    destruct (phis_env _ _ _ e), (phis_env _ _ _ v) eqn:E; try contradiction; constructor.
    destruct (find_block_in _ _ _ B) as [I L]. subst l.
    eapply local_move with (D:=D); [eapply header; exact B| | | |exact H].
    + intros n N. eapply phis_env_other; eauto.
    + eapply exec_ready with (k:=0%nat); eauto; [lia|].
      exact (advance _ _ _ (-1) _ _ V M B S (or_introl (conj eq_refl eq_refl))).
    + intros n [N|N]; auto. apply in_map_iff in N as ([x c ps] & <- & Ph).
      apply in_map_iff. exists (x,c). split; auto. unfold function_temps. apply in_or_app. right.
      apply in_flat_map. exists b. split; auto. apply in_or_app. left.
      apply in_map_iff. exists (Phi x c ps). auto.
  - destruct ins as [|i rest].
    + apply jumps with (D:=D); auto. intros t T.
      rewrite (skipn_nil_length _ _ _ K Bound) in S. eapply cross; eauto using target_succ.
      destruct S as [Va Dom]. split; intros; left; eauto.
    + destruct (skipn_cons _ _ _ _ _ K) as (Nth & Skip & Bound').
      pose proof (proj1 (find_block_in _ _ _ B)) as I.
      pose proof (nth_error_In _ _ Nth) as Inst.
      eapply execute with (D:=D); eauto.
      * destruct (facts _ _ V M) as (a & bs & _ & _ & _ & _ & Blocks).
        apply forallb_forall with (x:=b) in Blocks; auto. unfold valid_block in Blocks.
        repeat rewrite andb_true_iff in Blocks. destruct Blocks as [[[_ H] _] _]. eapply forallb_forall; eauto.
      * intros x args ->. apply A. split; [apply (proj1 S)|exact Extra]. unfold variadic_func. apply orb_true_iff. right.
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
    the step writes that name, [writes] constrains every occurrence.
    For a live name that the step does not define, we show that each
    cell keeps its value, even if another pointer writes the cell. *)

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

Lemma view_kept pm st st' n :
  (forall k, In (n,k) (pm_temps pm) -> forall h, occupies pm n k h -> st' h = st h) ->
  lookup n (view pm st') = lookup n (view pm st).
Proof.
  unfold view. generalize (pm_temps pm). intros ts.
  induction ts as [|[a k] ts IH]; intros H; auto. cbn [flat_map fst snd].
  specialize (IH (fun j I => H j (or_intror I))).
  destruct (name_eqb n a) eqn:E.
  - apply name_eqb_true in E. subst a.
    specialize (H k (or_introl eq_refl)).
    assert (Same : read_temp pm st' n k = read_temp pm st n k).
    { destruct k; simpl; rewrite (H _ (or_introl eq_refl)); try reflexivity.
      now rewrite (H _ (or_intror (conj eq_refl eq_refl))). }
    rewrite Same. destruct (read_temp _ st n k); cbn [app lookup]; [now rewrite name_eqb_refl|exact IH].
  - destruct (read_temp _ st' _ _), (read_temp _ st _ _); cbn [app lookup]; rewrite ?E; exact IH.
Qed.

Lemma lower_read pm st n a c : read_temp pm st n P = Some (WPtr (mkPtr a c)) ->
  st (pm_lower pm n) = CCap c.
Proof.
  simpl. destruct (st (pm_home pm n)) as [[]| |], (st (pm_lower pm n)); congruence.
Qed.

Lemma cell_dec (x y : cell) : {x = y} + {x <> y}.
Proof.
  assert (Names : forall a b : name, {a = b} + {a <> b}).
  { intros a b. destruct (name_eqb a b) eqn:E; [left; now apply name_eqb_true|right; now apply name_eqb_false]. }
  repeat first [apply Names | apply Z.eq_dec | decide equality].
Qed.

Context (lo : layout).
Local Abbreviation homes f := (lo_place lo f).
Local Abbreviation gv f st := (view (homes f) st).

Lemma written md f src dst D E defs e v st s1 s2 lost :
  live_layout md lo live -> In (IFunc f) md -> ready f E src -> route f src dst defs ->
  seen md f dst e -> covered f (extend D defs) -> agree (survives f src D defs) e v ->
  changes defs (gv f st) v -> loses lost st s1 ->
  (forall n, live f dst n -> ~ In n defs -> spares (homes f) n lost) ->
  writes (homes f) defs (gv f st) v s1 s2 -> agree (kept f dst (extend D defs)) e (gv f s2).
Proof.
  intros Layout M Ready Path Seen C A Change Loss Safe [W Keep] n [N Live].
  assert (Listed : In n (map fst (pm_temps (homes f)))) by
    (rewrite (inventory _ _ _ Layout _ M); auto).
  destruct (Validate.mem n defs) eqn:Def.
  { apply mem_in in Def. rewrite (A n (or_intror Def)). symmetry. apply view_read; [auto|].
    intros k I. apply W; auto. }
  assert (Old : ~ In n defs) by (rewrite <- mem_in; congruence).
  destruct (across _ _ _ Layout _ _ _ _ _ _ M Ready Path Live Old) as [Prev [_ Alias]].
  assert (Value : lookup n e = lookup n (gv f st)).
  { rewrite <- (Change n Old). apply A. left. split; [destruct N; tauto|auto]. }
  rewrite Value. symmetry. apply view_kept. intros k I h Occ.
  destruct (cell_dec (s2 h) (st h)) as [Same|Diff]; auto. exfalso. apply Diff.
  rewrite <- (Loss _ (Safe n Live Old k I h Occ)). apply Keep. intros d j J Written Touch.
  assert (DefD : In d defs).
  { destruct Written as [DefD|DiffD]; auto. destruct (Validate.mem d defs) eqn:B.
    - now apply mem_in.
    - exfalso. apply DiffD, Change. rewrite <- mem_in. congruence. }
  destruct (Alias d e DefD Seen k j h I J Occ Touch) as (Hn & Hd & -> & Class & a & b & c & X & Y).
  apply Diff.
  assert (Read : lookup n (gv f st) = read_temp (homes f) st n P).
  { apply view_read; auto. intros k' K. now rewrite (Class k' K). }
  rewrite Value, Read in X. rewrite (A d (or_intror DefD)), <- (W d P J (or_introl DefD)) in Y.
  rewrite Hd, (lower_read _ _ _ _ _ Y), <- Hd, Hn. symmetry. eapply lower_read; eauto.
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
    In (IFunc f) md -> stack md cs (callers_of lo ds) ->
    ready f D pt -> covered f D -> agree (kept f pt D) e (gv f st) ->
    invariant md (mkConfig (mkFrame f e ls why pt) cs m fuel)
                 (mkLConfig (mkLFrame f st ls why pt) ds m fuel).

Lemma initial md f xs fr st cs ds m fuel : live_layout md lo live -> valid md = Some true -> In (IFunc f) md ->
  packet_frame f xs = Some fr -> loaded (homes f) (fr_env fr) st ->
  stack md cs (callers_of lo ds) ->
  invariant md (mkConfig fr cs m fuel) (mkLConfig (placed fr st) ds m fuel).
Proof.
  intros Layout V M Frame. destruct xs as [xs packet]. unfold packet_frame in Frame. destruct (Nat.ltb _ _) eqn:L; [discriminate|].
  apply Nat.ltb_ge in L. destruct (fn_blocks f) as [|b bs] eqn:B; [discriminate|].
  injection Frame as <-. intros Load St. set (D := fun n => In n (map snd (fn_params f))).
  assert (Cov : covered f D).
  { intros n N. unfold function_temps, body_params. rewrite map_app, map_map. apply in_or_app. left.
    destruct (variadic_func f); [rewrite map_app; apply in_or_app; left|]; exact N. }
  eapply linked with (D:=D); auto; cbn [fr_fn fr_at fr_env].
  - destruct (variadic_func f) eqn:Va; [eapply snapshot_ready|eapply at_start];
      eauto; unfold D; intros; try congruence; apply in_map; auto.
  - intros n [N _]. pose proof (param_bound (fn_params f) (firstn (length (fn_params f)) xs) [] n) as H.
    specialize (H ltac:(rewrite length_firstn; lia) (or_introl N)).
    cbn [fr_env] in Load. symmetry. apply view_read; [rewrite (inventory _ _ _ Layout _ M); auto|]. intros k I.
    destruct (lookup n (fold_left _ _ _)) eqn:E; [eapply Load; eauto|contradiction].
Qed.

(** ## Following a located run

    We account for losses in the order the machine can incur them.
    The operands survive until the read. A poll comes after the
    writes, so even a new phi result must survive it. *)

Lemma before md f pt D e st st' : live_layout md lo live -> In (IFunc f) md -> ready f D pt ->
  loses (lost_before lo f pt) st st' -> agree (kept f pt D) e (gv f st) -> agree (kept f pt D) e (gv f st').
Proof.
  intros Layout M Ready L A n N. rewrite (A n N). symmetry. apply view_kept.
  intros k I h O. apply L. exact (early _ _ _ Layout _ _ _ _ M Ready (proj2 N) k I h O).
Qed.

Lemma local_write md f src dst D E defs e v st s1 s2 s3 :
  live_layout md lo live -> In (IFunc f) md -> ready f E src -> route f src dst defs ->
  seen md f dst e -> covered f (extend D defs) -> agree (survives f src D defs) e v ->
  changes defs (gv f st) v -> loses (lost_during lo f src) st s1 ->
  writes (homes f) (point_defs f src) (gv f st) v s1 s2 ->
  loses (lost_after lo f src) s2 s3 -> agree (kept f dst (extend D defs)) e (gv f s3).
Proof.
  intros Layout M Ready Path Seen C A Change L W After n N.
  assert (Defs : point_defs f src = defs) by (destruct Path; simpl; try reflexivity; now rewrite H).
  rewrite Defs in W.
  assert (Safe : forall a, live f dst a -> ~ In a defs -> spares (homes f) a (lost_during lo f src)).
  { intros a Live Old. exact (proj1 (proj2 (across _ _ _ Layout _ _ _ _ _ _ M Ready Path Live Old))). }
  rewrite (written _ _ _ _ _ _ _ _ _ _ _ _ _ Layout M Ready Path Seen C A Change L Safe W n N).
  symmetry. apply view_kept. intros k I h O. apply After.
  exact (poll _ _ _ Layout _ _ _ _ _ _ M Ready Path (proj2 N) k I h O).
Qed.

Lemma return_write md f src dst D defs e v st s1 s2 :
  live_layout md lo live -> In (IFunc f) md -> call_site f D src dst defs ->
  seen md f dst e -> covered f (extend D defs) -> agree (survives f src D defs) e v ->
  changes defs (gv f st) v -> loses (lo_return lo f) st s1 ->
  writes (homes f) defs (gv f st) v s1 s2 -> agree (kept f dst (extend D defs)) e (gv f s2).
Proof.
  intros Layout M Site Seen C A Change L W. destruct Site as [l i rest j Ready Call].
  eapply written; [exact Layout|exact M|exact Ready|apply instr|exact Seen|exact C|exact A|exact Change|exact L| |exact W].
  intros n Live Old. eapply resume; eauto.
Qed.

Lemma follow ge c d d' R : together R (step ge c) (step ge d) -> c_mem c = c_mem d ->
  step_rel ge d d' -> exists c', step_rel ge c c' /\ R c' d'.
Proof.
  intros H Mem Step. destruct Step as [d d' E|d q k base E Fresh].
  - rewrite E in H. inversion H; subst. eauto using step_next.
  - rewrite E in H. inversion H; subst. rewrite <- Mem in Fresh. eauto using step_fresh.
Qed.

Lemma simulate ge c l l' : live_layout (ge_module ge) lo live -> valid (ge_module ge) = Some true ->
  (forall d, step_rel ge c d -> let fr := c_frame d in seen (ge_module ge) (fr_fn fr) (fr_at fr) (fr_env fr)) ->
  invariant (ge_module ge) c l -> lstep ge lo l l' ->
  exists c', step_rel ge c c' /\ invariant (ge_module ge) c' l'.
Proof.
  intros Layout V History Inv Step. destruct Step as
    [lf ds m fuel s0 d s1 s2 s3 f pm L S Callers During W After
    |lf ds m fuel s0 d saved pd st f L S Callers Load
    |lf caller pd ds m fuel d s1 s2 pm S Callers L W];
    inversion Inv as [g e s ls why pt cs ds0 m0 fuel0 D M Stack Ready Cov A]; subst;
    cbn [config_of frame_of with_store lc_frame lc_callers lc_mem lc_fuel lf_fn lf_at lf_store
         lf_doomed lf_locals] in *.
  all: try unfold pm in *; try unfold f in *.
  1,2: apply (before _ _ _ _ _ _ _ Layout M Ready L) in A.
  all: pose proof (evaluate ge _ _ _ ls why _ _ m fuel _ _ _ Layout V M Stack A Cov Ready) as Eval;
    destruct (follow _ _ _ _ _ Eval eq_refl S) as (c' & IR & Move);
    specialize (History _ IR);
    exists c'; split; [exact IR|].
  3: destruct caller as [fn store0 locals doom point0].
  all: inversion Move; subst; cbn [c_callers c_frame c_mem c_fuel fr_env fr_at fr_fn] in *;
    try solve [apply (f_equal (@length _)) in Callers; simpl in Callers; lia |
      apply (f_equal (@length _)) in H; simpl in H;
      try (apply (f_equal (@length _)) in Callers; simpl in Callers); lia].
  - eapply linked; eauto. eapply local_write with (src:=pt) (E:=D); eauto.
  - injection Callers as <- <-. eapply initial; eauto.
    rewrite (proj1 (call_frame_entry _ _ _ H0)) in Load. exact Load.
  - eapply linked; eauto. eapply return_write; eauto.
Qed.

Lemma callers_match md cs ds : stack md cs (callers_of lo ds) ->
  Forall2 (fun fp lp => same_frame (fst fp) (fst lp) /\ snd fp = snd lp) cs ds.
Proof.
  revert cs. induction ds as [|[[f st ls why pt] pd] ds IH]; intros cs St;
    inversion St; subst; constructor; [repeat split|eauto].
Qed.

Lemma observe ge c l : live_layout (ge_module ge) lo live -> valid (ge_module ge) = Some true ->
  invariant (ge_module ge) c l -> matches lo c l /\ forall o, lfinal ge lo l o -> final ge c o.
Proof.
  intros Layout V [f e st ls why pt cs ds m fuel D M Stack Ready C A]. split.
  - split; [repeat split|]. split; [eapply callers_match; eauto|].
    split; [reflexivity|]. split; [reflexivity|]. cbn. intros s0 n L U.
    symmetry. apply (before _ _ _ _ _ _ _ Layout M Ready L A). split.
    + exact (operands _ _ _ _ V M Ready n U).
    + exact (proj1 (reads _ _ _ Layout _ _ _ M Ready) n U).
  - intros o (s0 & L & Final). cbn in L. apply (before _ _ _ _ _ _ _ Layout M Ready L) in A.
    pose proof (evaluate ge _ _ _ ls why _ _ m fuel _ _ _ Layout V M Stack A C Ready) as Steps.
    unfold final in *. match type of Steps with together _ _ ?r => change (r = Done o) in Final end.
    rewrite Final in Steps. inversion Steps. reflexivity.
Qed.

Lemma run ge f xs fr m fuel l l' : live_layout (ge_module ge) lo live -> valid (ge_module ge) = Some true ->
  In (IFunc f) (ge_module ge) -> call_frame f xs = Some fr -> lreachable ge lo l l' ->
  let start := mkConfig fr [] m fuel in
  forall c, reachable ge start c -> invariant (ge_module ge) c l ->
    exists c', reachable ge start c' /\ invariant (ge_module ge) c' l'.
Proof.
  intros Layout V M Frame Reach start. induction Reach as [x y Step|x|x y z _ IH _ JH]; intros c Steps Inv.
  - assert (More : forall d, step_rel ge c d -> reachable ge start d) by
      (intros; eapply rt_trans; [exact Steps|now apply rt_step]).
    assert (History : forall d, step_rel ge c d -> let top := c_frame d in
      seen (ge_module ge) (fr_fn top) (fr_at top) (fr_env top)).
    { intros d S. exists ge, f, xs, fr, m, fuel, d. repeat split; auto. }
    destruct (simulate _ _ _ _ Layout V History Inv Step) as (d & S & I). exists d. auto.
  - exists c. auto.
  - destruct (IH _ Steps Inv) as (d & S & I). exact (JH d S I).
Qed.

End Simulation.

(** The allocator can choose any live sets that satisfy the local
    checks. Neither the initial store nor the losses have to preserve
    the values of dead names. *)
Theorem live_sound : forall md lo, valid md = Some true ->
  (exists live, live_layout md lo live) -> allocation_sound md lo.
Proof.
  intros md lo V [live Layout] ge f xs m fuel c l <- M (fr & st & Frame & Load & -> & ->) l' Reach.
  destruct (run live lo ge f xs fr m fuel _ _ Layout V M Frame Reach _ (rt_refl _ _ _)
    (initial live lo _ _ (xs,xs) _ _ [] [] m fuel Layout V M Frame Load (empty_stack _ _)))
    as (c' & Steps & Inv).
  exists c'. split; [exact Steps|exact (observe _ _ _ _ _ Layout V Inv)].
Qed.

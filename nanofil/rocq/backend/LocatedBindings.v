(** When an instruction reads a 32-bit integer, how do we know that
    the number fits? We follow each [[temporary]] from the point where
    it gets its value. We show that every path to the instruction
    supplies a value of the expected width. *)

From Stdlib Require Import List ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Machine Validate Cfg Dominance Sites Walk Evidence Steps Invariant Single.
From Backend Require Import Abi Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedSharedCaps.
From Backend Require Import LocatedMemory LocatedResult.
Import ListNotations.
Local Open Scope Z_scope.

Definition bindings f (e : env) := forall n k x, In (n,k) (function_temps f) ->
  lookup n e = Some x -> form k x.
Definition present (e : env) (D : name -> Prop) := forall n, D n -> lookup n e <> None.

Lemma inventory_in f p : In p (temp_defs f) -> In p (function_temps f).
Proof.
  unfold function_temps, body_params, temp_defs. destruct (variadic_func f); auto.
  rewrite map_app, !in_app_iff. tauto.
Qed.

Lemma bind_form md f e d k x : valid md = Some true -> In (IFunc f) md ->
  bindings f e -> In (d,k) (function_temps f) -> form k x -> bindings f (put d x e).
Proof.
  intros V M B K X n j y J. rewrite lookup_put_name. destruct (name_eqb n d) eqn:T; [|eauto].
  apply name_eqb_true in T. subst n. rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V M) J K).
  now intros [= <-].
Qed.

Lemma bind_present e d x D : present e D -> present (put d x e) (extend D [d]).
Proof.
  intros Old n N. rewrite lookup_put_name. destruct (name_eqb n d) eqn:T; [discriminate|].
  apply name_eqb_false in T. apply Old. destruct N as [N|[<-|[]]]; auto; congruence.
Qed.

Lemma use_form ge f e k v x : bindings f e -> valid_use (temp_defs f) k v = true ->
  value_x ge e k v = Some x -> form k x.
Proof.
  intros B U E. destruct v as [n|n|s]; cbn [valid_use] in U; try discriminate U.
  - destruct (lookup n (temp_defs f)) as [j|] eqn:J; [|discriminate].
    destruct (lookup_some_in _ _ _ _ J) as (u & T & K). apply name_eqb_true in T. subst u.
    cbn [value_x] in E. destruct (lookup n e) as [w|] eqn:L; [|discriminate].
    pose proof (B _ _ _ (inventory_in _ _ K) L) as F.
    destruct k,j; try discriminate U; destruct w; try contradiction; try discriminate E;
      injection E as <-; first [exact F|cbn [form]; apply Z.mod_pos_bound; lia].
  - destruct k; try discriminate E; injection E as <-;
      cbn [form pointer_bound ptr_addr]; apply Z.mod_pos_bound; lia.
Qed.

Lemma uses_form ge f e cs vs xs : bindings f e ->
  forallb (fun cv => valid_use (temp_defs f) (fst cv) (snd cv)) (combine cs vs) = true ->
  map2_option (value_x ge e) cs vs = Some xs -> Forall2 form cs xs.
Proof.
  intro B. revert vs xs. induction cs as [|k cs IH]; intros [|v vs] xs U E; try discriminate.
  - injection E as <-. constructor.
  - apply andb_true_iff in U as [U T]. cbn [map2_option] in E. cases E. injection E as <-.
    constructor; [eapply use_form; eassumption|eapply IH; eassumption].
Qed.

Lemma arguments_form ge f e args xs : bindings f e ->
  forallb (fun a => valid_use (temp_defs f) (arg_class a) (arg_value a)) args = true ->
  map_option (arg_x ge e) args = Some xs -> Forall2 form (map arg_class args) xs.
Proof.
  intro B. revert xs. induction args as [|[k v] args IH]; intros xs U E.
  - injection E as <-. constructor.
  - apply andb_true_iff in U as [U T]. cbn [map_option arg_x] in E. cases E. injection E as <-.
    constructor; [eapply use_form; eassumption|exact (IH _ T eq_refl)].
Qed.

(** ## Calls bind the fixed prefix

    Direct calls rely on the signature that validation found, including
    calls through aliases. An indirect call converts the fixed prefix
    before binding it and leaves the original [[snapshot]] intact. *)
Lemma generic_form j k x y : form j x -> generic_word j k x = Some y -> form k y.
Proof.
  destruct j,k,x; intros X E; try contradiction; try discriminate;
    injection E as <-; cbn [form pointer_bound ptr_addr] in *;
    first [assumption|apply Z.mod_pos_bound; lia|unfold pointer_bound in *; cbn [ptr_addr] in *; lia].
Qed.

Lemma convert_words js ks xs ys : Forall2 form js xs -> (length ks <= length js)%nat ->
  map2_option (fun ft x => generic_word (fst ft) (snd ft) x)
    (combine (firstn (length ks) js) ks) (firstn (length ks) xs) = Some ys ->
  Forall2 form ks ys.
Proof.
  intros F. revert ks ys. induction F; intros [|k ks] ys Len E; try solve [injection E as <-; constructor].
  - cbn in Len. lia.
  - cbn [length firstn combine map2_option fst snd] in E. cases E. injection E as <-.
    constructor; [eapply generic_form; eassumption|eapply IHF; [cbn in Len; lia|eassumption]].
Qed.

Definition signature g := mkSig (fn_linkage g) (map (fun p => eclass (fst p)) (fn_params g))
  (eret (fn_ret g)) (variadic_func g).

Lemma direct_signature s md : match find_direct s md with
  | Some (Defined g) => direct_sig s md = Some (signature g)
  | None => direct_sig s md = None
  | _ => True end.
Proof.
  induction md as [|i md IH]; [reflexivity|]. destruct i; cbn [find_direct direct_sig];
    try destruct (name_eqb _ _); auto; reflexivity.
Qed.

Lemma signature_found ge s g : find_fn ge s = Some (Defined g) -> func_sig s (ge_module ge) = Some (signature g).
Proof.
  unfold find_fn, func_sig. pose proof (direct_signature s (ge_module ge)) as D.
  destruct (find_direct _ _) as [[f|n]|]; [intros [= <-]; now rewrite D|discriminate|].
  rewrite D. destruct (find_alias _ _) as [t|]; [|discriminate].
  intro E. pose proof (direct_signature t (ge_module ge)) as T. now rewrite E in T.
Qed.

Lemma classes_equal ks js : map eclass ks = map eclass js -> ks = js.
Proof.
  revert js. induction ks as [|k ks IH]; intros [|j js] E; try discriminate; auto.
  assert (k = j) by (destruct k,j; try discriminate; reflexivity).
  subst j. f_equal. apply IH. exact (f_equal (@tl term) E).
Qed.

Lemma prefix_form ks js xs : Forall2 form js xs -> prefix_eqb (map eclass ks) (map eclass js) = true ->
  Forall2 form ks (firstn (length ks) xs).
Proof.
  intro F. revert ks. induction F; intros [|k ks] Hk; try discriminate; try constructor; auto.
  - apply andb_true_iff in Hk as [E _]. apply term_eqb_eq in E.
    assert (k = x) by (destruct k,x; try discriminate; reflexivity). now subst.
  - apply IHF. now apply andb_true_iff in Hk as [_ T].
Qed.

Lemma equal_prefix xs ys : length xs = length ys ->
  forallb (fun p => term_eqb (fst p) (snd p)) (combine xs ys) = true -> prefix_eqb ys xs = true.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] L E; try discriminate; auto.
  apply andb_true_iff in E as [H T]. apply term_eqb_eq in H. cbn in H. subst y.
  cbn. rewrite term_eqb_refl. apply IH; auto.
Qed.

Definition compatible_return g pd := match pd_conv pd with
  | None => call_result_ok (pd_res pd) (eret (fn_ret g)) = true \/
            same_words (result_words (pd_res pd)) (return_words (fn_ret g)) = true
  | Some cv => cv = (result_words (pd_res pd),return_words (fn_ret g))
  end.

Lemma call_form ge fr m i g packet pd : bindings (fr_fn fr) (fr_env fr) ->
  valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true -> inst_step ge fr m i = Some (ICall g packet pd) ->
  Forall2 form (map fst (fn_params g)) (firstn (length (fn_params g)) (fst packet)) /\ compatible_return g pd.
Proof.
  intros B U E. destruct (proj2 (inst_step_call_shape _ _ _ _ _ _ _ E)) as [(r & v & args & ->)|(r & v & args & ->)].
  - destruct v as [| |s]; try discriminate E. cbn [inst_step] in E.
    destruct (map_option _ _) as [xs|] eqn:X; [|discriminate].
    destruct (find_fn _ _) as [[gf|n]|] eqn:F; [|discriminate|unfold external_call in E; cases E; discriminate].
    injection E as -> <- <-. cbn [valid_inst] in U. rewrite (signature_found _ _ _ F) in U.
    apply andb_true_iff in U as [U Values]. apply andb_true_iff in U as [_ U].
    apply andb_true_iff in U as [Params Return]. split; [|left; exact Return].
    rewrite <- (length_map fst (fn_params g)). eapply prefix_form; [exact (arguments_form _ _ _ _ _ B Values X)|].
    rewrite !map_map. apply orb_true_iff in Params as [P|P]; apply andb_true_iff in P as [L Q]; [|exact Q].
    apply equal_prefix; [now apply Nat.eqb_eq|exact Q].
  - cbn [valid_inst] in U. apply andb_true_iff in U as [_ Values].
    unfold inst_step, indirect_free, free_return in E. cases E. injection E as -> <- <-.
    match goal with R : indirect_call_conv _ _ _ _ = Some _ |- _ => rename R into Conv end.
    unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _) eqn:Len; [discriminate|].
    destruct (map2_option _ _ _) eqn:Map; [|discriminate].
    injection Conv as <- <-.
    match goal with X : map_option _ _ = Some _ |- _ => pose proof (arguments_form _ _ _ _ _ B Values X) as A end.
    split.
    + match goal with R : map2_option _ _ _ = Some ?ys |- _ =>
        assert (Y : Forall2 form (map fst (fn_params g)) ys) by
          (eapply convert_words; [exact A|rewrite length_map with (f:=arg_class); now apply Nat.ltb_ge|rewrite firstn_map; exact R]);
        cbn [fst]; rewrite firstn_all2; [exact Y|pose proof (Forall2_length Y) as L; rewrite length_map in L; lia] end.
    + unfold compatible_return. cbn [pd_conv pd_res]. destruct (fn_ret g); cbv beta iota zeta delta [orb]; try (left; reflexivity).
      all: destruct (same_words _ _); [right; reflexivity|reflexivity].
Qed.

(** ## A return resumes the caller

    The caller reads each returned word at its destination class.
    A word may still need narrowing, so the return proof bounds the
    value after this last conversion. *)
Definition accepts k x := forall y, word_at_class k x = Some y -> form k y.

Lemma accept_form k x : form k x -> accepts k x.
Proof.
  unfold accepts. destruct k,x; intros F y Y; try contradiction; injection Y as <-;
    first [exact F|cbn [form]; apply Z.mod_pos_bound; lia].
Qed.

Lemma same_accepts ks js xs : same_words ks js = true -> Forall2 form js xs -> Forall2 accepts ks xs.
Proof.
  unfold same_words. revert js xs. induction ks as [|k ks IH]; intros js xs S F;
    inversion F as [|j x js' xs' A T]; subst; cbn [map_option] in S;
    try destruct (word_class k) as [a|] eqn:K; try destruct (word_class j) as [b|] eqn:J;
    try destruct (map_option word_class ks) eqn:Ks; try destruct (map_option word_class js') eqn:Js;
    try discriminate; try constructor.
  - apply andb_true_iff in S as [_ Q]. apply andb_true_iff in Q as [H _].
    destruct a,b; try discriminate; destruct k,j; try discriminate; unfold accepts; destruct x; try contradiction;
      intros y E; try discriminate; injection E as <-; first [exact A|cbn [form]; apply Z.mod_pos_bound; lia].
  - apply IH with (js:=js'); [|exact T]. apply andb_true_iff in S as [L Q].
    apply andb_true_iff in Q as [_ Q]. rewrite Js. now apply andb_true_iff.
Qed.

Lemma accept_list ks xs : Forall2 form ks xs -> Forall2 accepts ks xs.
Proof. induction 1; constructor; auto using accept_form. Qed.

Definition ordinary r := match r with CResult _ k => any_class k = true | _ => True end.
Lemma direct_accepts t r xs : ordinary r -> t <> RData -> call_result_ok r (eret t) = true ->
  Forall2 form (return_words t) xs -> r = CVoid \/ Forall2 accepts (result_words r) xs.
Proof.
  intros Other Data OK F. destruct r as [|d k|rs]; [now left|right|right].
  - destruct t as [j| | |]; try contradiction; try discriminate OK. inversion F; subst.
    match goal with T : Forall2 form [] _ |- _ => inversion T; subst end.
    constructor; [|constructor]. destruct j,k; try discriminate OK; try discriminate Other;
      match goal with H : form _ ?w |- _ => destruct w; try contradiction end;
      unfold accepts; intros y E; try discriminate; injection E as <-;
      first [assumption|cbn [form]; apply Z.mod_pos_bound; lia].
  - destruct t as [j| | |]; try contradiction; try discriminate OK; [destruct j; discriminate|]. unfold call_result_ok in OK.
    apply orb_true_iff in OK as [Bad|E]; [discriminate|]. apply term_eqb_eq in E.
    cbn [eret] in E. injection E as E. rewrite <- (map_map snd eclass rs) in E. apply classes_equal in E.
    apply accept_list. cbn [result_words]. now rewrite <- E.
Qed.

Definition destinations r := match r with CVoid => [] | CResult d k => [(d,k)] | CTuple ds => ds end.

Lemma returned_form md f r xs e e' D : valid md = Some true -> In (IFunc f) md ->
  incl (destinations r) (function_temps f) -> bindings f e -> present e D ->
  (r = CVoid \/ Forall2 accepts (result_words r) xs) -> returned_env r (words_outcome xs) e = Some e' ->
  bindings f e' /\ present e' (extend D (result_names r)).
Proof.
  intros V M K B P R E. destruct r as [|d k|ds].
  - destruct xs as [|x [|y xs]]; injection E as <-; split; auto; intros n [N|[]]; auto.
  - destruct xs as [|x [|y xs]]; try discriminate. destruct R as [Bad|R]; [discriminate|].
    inversion R; subst. cbn [words_outcome returned_env] in E. cases E. injection E as <-.
    split; [eapply bind_form; [exact V|exact M|exact B|apply K; now left|eauto]|now apply bind_present].
  - destruct R as [Bad|R]; [discriminate|].
    destruct xs as [|x [|y xs]]; try discriminate. cbn [words_outcome returned_env] in E.
    destruct (negb _) eqn:Len; [discriminate|]. clear Len. cbn [destinations] in K.
    cbn [result_words] in R. cbn [result_names]. revert E R. generalize (x::y::xs) as ws.
    revert e D K B P. induction ds as [|[d k] ds IH]; intros e D K B P ws E R.
    + injection E as <-. split; auto. intros n [N|[]]; auto.
    + inversion R as [|j w js tail A T]; subst. cbn [combine fold_left fst snd] in E.
      destruct (word_at_class k w) as [v|] eqn:X.
      * destruct (IH (put d v e) (extend D [d]) (fun a I => K a (or_intror I))
          (bind_form _ _ _ _ k _ V M B (K _ (or_introl eq_refl)) (A v X))
          (bind_present _ _ _ _ P) tail E T) as [B' P'].
        split; auto. intros n N. apply P'. unfold extend in *. cbn in N |- *. tauto.
      * clear - E. revert E. generalize (combine ds tail). induction l; cbn; auto; discriminate.
Qed.

Lemma data_form m x xs : canonical_memory m -> returned_data m x = Some (inl xs) -> Forall (form P) xs.
Proof.
  intro M. assert (Read : forall n a, Forall (form P) (data_words m a n)).
  { induction n; intro a; constructor; [exact (load_bound _ _ 8 M ltac:(lia))|apply IHn]. }
  unfold returned_data. intro E. cases E; injection E as <-; auto; constructor.
Qed.

Lemma data_convert ks xs ys : Forall (form P) xs ->
  map2_option (fun k x => generic_word P k x) ks (firstn (length ks) xs) = Some ys -> Forall2 form ks ys.
Proof.
  revert xs ys. induction ks as [|k ks IH]; intros xs ys F E; [injection E as <-; constructor|].
  inversion F; subst; [discriminate|]. cbn [length firstn map2_option] in E. cases E. injection E as <-.
  constructor; [eapply generic_form; eassumption|eapply IH; eassumption].
Qed.

Lemma restrictions md f : valid md = Some true -> In (IFunc f) md ->
  proof_class_defs f = true /\ (forall ks, fn_ret f = RTuple ks -> length ks = 2%nat).
Proof.
  unfold valid, valid_items. destruct (existsb _ md); [discriminate|]. intros V M.
  injection V as V. apply andb_true_iff in V as [_ V]. apply forallb_forall with (x:=IFunc f) in V; auto.
  change (valid_func md f = true) in V. unfold valid_func in V.
  destruct (fn_blocks f) as [|b bs]; [discriminate|]. destruct (block_intervals _); [|discriminate].
  repeat rewrite andb_true_iff in V. split; [tauto|]. intros ks R. rewrite R in V.
  repeat rewrite andb_true_iff in V. apply Nat.eqb_eq. tauto.
Qed.

Definition active md f pt e := In (IFunc f) md /\ bindings f e /\ exists D, ready f D pt /\ present e D.

(** A suspended caller has already advanced past the call, but its
    result names may still be absent. We require the next point to be
    ready once the callee supplies results that the caller accepts. *)
Fixpoint suspended md g (cs : list (frame * pending)) := match cs with
  | [] => True
  | (fr,pd)::rest => compatible_return g pd /\ ordinary (pd_res pd) /\
    (forall xs e, (pd_res pd = CVoid \/ Forall2 accepts (result_words (pd_res pd)) xs) ->
      returned_env (pd_res pd) (words_outcome xs) (fr_env fr) = Some e ->
      active md (fr_fn fr) (fr_at fr) e) /\ suspended md (fr_fn fr) rest
  end.
Definition state_form md c := let fr := c_frame c in
  suspended md (fr_fn fr) (c_callers c) /\ active md (fr_fn fr) (fr_at fr) (fr_env fr).

Definition return_form g o :=
  (exists xs, o = RetData xs /\ Forall (form P) xs) \/
  (exists xs, fn_ret g <> RData /\ outcome_words o = Some xs /\ Forall2 form (return_words (fn_ret g)) xs).

Lemma converted_accepts g pd o xs out : compatible_return g pd -> ordinary (pd_res pd) ->
  fn_ret g <> RData -> outcome_words o = Some xs -> Forall2 form (return_words (fn_ret g)) xs ->
  (match pd_conv pd with None => Some o | Some (cw,kw) => converted_outcome cw kw o end) = Some out ->
  exists ys, out = words_outcome ys /\ (pd_res pd = CVoid \/ Forall2 accepts (result_words (pd_res pd)) ys).
Proof.
  unfold compatible_return. intros C R D X F E. destruct (pd_conv pd) as [[cw kw]|].
  - injection C as -> ->. unfold converted_outcome in E.
    destruct (fixed_packet (return_words (fn_ret g)) o) as [ks packet] eqn:Packet.
    assert (Typed : exists zs, outcome_words packet = Some zs /\ Forall2 form ks zs).
    { destruct (return_words (fn_ret g)), o; try discriminate X; injection Packet as <- <-;
        try solve [eexists; split; eassumption].
      exists [WInt 0]. split; [reflexivity|]. constructor; [cbn; lia|constructor]. }
    destruct Typed as (zs & Words & Forms). rewrite Words in E.
    destruct (_ || _) eqn:L; [discriminate|]. apply orb_false_iff in L as [_ L].
    destruct (map2_option _ _ _) as [ys|] eqn:Y; [|discriminate]. injection E as <-.
    exists ys. split; [reflexivity|right]. apply accept_list. eapply convert_words; eauto. now apply Nat.ltb_ge.
  - injection E as <-. exists xs. split.
    + destruct o; try discriminate; try (injection X as <-; reflexivity).
      match goal with l : list word |- Rets ?z = _ => destruct z as [|a [|b rest]] end;
        try discriminate; injection X as <-; reflexivity.
    + destruct C as [Direct|Same]; [eapply direct_accepts; eassumption|right; eapply same_accepts; eassumption].
Qed.

Lemma restore md c c' o : suspended md (fr_fn (c_frame c)) (c_callers c) ->
  return_form (fr_fn (c_frame c)) o -> return_step c o = Next c' -> state_form md c'.
Proof.
  intros S R E. unfold return_step in E. apply or_stuck_next in E.
  destruct (invalidate_locals _ _) as [m|]; [|discriminate].
  destruct (c_callers c) as [|[fr pd] cs]; [discriminate|]. destruct S as (C & O & Resume & Stack).
  destruct R as [(xs & -> & Data)|(xs & D & X & F)].
  - destruct (Nat.ltb _ _); [discriminate|]. destruct (map2_option _ _ _) eqn:Y; [|discriminate].
    destruct (returned_env _ _ _) eqn:B; [|discriminate]. injection E as <-.
    split; [exact Stack|]. eapply Resume; [right; apply accept_list; eapply data_convert; eassumption|exact B].
  - remember (match pd_conv pd with None => Some o | Some (cw,kw) => converted_outcome cw kw o end) as cv eqn:Eq.
    assert (NextStep : (let* o' := cv in let* e := returned_env (pd_res pd) o' (fr_env fr) in
      Some (Next (mkConfig (mkFrame (fr_fn fr) e (fr_locals fr) (fr_doomed fr) (fr_at fr)) cs m (c_fuel c)))) = Some (Next c')).
    { subst cv. destruct o; try discriminate X; destruct (short_fixed _ _); discriminate || exact E. }
    destruct cv as [out|]; [|discriminate]. destruct (converted_accepts _ _ _ _ _ C O D X F (eq_sym Eq)) as (ys & -> & A).
    destruct (returned_env _ (words_outcome ys) _) eqn:B; [|discriminate]. injection NextStep as <-.
    split; [exact Stack|exact (Resume _ _ A B)].
Qed.

Lemma block_checks md f b : valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  forallb (valid_phi (temp_defs f) (preds_of (fn_blocks f) (b_label b))) (b_phis b) = true /\
  forallb (valid_inst md (temp_defs f)) (b_insts b) = true /\ valid_jump f (temp_defs f) (b_jump b) = true.
Proof.
  intros V M B. destruct (facts _ _ V M) as (? & ? & _ & _ & _ & _ & A).
  apply forallb_forall with (x:=b) in A; auto. unfold valid_block in A. repeat rewrite andb_true_iff in A. tauto.
Qed.

Lemma jump_form md ge c c' l j D : let f := fr_fn (c_frame c) in
  valid md = Some true -> In (IFunc f) md -> ready f D (Exec l [] j) ->
  bindings f (fr_env (c_frame c)) -> present (fr_env (c_frame c)) D ->
  canonical_memory (c_mem c) -> suspended md f (c_callers c) -> jump_step ge c l j = Next c' -> state_form md c'.
Proof.
  intros f V M R B P Mem S H.
  assert (J : valid_jump f (temp_defs f) j = true).
  { inversion R as [| |b k ins F]; subst l j. exact (proj2 (proj2 (block_checks _ _ _ V M (proj1 (find_block_in _ _ _ F))))). }
  assert (Edge : forall t, In t (jump_targets j) -> edge_step c l t = Next c' -> state_form md c').
  { intros t T X. rewrite (proj1 (InterpSingle.I.edge_step_next' _ _ _ _ X)).
    split; [exact S|]. split; [exact M|]. split; [exact B|]. exists (extend D []).
    split; [exact (route_ready _ _ _ _ _ _ V M R (branch _ _ _ _ T))|]. intros n [N|[]]. auto. }
  unfold jump_step in H. destruct (fr_doomed _), j; try discriminate;
    try solve [eapply Edge; [left; reflexivity|exact H]];
    try solve [apply or_stuck_next in H; destruct (value_x _ _ _ _) as [[n| |]|]; try discriminate; injection H as H; eapply Edge; [|exact H]; destruct (n =? 0); simpl; auto].
    + apply or_stuck_next in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
      * cbn [valid_jump] in J. rewrite T in J. destruct (value_x _ _ _ _) eqn:X; [|discriminate].
        injection H as H. eapply restore; [exact S| |exact H]. right. eexists. fold f. rewrite T.
        split; [discriminate|]. split; [reflexivity|]. constructor; [eapply use_form; eassumption|constructor].
      * destruct (value_x _ _ _ _); [|discriminate]. destruct (returned_data _ _) as [[xs|why]|] eqn:X; try discriminate.
        injection H as H. eapply restore; [exact S| |exact H]. left. exists xs. split; auto. eapply data_form; eauto.
    + apply or_stuck_next in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
      cbn [valid_jump] in J. rewrite T in J. apply andb_true_iff in J as [_ U].
      destruct (map2_option _ _ _) as [xs|] eqn:X; [|discriminate]. injection H as H.
      pose proof (uses_form _ _ _ _ _ _ B U X) as A. pose proof (proj2 (restrictions _ _ V M) _ T) as L.
      eapply restore; [exact S| |exact H]. right. exists xs. fold f. rewrite T. split; [discriminate|]. split; [|exact A].
      apply Forall2_length in A. destruct xs as [|x [|y xs]]; simpl in *; auto; lia.
    + eapply restore; [exact S| |exact H]. right. exists []. fold f. cbn [valid_jump] in J.
      destruct (fn_ret f); try discriminate; repeat split; try discriminate; constructor.
Qed.

(** ## Entry and local writes

    When two variables swap values at the start of a block, neither
    assignment may overwrite the value the other needs. Each [[phi]]
    therefore reads the values from before the first assignment. *)
Lemma entry_form md g packet fr : valid md = Some true -> In (IFunc g) md ->
  Forall2 form (map fst (fn_params g)) (firstn (length (fn_params g)) (fst packet)) ->
  packet_frame g packet = Some fr -> active md (fr_fn fr) (fr_at fr) (fr_env fr).
Proof.
  intros V M A Frame. destruct packet as [xs packet]. unfold packet_frame in Frame.
  destruct (Nat.ltb _ _); [discriminate|]. destruct (fn_blocks g) as [|b bs] eqn:B; [discriminate|]. injection Frame as <-.
  cbn [fr_fn fr_at fr_env]. split; [exact M|].
  assert (Bind : forall ps ys e D, incl ps (fn_params g) -> Forall2 form (map fst ps) ys -> bindings g e -> present e D ->
    let out := fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps ys) e in
    bindings g out /\ present out (extend D (map snd ps))).
  { induction ps as [|[k d] ps IH]; intros ys e D Incl F E Pr; inversion F; subst.
    - split; auto. intros n [N|[]]. auto.
    - edestruct (IH l' (put d y e) (extend D [d])) as [H Q]; [intros z Z; apply Incl; now right|eassumption| |apply bind_present; exact Pr|].
      + eapply bind_form; [exact V|exact M|exact E| |eassumption]. apply inventory_in. apply in_or_app. left.
        apply in_map_iff. exists (k,d). split; [reflexivity|apply Incl; now left].
      + split; [exact H|]. intros n N. apply Q. unfold extend in *. simpl in N |- *. tauto. }
  destruct (Bind _ _ [] (fun _ => False) (incl_refl _) A ltac:(intros n k x K; discriminate) ltac:(intros n [])) as [E Q].
  split; [exact E|]. eexists. split; [|exact Q]. destruct (variadic_func g) eqn:Va; [eapply snapshot_ready|eapply at_start];
    eauto; intros; try congruence; right; now apply in_map.
Qed.

Lemma phis_form md f ge b from e e' D : valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  bindings f e -> present e D -> phis_env ge (b_phis b) from e = Some e' ->
  bindings f e' /\ present e' (extend D (map phi_name (b_phis b))).
Proof.
  intros V M Block B Pr. pose proof (proj1 (block_checks _ _ _ V M Block)) as U.
  unfold phis_env. destruct from as [p|]; [|destruct (b_phis b); [intros [= <-]; split; auto; intros n [N|[]]; auto|discriminate]].
  remember (b_phis b) as ps. assert (I : incl ps (b_phis b)) by (subst; apply incl_refl). clear Heqps.
  match goal with |- fold_left ?step _ _ = _ -> _ =>
    enough (Fold : forall acc, bindings f acc -> present acc D -> fold_left step ps (Some acc) = Some e' ->
      bindings f e' /\ present e' (extend D (map phi_name ps))) by exact (Fold e B Pr) end.
  clear Pr. intros acc E Q.
  revert D acc U I E Q. induction ps as [|[d k pairs] ps IH]; intros D acc U I E Q H.
    + injection H as <-. split; auto. intros n [N|[]]. auto.
    + cbn [fold_left] in H. destruct (lookup p pairs) as [v|] eqn:X; [|rewrite phis_fold_none in H; discriminate].
      destruct (value_x _ _ _ _) as [x|] eqn:Y; [|rewrite phis_fold_none in H; discriminate].
      apply andb_true_iff in U as [U Us]. apply andb_true_iff in U as [_ U].
      destruct (lookup_some_in _ _ _ _ X) as (u & _ & K). apply forallb_forall with (x:=(u,v)) in U; auto.
      assert (A : bindings f (put d x acc)).
      { eapply bind_form; [exact V|exact M|exact E| |exact (use_form _ _ _ _ _ _ B U Y)].
        apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b. split; auto. apply in_or_app. left.
        apply in_map_iff. exists (Phi d k pairs). split; [reflexivity|apply I; now left]. }
      destruct (IH (extend D [d]) _ Us ltac:(intros z Z; apply I; now right) A (bind_present _ _ _ _ Q) H) as [F T].
      split; auto. intros n N. apply T. unfold extend in *. simpl in N |- *. tauto.
Qed.

Lemma let_checks md f d k o args cs : valid_inst md (temp_defs f) (Let d k o args) = true ->
  op_arg_classes o k = Some cs -> op_result_ok o k = true /\
  ((k = P /\ o = Copy /\ exists s, args = [Global s]) \/
   forallb (fun cv => valid_use (temp_defs f) (fst cv) (snd cv)) (combine cs args) = true).
Proof.
  intros U C. cbn [valid_inst] in U.
  destruct k; try (rewrite C in U; repeat rewrite andb_true_iff in U; tauto).
  destruct o; try (rewrite C in U; repeat rewrite andb_true_iff in U; tauto).
  destruct args as [|[n|n|s] [|v args]]; try (rewrite C in U; repeat rewrite andb_true_iff in U; tauto).
  split; [reflexivity|left; eauto].
Qed.

Lemma let_form ge fr m d k o args e ls m' : canonical_environment ge -> canonical_memory m ->
  bindings (fr_fn fr) (fr_env fr) -> valid_inst (ge_module ge) (temp_defs (fr_fn fr)) (Let d k o args) = true ->
  inst_step ge fr m (Let d k o args) = Some (IContinue e ls m') -> exists x, e = put d x (fr_env fr) /\ form k x.
Proof.
  intros [Globals Free] M B U E. destruct (special_let o) eqn:S.
  - destruct o; try discriminate S; unfold inst_step, bind_res, checked_res in E; cases E; inversion E; subst;
      try match goal with H : match ?r with _ => _ end = RVal _ |- _ => destruct r; inversion H; subst end;
      eexists; split; try reflexivity; cbn [form pointer_bound ptr_addr]; auto; apply Z.mod_pos_bound; lia.
  - rewrite (inst_step_let _ _ _ _ _ _ _ S) in E. destruct (op_arg_classes _ _) as [cs|] eqn:C; [|discriminate].
    destruct (let_checks _ _ _ _ _ _ _ U C) as [OK [(-> & -> & s & ->)|A]].
    + injection C as <-. cbn [op_arg_classes map2_option value_x] in E.
      destruct (lookup _ _) eqn:X; injection E as <- _ _; eexists; split; try reflexivity;
        [destruct (lookup_some_in _ _ _ _ X) as (u & T & K); apply name_eqb_true in T; subst u; exact (Globals _ _ K)|change (0 <= 0 < 2^64); lia].
    + cbv beta iota zeta in E. destruct (map2_option _ _ _) eqn:X; [|discriminate].
      destruct (op_res _ _ _ _) as [[[x| |] m1| |]|] eqn:Y; try discriminate. injection E as <- _ _.
      exists x. split; [reflexivity|]. eapply result_form; [exact M|exact OK|exact C| |exact Y].
      exact (uses_form _ _ _ _ _ _ B A X).
Qed.

Lemma flight_form ge fr m d o args lw e ls m' : bindings (fr_fn fr) (fr_env fr) ->
  valid_inst (ge_module ge) (temp_defs (fr_fn fr)) (Flight d o args lw) = true ->
  inst_step ge fr m (Flight d o args lw) = Some (IContinue e ls m') -> exists x, e = put d x (fr_env fr) /\ form P x.
Proof.
  intros B U E. cbn [inst_step] in E. apply andb_true_iff in U as [U _]. apply andb_true_iff in U as [Shape U].
  destruct o; try discriminate Shape; destruct args as [|a [|b [|v args]]]; try discriminate Shape;
    cbn [map_option] in E; cases E; inversion E; subst; eexists; split; try reflexivity.
  1,2: destruct l as [|[x| |] [|[y| |] [|z l]]]; try discriminate;
    injection Heqo0 as <-; apply Z.mod_pos_bound; lia.
  apply andb_true_iff in U as [U _]. destruct (flight_arg_x _ _ _) as [x|] eqn:X; [|discriminate].
  injection Heqo as <-. injection Heqo0 as ->. destruct a; cbn [flight_arg_x] in X.
  - exact (use_form _ _ _ L _ _ B U X).
  - cases X. injection X as <-. apply Z.mod_pos_bound; lia.
Qed.

Definition write_form i e e' :=
  (inst_temp_defs i = [] /\ e' = e) \/
  exists d k x, inst_temp_defs i = [(d,k)] /\ e' = put d x e /\ form k x.

(** A caller that expects a result from the [[fast-generic-convention|generic entry]]
    of a void function can read one zero word. A larger result cannot
    pass the return size check. *)
Lemma free_form ge g r v args xs e ls m e' ls' m' :
  indirect_free ge g r args xs e ls m = Some (IContinue e' ls' m') ->
  write_form (RawCall r v args) e e'.
Proof.
  unfold indirect_free. intro H. cases H.
  match goal with C : indirect_call_conv _ _ _ _ = Some _ |- _ =>
    unfold indirect_call_conv in C; destruct (Nat.ltb _ _); [discriminate|];
    destruct (map2_option _ _ _); [|discriminate]; injection C as _ <- end.
  destruct (same_words _ []); destruct r as [|d k|[|[d k] [|z zs]]]; try destruct k;
    cbn in H; try discriminate H; injection H as <- <- <-; unfold write_form; cbn; try solve [left; auto].
  all: right; do 3 eexists; split; [reflexivity|]; split; [reflexivity|]; cbn; try unfold pointer_bound; cbn; lia.
Qed.

Lemma continue_form ge fr m i e ls m' : canonical_environment ge -> canonical_memory m ->
  bindings (fr_fn fr) (fr_env fr) -> valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true ->
  inst_step ge fr m i = Some (IContinue e ls m') -> write_form i (fr_env fr) e.
Proof.
  intros G M B U H. destruct i.
  1: { destruct (let_form _ _ _ _ _ _ _ _ _ _ G M B U H) as (x & -> & F). right. exists d,k,x. auto. }
  1: { destruct (flight_form _ _ _ _ _ _ _ _ _ _ B U H) as (x & -> & F). right. exists d,P,x. auto. }
  4: { unfold inst_step in H. cases H. eapply free_form; eassumption. }
  all: unfold inst_step, external_call, store_out in H; cases H; inversion H; subst; left; split; try reflexivity.
  all: destruct outs; try reflexivity; cbn [valid_inst valid_fixed valid_fixed_by fixed_regs] in U;
    repeat rewrite andb_true_iff in U; intuition discriminate.
Qed.

Lemma fresh_form ge fr m i q h base : valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true ->
  inst_step ge fr m i = Some (IFresh q h) -> fresh m q base -> write_form i (fr_env fr) (fst (fst (h base))).
Proof.
  intros U H Fresh. destruct (inst_step_fresh_shape _ _ _ _ _ _ H) as [(d & k & al & args & -> & _)|(? & ? & -> & _)].
  - rewrite (inst_step_let _ _ _ _ _ (Alloc al) args eq_refl) in H. cbv beta iota zeta in H.
    destruct (op_arg_classes _ _) as [cs|] eqn:C; [|discriminate].
    pose proof (proj1 (let_checks _ _ _ _ _ _ _ U C)) as OK. destruct k; try discriminate OK.
    destruct (map2_option _ _ _) as [xs|]; [|discriminate]. destruct xs as [|[n| |] [|x xs]]; try discriminate. cbn [op_res op_res_int] in H. destruct (max_allocation_size <? n); [discriminate|]. injection H as <- <-.
    right. exists d,P,(WPtr (mkPtr base (Obj (new_id m base)))). split; [reflexivity|]. split; [reflexivity|eapply allocated_bound; exact Fresh].
  - cbn [inst_step] in H. cases H. inversion H; subst. now left.
Qed.

(** A program can check a pointer early and report a failure later.
    In the meantime the result of the early check still holds the
    original pointer, even if the check failed. *)
Lemma doomed_form ge fr m i out od e ls m' : bindings (fr_fn fr) (fr_env fr) ->
  valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true -> doomed_result ge fr m i out = Some od ->
  fst od = IContinue e ls m' -> out = IContinue e ls m' \/ write_form i (fr_env fr) e.
Proof.
  intros B U H E. destruct (ahead_inst i) eqn:Ahead.
  - destruct i; try discriminate. destruct k; try discriminate. destruct o; try discriminate.
    destruct args as [|v [|w args]]; try discriminate.
    unfold doomed_result in H. destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left).
    + destruct why; try (injection H as <-; now left).
      destruct (value_x _ _ _ _) as [x|] eqn:X; [|discriminate]. injection H as <-. injection E as <- _ _.
      right. right. exists d,A,x. split; [reflexivity|]. split; [reflexivity|].
      cbn [valid_inst op_arg_classes combine forallb] in U. repeat rewrite andb_true_iff in U.
      assert (F : form P x) by (eapply use_form; [exact B| |exact X]; tauto). destruct x; try contradiction; exact I.
    + destruct (fr_doomed fr), why; injection H as <-; discriminate.
  - rewrite (doomed_result_other _ _ _ _ _ Ahead) in H. destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left). destruct (fr_doomed fr), why; injection H as <-; discriminate.
Qed.

(** A call saves the caller's return obligation and starts a fresh
    frame. Every other step either restores such a frame or advances
    the current one along a route in the validated function. *)
Lemma state_step md ge c c' : valid md = Some true -> ge_module ge = md -> canonical_environment ge ->
  canonical_memory (c_mem c) -> step_rel ge c c' -> state_form md c -> state_form md c'.
Proof.
  intros V Module G Mem Step (Stack & M & B & D & R & Pr). set (f := fr_fn (c_frame c)) in *.
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - assert (Snap : forall p m, pointer_bound p -> state_form md (mkConfig
      (mkFrame f (put va_snapshot (WPtr p) (fr_env (c_frame c))) (fr_locals (c_frame c))
        (fr_doomed (c_frame c)) (Enter l None)) (c_callers c) m (c_fuel c))).
    { intros p m Bound. split; [exact Stack|]. split; [exact M|]. split.
      - eapply (bind_form md f _ _ P); [exact V|exact M|exact B| |exact Bound].
        inversion R as [xs0 b bs Blocks Va| |]. unfold function_temps,body_params. rewrite Va,map_app.
        apply in_or_app. left. apply in_or_app. right. now left.
      - eexists. split; [exact (route_ready _ _ _ _ _ _ V M R (snap f xs l))|now apply bind_present]. }
    inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c']; unfold step in H; rewrite At in H;
      destruct xs; try (injection H as <-; apply Snap; change (0 <= 0 < 2^64); lia);
      try discriminate; destruct (negb _); try discriminate.
    injection H as <- <-. apply Snap. destruct Fresh as [Range _]. unfold pointer_bound. cbn [ptr_addr]. lia.
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c'].
    + destruct (step_enter _ _ _ _ _ At H) as (b & e & F & Phis & ->).
      destruct (phis_form _ _ _ _ _ _ _ _ V M (proj1 (find_block_in _ _ _ F)) B Pr Phis) as [E Q].
      split; [exact Stack|]. split; [exact M|]. split; [exact E|]. eexists. split; [|exact Q].
      exact (route_ready _ _ _ _ _ _ V M R (header _ _ _ _ F)).
    + exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c']; unfold step in H; rewrite At in H.
    + exact (jump_form _ _ _ _ _ _ _ V M R B Pr Mem Stack H).
    + exfalso. exact (jump_step_not_fresh _ _ _ _ _ _ H).
  - pose proof (route_ready _ _ _ _ _ _ V M R (instr f l i rest j)) as NextR.
    assert (Here : exists b, In b (fn_blocks f) /\ In i (b_insts b)).
    { inversion R as [| |b k ins F Reach K Bound S]; subst.
      exists b. split; [exact (proj1 (find_block_in _ _ _ F))|].
      exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))). }
    destruct Here as (b & Block & InI).
    pose proof (proj1 (proj2 (block_checks _ _ _ V M Block))) as U.
    apply forallb_forall with (x:=i) in U; auto. rewrite <- Module in U.
    assert (Defs : incl (inst_temp_defs i) (function_temps f)).
    { intros z Z. apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b. split; auto.
      apply in_or_app. right. apply in_flat_map. exists i. auto. }
    assert (Write : forall e, write_form i (fr_env (c_frame c)) e -> active md f (Exec l rest j) e).
    { intros e W. split; [exact M|]. destruct W as [(Empty & ->)|(d & k & x & One & -> & F)].
      - split; [exact B|]. eexists. split; [exact NextR|]. rewrite Empty. intros n [N|[]]. auto.
      - split; [eapply (bind_form md f _ _ k); [exact V|exact M|exact B|apply Defs; rewrite One; now left|exact F]|].
        eexists. split; [exact NextR|]. rewrite One. now apply bind_present. }
    inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c'];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & NextStep); pose proof (continued _ _ _ _ _ _ Doom) as Cases.
    + destruct (inst_next_next _ _ _ _ _ _ _ NextStep) as [(e & ls & m & E & ->)|(g & ys & pd & callee & E & Frame & ->)].
      * split; [exact Stack|]. apply Write. destruct (doomed_form _ _ _ _ _ _ _ _ _ B U Doom E) as [->|W]; auto.
        eapply continue_form; eassumption.
      * destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
        destruct (call_form _ _ _ _ _ _ _ B U X) as [Args Ret].
        assert (Member : In (IFunc g) md) by (rewrite <- Module; exact (proj1 (inst_step_call_shape _ _ _ _ _ _ _ X))).
        assert (Fn : fr_fn callee = g).
        { destruct ys. unfold packet_frame in Frame. cases Frame; now injection Frame as <-. }
        split; [|exact (entry_form _ _ _ _ V Member Args Frame)]. cbn [c_frame c_callers suspended]. rewrite Fn.
        split; [exact Ret|]. split.
        -- pose proof (proj1 (restrictions _ _ V M)) as Proofs. apply andb_true_iff in Proofs as [_ Proofs].
           apply forallb_forall with (x:=b) in Proofs; auto. apply andb_true_iff in Proofs as [_ Proofs].
           apply forallb_forall with (x:=i) in Proofs; auto.
           destruct (inst_step_call_pending _ _ _ _ _ _ _ X) as [(cl & args & ->)|(cl & args & ->)];
             destruct (pd_res pd); try exact I; apply andb_true_iff in Proofs as [Proofs _]; now apply andb_true_iff in Proofs as [Proofs _].
        -- split; [|exact Stack]. intros xs e A Bind.
           destruct (inst_step_call_pending _ _ _ _ _ _ _ X) as [(cl & args & ->)|(cl & args & ->)];
             rewrite ?call_defs, ?raw_call_defs in NextR;
             destruct (returned_form _ _ (pd_res pd) _ _ _ _ V M Defs B Pr A Bind) as [F Q];
             exact (conj M (conj F (ex_intro _ _ (conj NextR Q)))).
    + destruct (inst_next_fresh _ _ _ _ _ _ _ _ NextStep) as (h & E & Eq).
      destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
      pose proof (fresh_form _ _ _ _ _ _ _ U X Fresh) as W. rewrite Eq. destruct (h base) as [[e ls] m].
      split; [exact Stack|exact (Write _ W)].
Qed.

(** Two operands live in a C scope rather than in the result of an
    expression. A variadic function saves its argument cursor there.
    A function returning a large object saves the caller's destination.
    Both names must survive nested blocks, switches and cleanups. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerBuiltins CLower CGlobalTerms CLowerGlobals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition operands s := (ls_va_args (fs_lscope s), ls_sret (fs_lscope s)).
Definition optional (v : option term) := match v with Some t => clean t | None => True end.
Definition safe s := optional (fst (operands s)) /\ optional (snd (operands s)).

(** The recursive functions return different types. We ask each one
    to leave the same two operands in the scope on success. *)
Definition keeps {A} s (r : l_res A) := forall x u, r = LOk x u -> operands u = operands s.

Lemma transfer {A} s (r : l_res A) x u : keeps s r -> safe s -> r = LOk x u -> safe u.
Proof. unfold safe. intros K H E. now rewrite (K _ _ E). Qed.

Lemma restore s env u : operands (set_fs_lscope (fs_lscope s) (set_fs_env env u)) = operands s.
Proof. reflexivity. Qed.

Lemma switch s scopes u :
  let ls := fs_lscope s in
  operands (set_fs_lscope (mkCLowerScope (ls_vm_scopes ls) scopes (ls_cleanup_at ls)
    (ls_labels_taken ls) (ls_va_args ls) (ls_sret ls)) u) = operands s.
Proof. reflexivity. Qed.

Lemma enter ty s : operands (vm_scope_enter ty s) = operands s.
Proof. unfold vm_scope_enter. destruct (vm_type ty); [destruct (next_env_id _)|]; reflexivity. Qed.

Lemma targets labels s : operands (cleanup_targets_set labels s) = operands s.
Proof. reflexivity. Qed.

Lemma register loc name fn ctx s : keeps s (cleanup_var_register loc name fn ctx s).
Proof.
  intros x u E. unfold cleanup_var_register in E.
  repeat match type of E with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  injection E as _ <-. reflexivity.
Qed.

(** Emission can attach a name to a load or store. The name goes in
    a source record and leaves both hidden operands alone. *)
Lemma record r s : fs_lscope (l_record r s) = fs_lscope s.
Proof.
  unfold l_record. match goal with |- fs_lscope (let (_,_) := ?x in _) = _ => destruct x end. reflexivity.
Qed.

Lemma named v a role s : fs_lscope (l_name_value v a role s) = fs_lscope s.
Proof.
  unfold l_name_value.
  repeat match goal with |- fs_lscope (match ?v with _ => _ end) = _ => destruct v; try reflexivity end.
  all: apply record.
Qed.

Lemma names vs a role s : fs_lscope (l_name_values vs a role s) = fs_lscope s.
Proof.
  unfold l_name_values. revert s. induction vs; intro s; [reflexivity|]. cbn [fold_left]. now rewrite IHvs,named.
Qed.

Lemma bind name b s : fs_lscope (l_bind_ord name b s) = fs_lscope s.
Proof.
  unfold l_bind_ord,l_binding_context. destruct b as [| |[]| |]; try reflexivity.
  - rewrite named,record. reflexivity.
  - destruct (nm_mem _ _); [reflexivity|rewrite record; reflexivity].
Qed.

Lemma live s : fs_lscope (l_ensure_live s) = fs_lscope s.
Proof. unfold l_ensure_live. destruct (fs_cur s); reflexivity. Qed.

Lemma emit i s : fs_lscope (l_emit i s) = fs_lscope s.
Proof.
  unfold l_emit. cbn [fs_lscope]. unfold l_stored_name.
  repeat match goal with |- fs_lscope (match ?v with _ => _ end) = _ => destruct v; try apply live end.
  all: rewrite named; apply live.
Qed.

Lemma finish j s : fs_lscope (l_term j s) = fs_lscope s.
Proof. unfold l_term. destruct (fs_cur _) as [[lbl phis]|]; apply live. Qed.

Lemma start lbl s : fs_lscope (l_start lbl s) = fs_lscope s.
Proof. unfold l_start. cbn [set_fs_cur fs_lscope]. destruct (fs_cur s); [apply finish|reflexivity]. Qed.

Lemma let_scope k op args s : fs_lscope (snd (l_let k op args s)) = fs_lscope s.
Proof. unfold l_let,l_fresh. cbn [snd]. rewrite emit. reflexivity. Qed.

Lemma offset a n s : fs_lscope (snd (l_offset a n s)) = fs_lscope s.
Proof. unfold l_offset. destruct (Z.eqb _ _); [reflexivity|apply let_scope]. Qed.

Lemma local_slot ty mn s v u : l_local_slot_min ty mn s = LOk v u -> fs_lscope u = fs_lscope s.
Proof.
  unfold l_local_slot_min. destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  intros [= _ <-]. reflexivity.
Qed.

(** Lowering a named parameter can store several words into a local
    object. Even a partial word may take several stores. None of them
    changes the return destination that precedes the parameters. *)
Lemma stores es ws addr s : fs_lscope (store_words es ws addr s) = fs_lscope s.
Proof.
  unfold store_words. revert ws s. induction es as [|eb es IH]; intros [|w ws] s; try reflexivity.
  cbn beta iota zeta. pose proof (offset addr (eb_off eb) s) as Off.
  destruct (l_offset _ _ _) as [p u]. rewrite IH. destruct (_ || _); [rewrite emit; exact Off|].
  match goal with |- fs_lscope (fold_left ?step ?cs _) = _ =>
    assert (Pieces : forall xs st, fs_lscope (fold_left step xs st) = fs_lscope st) end.
  { induction xs as [|c xs Next]; intro st; [reflexivity|]. cbn [fold_left]. rewrite Next.
    pose proof (offset p (cp_off c) st) as At. destruct (l_offset _ _ _) as [v t].
    destruct (Z.eqb (cp_off c) 0); cbn [l_let l_fresh]; rewrite emit; [exact At|]. rewrite emit. exact At. }
  rewrite Pieces. exact Off.
Qed.

Lemma scalar ty v addr s x u : is_abi_memory ty = false -> store_typed ty v addr s = LOk x u ->
  fs_lscope u = fs_lscope s.
Proof.
  destruct ty; try discriminate; cbn [store_typed]; intros _ E.
  all: destruct (store_width _) in E; [injection E as _ <-; apply emit|discriminate].
Qed.

Lemma parameter k s : clean (ir_param k (ir_tmp s)).
Proof. unfold ir_param,ir_tmp. assemble. Qed.

Lemma fresh es s ps vs u : fresh_params es s = (ps,vs,u) -> fs_lscope u = fs_lscope s /\ Forall clean ps.
Proof.
  revert s ps vs u. induction es as [|eb es IH]; intros s ps vs u E.
  - injection E as <- _ <-. now split.
  - cbn [fresh_params l_fresh] in E. destruct (fresh_params _ _) as [[params vals] t] eqn:F in E.
    injection E as <- _ <-. destruct (IH _ _ _ _ F) as [S C]. split; [exact S|].
    constructor; [apply parameter|exact C].
Qed.

Lemma parameters ns ms ts ctx s ps u : lower_params ns ms ts ctx s = LOk ps u ->
  fs_lscope u = fs_lscope s /\ Forall padded ps.
Proof.
  revert ms ts s ps u. induction ns as [|nm ns IH]; intros ms ts s ps u E.
  - destruct ts; injection E as <- <-; now split.
  - destruct ms as [|mn ms],ts as [|ty ts]; try (injection E as <- <-; now split).
    cbn [lower_params l_fresh] in E. destruct (is_abi_memory ty) eqn:Mem.
    + destruct (arg_words _ _ _) in E; [|discriminate].
      destruct (fresh_params _ _) as [[params vs] t] eqn:F in E.
      destruct (fresh _ _ _ _ _ F) as [S C].
      match type of E with (match ?r with _ => _ end) = _ => destruct r eqn:R in E; [|discriminate] end.
      destruct (lower_params _ _ _ _ _) eqn:L in E; [|discriminate]. injection E as <- <-.
      destruct (IH _ _ _ _ _ L) as [Same Clean]. split.
      * rewrite Same. destruct nm; [|injection R as _ <-; exact S].
        destruct (l_local_slot_min _ _ _) eqn:Slot in R; [|discriminate]. injection R as _ <-.
        rewrite stores,names,named,record. exact (eq_trans (local_slot _ _ _ _ _ Slot) S).
      * apply Forall_app. split; [|exact Clean]. unfold pad16_mark. destruct (x87_type _ _);
          [constructor; [exact I|]|]; now apply Forall_map.
    + destruct (check_supported _ _) in E; [discriminate|]. destruct (type_class _) in E; [|discriminate].
      match type of E with (match ?r with _ => _ end) = _ => destruct r eqn:R in E; [|discriminate] end.
      destruct (lower_params _ _ _ _ _) eqn:L in E; [|discriminate]. injection E as <- <-.
      destruct (IH _ _ _ _ _ L) as [Same Clean]. split; [|constructor; [apply parameter|exact Clean]].
      rewrite Same. destruct nm; [|injection R as _ <-; reflexivity].
      destruct (l_local_slot_min _ _ _) eqn:Slot in R; [|discriminate].
      rewrite (scalar _ _ _ _ _ _ Mem R),named,bind,(local_slot _ _ _ _ _ Slot). reflexivity.
Qed.

Lemma padding xs n acc s ps u : Forall padded xs -> Forall clean acc ->
  pad_params_aux xs n acc s = (ps,u) -> fs_lscope u = fs_lscope s /\ Forall clean ps.
Proof.
  revert n acc s. induction xs as [|[] xs IH]; intros n acc s A B E.
  - injection E as <- <-. split; [reflexivity|now apply Forall_rev].
  - inversion A; subst. cbn [pad_params_aux l_fresh] in E. destruct (Z.eqb _ _) in E;
      match type of E with pad_params_aux _ ?k ?ys ?t = _ =>
        exact (IH k ys t ltac:(assumption) ltac:(first [exact B|constructor; [apply parameter|exact B]]) E) end.
  - inversion A; subst. eapply IH; [eassumption|constructor; eassumption|exact E].
Qed.

(** The caller supplies the first parameter when the result needs a
    buffer. Some ordinary functions also emit a cursor instruction,
    but only variadic functions put the cursor in scope. *)
Lemma hidden ty s ps u : operands s = (None,None) -> sret_param ty s = (ps,u) ->
  operands u = (None,match ps with [] => None | _ => Some (fst (l_fresh s)) end) /\ Forall clean ps.
Proof.
  unfold sret_param,operands. intros H E. destruct (is_memtype _) in E;
    [destruct (ret_shape _ _ _) as [[]|] in E|]; injection E as <- <-; try now split.
  injection H as Cursor _. split; [cbn [l_fresh set_fs_lscope fs_lscope ls_va_args ls_sret fst]; now rewrite Cursor|].
  constructor; [apply parameter|constructor].
Qed.

Lemma cursor var ty ts hidden ps s : operands (variadic_entry var ty ts hidden ps s) =
  (if var then Some (ir_tmp "va_args") else ls_va_args (fs_lscope s),ls_sret (fs_lscope s)).
Proof.
  unfold operands,variadic_entry. destruct var.
  - rewrite emit. reflexivity.
  - destruct (_ || _); [rewrite emit|]; reflexivity.
Qed.

Theorem entry var ty ns ms ts ctx s h s1 raw s2 ps s3 :
  operands s = (None,None) -> sret_param ty s = (h,s1) ->
  lower_params ns ms ts ctx s1 = LOk raw s2 ->
  pad_params_aux raw (Z.of_nat (List.length h)) [] s2 = (ps,s3) ->
  let u := variadic_entry var ty ts h ps s3 in
  operands u = (if var then Some (ir_tmp "va_args") else None,
    match h with [] => None | _ => Some (fst (l_fresh s)) end) /\
  safe u /\ Forall clean (h ++ ps).
Proof.
  intros Empty Hidden Params Pad u.
  destruct (hidden _ _ _ _ Empty Hidden) as [First H].
  destruct (parameters _ _ _ _ _ _ _ Params) as [Second Raw].
  destruct (padding _ _ _ _ _ _ Raw (Forall_nil _) Pad) as [Third P].
  unfold operands in First. injection First as Va Ret.
  unfold safe,u. rewrite cursor,Third,Second,Va,Ret,Forall_app. split; [reflexivity|].
  split; [|now split]. split; [destruct var|destruct h]; try exact I; apply temporary.
Qed.

Lemma variable_parameters ns ts ctx s :
  (forall ty u, In ty ts -> vm_type ty = true -> keeps u (realized_f lower_fuel ty ctx u)) ->
  keeps s (vm_params_lower ns ts ctx s).
Proof.
  revert ts s. induction ns as [|[name|] ns IH]; intros [|ty ts] s Real x u E;
    try (injection E as _ <-; reflexivity).
  all: assert (Tail : forall t, keeps t (vm_params_lower ns ts ctx t))
    by (intro t; apply IH; intros; apply Real; auto using in_cons).
  2: exact (Tail _ _ _ E).
  cbn [vm_params_lower] in E. destruct (vm_type ty) eqn:VM; [|exact (Tail _ _ _ E)].
  destruct (lookup_ordinary _ _) as [[]|] in E; try exact (Tail _ _ _ E).
  destruct (realized_f _ _ _ _) eqn:R in E; [|discriminate].
  rewrite (Tail _ _ _ E). exact (Real ty s (or_introl eq_refl) VM _ _ R).
Qed.

(** A variable array bound runs a C expression and converts its
    integer result to a long. The conversion may emit an extension.
    Only the expression needs the recursive hypothesis. *)
Lemma integer_width a b v s : fs_lscope (snd (int_convert a b v s)) = fs_lscope s.
Proof.
  unfold int_convert. repeat match goal with
    |- fs_lscope (snd (match ?x with _ => _ end)) = _ => destruct x; try reflexivity; try apply let_scope
  end.
Qed.

Lemma bound fuel v ty s : int_type ty = true -> keeps s (convert_f fuel (CVal v ty) TLong s).
Proof.
  destruct ty; try discriminate. intros _ x u E.
  destruct fuel as [|fuel] in E; [discriminate|].
  cbn [convert_f TLong complex_type unqualified int_type float_type orb andb] in E.
  destruct (c_type_eqb _ _) in E; [injection E as _ <-; reflexivity|].
  pose proof (integer_width (TIntK k) TLong v s) as Width.
  destruct (int_convert _ _ _ _) as [w t] eqn:W in Width. cbn [snd] in Width. rewrite W in E.
  destruct v as [| |op [|[z| | |] [|]]|]; cbn [andb] in E;
    try (injection E as _ <-; unfold operands; now rewrite ?Width).
  destruct (String.eqb _ _) in E; [destruct (convert_int _ _) in E|];
    injection E as _ <-; unfold operands; now rewrite ?Width.
Qed.
Local Opaque op_fuel convert_f elaborate_loc expression_tags vm_type value_node lower_f int_type.
Lemma realize fuel ctx :
  (forall f node s, (f < fuel)%nat -> keeps s (lower_f f node ctx s)) ->
  forall ty s, keeps s (realized_f fuel ty ctx s).
Proof.
  induction fuel as [|f IH]; intros Eval ty s x u E; [discriminate|].
  specialize (IH (fun g node t Lt => Eval g node t (Nat.lt_trans _ _ _ Lt (Nat.lt_succ_diag_r f)))).
  cbn [realized_f] in E. destruct (negb _) in E; [injection E as _ <-; reflexivity|].
  destruct ty; try (injection E as _ <-; reflexivity).
  all: try match type of E with context [match ?len with ALVlaStar => _ | _ => _ end] => destruct len; try discriminate end.
  all: try solve [destruct (realized_f _ _ _ _) eqn:R in E; [injection E as _ <-; exact (IH _ _ _ _ R)|discriminate]].
  destruct (elaborate_loc _ _ _) as [[node|]|] in E; try discriminate.
  destruct (lower_f _ _ _ _) as [[v t] s1|] eqn:L in E; [|discriminate].
  destruct (int_type _) eqn:Int in E; [|discriminate].
  destruct (convert_val _ _ _) as [[val cls] s2|] eqn:C in E; [|discriminate].
  destruct (realized_f _ _ _ _) eqn:R in E; [|discriminate]. injection E as _ <-.
  rewrite (IH _ _ _ _ R),(bound op_fuel _ _ _ Int _ _ C). exact (Eval f _ _ (Nat.lt_succ_diag_r f) _ _ L).
Qed.

(** Jumping out of a scope may run a sequence of cleanups. A cleanup
    evaluates its stored expression in a modified type environment.
    The scope still belongs to the current function. *)
Lemma cleanups f ks s :
  (forall node ctx u, keeps u (lower_f f node ctx u)) -> keeps s (run_cleanups_f (S f) ks s).
Proof.
  intros Eval x u E. cbn [run_cleanups_f] in E. destruct (fs_cur s) in E; [|injection E as _ <-; reflexivity].
  match type of E with ?loop ks s = _ => assert (All : forall xs t, keeps t (loop xs t)) end.
  { clear E. induction xs as [|k xs IH]; intros t y w H; [injection H as _ <-; reflexivity|].
    cbn beta iota zeta in H. destruct (fs_cur t) in H; [|injection H as _ <-; reflexivity].
    destruct (smap_find _ _) in H; [|exact (IH _ _ _ H)].
    destruct (lower_f _ _ _ _) eqn:L in H; [|discriminate].
    rewrite (IH _ _ _ H). exact (Eval _ _ _ _ _ L). }
  exact (All _ _ _ _ E).
Qed.

Lemma labels f name lbl s :
  (forall ks u, keeps u (run_cleanups_f f ks u)) -> keeps s (label_cleanups_f (S f) name lbl s).
Proof.
  intros Run x u E. cbn [label_cleanups_f] in E. destruct (smap_find _ _) in E; [|injection E as _ <-; reflexivity].
  match type of E with ?loop ?ps ?st = _ => assert (All : forall xs t, keeps t (loop xs t)) end.
  { clear E. induction xs as [|[target keys] xs IH]; intros t y w H; [injection H as _ <-; reflexivity|].
    cbn beta iota zeta in H. destruct (run_cleanups_f _ _ _) eqn:R in H; [|discriminate].
    rewrite (IH _ _ _ H). unfold operands. rewrite finish. fold (operands st).
    rewrite (Run _ _ _ _ R). unfold operands. now rewrite start. }
  rewrite (All _ _ _ _ E). unfold operands. now rewrite finish.
Qed.

Lemma cases ps v cls lbl s : fs_lscope (dispatch_cases ps v cls lbl s) = fs_lscope s.
Proof.
  revert s. induction ps as [|[lo []] ps IH]; intro s; [apply finish| |];
    cbn [dispatch_cases l_let l_fresh l_label]; rewrite IH,start,finish;
    cbn [fs_lscope]; rewrite !emit; reflexivity.
Qed.

Lemma search fuel ps v sg cls lbl s : fs_lscope (dispatch_search_f fuel ps v sg cls lbl s) = fs_lscope s.
Proof.
  revert ps s. induction fuel as [|f IH]; intros ps s; [apply cases|].
  cbn [dispatch_search_f l_let l_fresh l_label]. destruct (Nat.ltb _ _); [|apply cases].
  destruct (list_split_at _ _). rewrite IH,start,IH,start,finish. cbn [fs_lscope]. rewrite emit. reflexivity.
Qed.

Lemma dispatch cs v ty lbl s : fs_lscope (dispatch_switch cs v ty lbl s) = fs_lscope s.
Proof.
  unfold dispatch_switch. destruct cs; [apply finish|]. destruct (Nat.leb _ _); [apply cases|apply search].
Qed.

Local Opaque lower_fuel stmt_f vm_params_lower lower_params pad_params_aux sret_param variadic_entry fall_off label_values statement_expression_jumps reflect_params lookup_ordinary holds_vec ret_class_of.
(** We recover the state at the call to the statement lowerer from
    the actual function translation. Only variable parameter types can
    run expressions between parameter setup and the body. *)
Theorem function_entry opts loc name ret_ty types var dcl body env lg items env' lg' :
  lower_function opts loc name (TFunc ret_ty types var) dcl body env lg = TOk (items,env',lg') ->
  let ts := match types with Some ps => ps | None => [] end in
  let ctx := mkCLowerCtx name ret_ty None None loc in
  exists sym linkage cls params blocks records before after final,
    items = [ir_func sym linkage cls params blocks;ir_context sym records] /\
    Forall clean params /\ safe before /\
    ls_va_args (fs_lscope before) = (if var then Some (ir_tmp "va_args") else None) /\
    vm_params_lower (param_names_of dcl) ts ctx before = LOk tt after /\
    stmt_f lower_fuel body ctx after = LOk tt final /\
    ((forall ty s, In ty ts -> vm_type ty = true -> keeps s (realized_f lower_fuel ty ctx s)) ->
      operands after = operands before /\ safe after).
Proof.
  intros E ts ctx. unfold lower_function in E.
  repeat match type of E with
    | (match sret_param _ _ with _ => _ end) = _ => fail 1
    | (match ?v with _ => _ end) = _ => destruct v; try discriminate
  end.
  destruct (sret_param _ _) as [h s1] eqn:H in E.
  destruct (lower_params _ _ _ _ _) as [raw s2|] eqn:P in E; [|discriminate].
  destruct (pad_params_aux _ _ _ _) as [ps s3] eqn:D in E.
  match type of H with sret_param _ ?s = _ =>
    pose proof (entry var ret_ty _ _ ts ctx s _ _ _ _ _ _ eq_refl H P D) as Ready end.
  destruct (vm_params_lower _ _ _ _) as [[] s5|] eqn:V in E; [|discriminate].
  destruct (stmt_f _ _ _ _) as [[] s6|] eqn:B in E; [|discriminate].
  repeat match type of E with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  injection E as <- _ _. destruct Ready as [Pair [Safe Params]].
  do 9 eexists. split; [reflexivity|]. split; [exact Params|]. split; [exact Safe|].
  split; [exact (f_equal fst Pair)|]. split; [exact V|]. split; [exact B|].
  intro Real. pose proof (variable_parameters (param_names_of dcl) ts ctx _ Real _ _ V) as Same.
  split; [exact Same|]. unfold safe. now rewrite Same.
Qed.

(** Copy propagation replaces a temporary only with another temporary
    or a constant. In particular, simplifying a phi cannot introduce
    a new global operand in a pointer copy. *)
From Stdlib Require Import List String Bool ZArith Permutation.
From Nanofil Require Import Term Maps Syntax Semantics Transport Cfg.
From Backend Require Import Order Pizlonate TermCfg Copy GetterSource.
From Backend Require CheckRenewProof OrderNames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition table {X} (P : X -> Prop) (m : nmap X) := forall k x, nm_find k m = Some x -> P x.
Lemma empty {X} (P : X -> Prop) : table P nm_empty.
Proof. intros k x E. rewrite nm_find_empty in E. discriminate. Qed.
Lemma add {X} (P : X -> Prop) k x m : table P m -> P x -> table P (nm_add k x m).
Proof.
  intros M H y v E. rewrite nm_find_add in E. destruct (name_eqb _ _); [now injection E as <- |eapply M; exact E].
Qed.
Lemma build {X} (P : X -> Prop) xs : Forall (fun p => P (snd p)) xs -> table P (nm_of_list xs).
Proof. intro A. unfold nm_of_list. refine (folded _ (table P) _ _ _ _ A (empty P)). intros; now apply add. Qed.
Definition success {X} (P : X -> Prop) (o : option X) := match o with Some x => P x | None => True end.
Definition local v := forall n, dvalue v <> Some (Global n).

Lemma value classes k src v : copy_value classes k src = Some v -> local v.
Proof.
  destruct src as [| |f [|x [|]]|]; try discriminate. cbn [copy_value].
  destruct (String.eqb f "tmp") eqn:T.
  - apply String.eqb_eq in T. subst f. destruct (nm_find x classes); [|discriminate].
    destruct (term_eqb _ _); [|discriminate]. intros [= <-] n. discriminate.
  - destruct (String.eqb f "const"),x; try discriminate. destruct (is_atom "w" k); [|destruct (is_atom "l" k)];
      try discriminate; intros [= <-] sym; discriminate.
Qed.

Lemma chain fuel copies reps v path : table local copies -> table local reps -> local v ->
  success (fun p => local (snd p)) (copy_chain fuel copies reps v path).
Proof.
  intros C R. revert v path. induction fuel as [|fuel IH]; intros v path V; [exact I|]. cbn [copy_chain].
  destruct (tmp_name v) as [|x [|]]; try exact V.
  destruct (nm_find x reps) eqn:E; [exact (R _ _ E)|].
  destruct (nm_find x copies) eqn:X; [apply IH; exact (C _ _ X)|exact V].
Qed.

Lemma chains ps r : Forall (fun p => local (snd p)) ps -> chain_reps ps = Some r -> table local r.
Proof.
  intros A E. enough (G : success (table local) (chain_reps ps)) by (rewrite E in G; exact G).
  unfold chain_reps. eapply folded with (P:=fun p => local (snd p)); [|exact A|apply empty].
  intros [m|] p M _; [|exact I]. cbn beta iota zeta.
  match goal with |- context [copy_chain ?f ?c ?r ?v ?path] =>
    pose proof (chain f c r v path (build _ _ A) M ltac:(intro; discriminate)) as H;
    destruct (copy_chain f c r v path) as [o|]; [|exact I] end.
  cbn [success] in H |- *. eapply folded with (P:=fun _ => True); [intros; apply add; assumption| |exact M].
  apply Forall_forall; auto.
Qed.

Lemma work fuel pending phis users found : table (Forall local) phis ->
  Forall (fun p => local (snd p)) found ->
  success (Forall (fun p => local (snd p))) (phi_worklist fuel pending phis users found).
Proof.
  revert pending phis users found. induction fuel as [|fuel IH]; intros pending phis users found M A; [exact I|].
  destruct pending as [|d rest]; [exact A|]. cbn [phi_worklist].
  destruct (nm_find d phis) as [vs|] eqn:F; [|now apply IH]. cbn [option_map].
  destruct (sort _ _) as [|v [|]] eqn:S; try now apply IH.
  assert (V : local v).
  { apply (proj1 (Forall_forall _ _) (M _ _ F)).
    assert (In v (sort term_compare (filter (fun v => negb (term_eqb v (tmp d))) vs))) by (rewrite S; now left).
    apply (proj1 (OrderNames.names_present _ _)) in H. now apply filter_In in H as [H _]. }
  apply IH; [|now constructor].
  eapply folded with (P:=fun _ => True).
  - intros m u G _. destruct (nm_find u m) eqn:U; [|exact G]. apply add; [exact G|].
    apply Forall_map. eapply Forall_impl; [|exact (G _ _ U)]. cbn. intros x X. destruct (term_eqb _ _); assumption.
  - apply Forall_forall; auto.
  - intros k x E. rewrite nm_find_remove in E. destruct (name_eqb _ _); [discriminate|exact (M _ _ E)].
Qed.

Lemma operand reps v w n : table local reps -> value_reps reps v = Some w -> dvalue w = Some (Global n) -> v = w.
Proof.
  intros M E G. destruct v as [| |f [|x [|]]|]; try discriminate. cbn [value_reps] in E.
  destruct (String.eqb f "tmp"); [|destruct (_ || _) in E; congruence].
  destruct (nm_find x reps) eqn:T; [|congruence]. injection E as ->. now apply (M _ _ T n) in G.
Qed.

Lemma instruction N reps i j : table local reps -> original N i -> inst_reps reps i = Some j -> original N j.
Proof.
  intros M I E. destruct i as [a| |f args|]; try discriminate.
  { cbn [inst_reps] in E. destruct (String.eqb a "fence"); [now injection E as <- |discriminate]. }
  cbn [inst_reps] in E. destruct (String.eqb f "loc"); [destruct (arity _ _); [now injection E as <- |discriminate]|].
  destruct (String.eqb f "let") eqn:L.
  - apply String.eqb_eq in L. subst f. destruct args as [|d [|k [|o [|[| | |vs] [|]]]]]; try discriminate.
    destruct (map_option (value_reps reps) vs) as [ws|] eqn:W; [|discriminate]. injection E as <-.
    intros x n G. pose proof G as Keep. cbn [dinst] in G. destruct (dtmp d), (dclass k), (dop o); try discriminate.
    destruct (map_option dvalue ws) as [vals|] eqn:D; [|discriminate]. injection G as _ _ _ ->.
    destruct ws as [|w [|w' ws]]; cbn [map_option] in D; try discriminate;
      repeat match type of D with context [dvalue ?y] => destruct (dvalue y) eqn:? end; try discriminate.
    2: destruct (map_option dvalue ws); discriminate.
    injection D as ->. destruct vs as [|v [|v' vs]]; cbn [map_option] in W; try discriminate;
      repeat match type of W with context [value_reps reps ?y] => destruct (value_reps reps y) eqn:? end; try discriminate.
    2: destruct (map_option _ vs); discriminate.
    injection W as ->. assert (v = w) by (eapply operand; eassumption). subst. now apply (I x n).
  - repeat match type of E with
    | (if ?b then _ else _) = _ => destruct b eqn:?; try discriminate
    | (match ?v with _ => _ end) = _ => destruct v; try discriminate
    end; injection E as <-; intros x n G;
      try match goal with H : (_ || _) = true |- _ => apply orb_true_iff in H as [H|H] end;
      match goal with H : String.eqb f _ = true |- _ => apply String.eqb_eq in H; subst f end;
      cbn [dinst] in G; repeat match type of G with (match ?v with _ => _ end) = _ => destruct v end; discriminate.
Qed.

Definition holds (P : term -> Prop) b := Forall P (tb_insts b).

(** Both rounds of substitution use the same instruction rewriter.
    A property that survives one substitution therefore survives the
    simplification of phis as well. *)
Section Substitution.
Variable test : term -> Prop.
Hypothesis step : forall reps i j, table local reps -> test i -> inst_reps reps i = Some j -> test j.

Lemma replace reps bs ys : table local reps -> Forall (holds test) bs ->
  map_option (reps_block reps) bs = Some ys -> Forall (holds test) ys.
Proof.
  intros R A E. refine (mapped _ _ _ _ _ _ A E). intros b y H B. unfold reps_block in B.
  destruct (map_option _ (filter _ (tb_phis b))); [|discriminate].
  destruct (map_option _ (filter _ (tb_insts b))) eqn:I; [|discriminate].
  destruct (jump_reps _ _); [|discriminate]. injection B as <-.
  exact (mapped _ _ _ _ _ (fun i j => step reps i j R) (filtered _ _ _ H) I).
Qed.

Lemma trivial classes reach bs ys : Forall (holds test) bs ->
  trivial_phis classes reach bs = Some ys -> Forall (holds test) ys.
Proof.
  intros A E. unfold trivial_phis in E.
  match type of E with context [phi_worklist ?f ?p (nm_of_list ?ps) ?u []] =>
    assert (T : table (Forall local) (nm_of_list ps));
    [|pose proof (work f p _ u [] T (Forall_nil _)) as H;
      destruct (phi_worklist f p _ u []) as [found|]; [|discriminate]] end.
  - apply build, Forall_flat_map, Forall_forall. intros b _. destruct (nm_mem _ _); [|constructor].
    apply Forall_flat_map, Forall_forall. intros i _.
    destruct i as [| |f [|d [|k [|[| | |args] [|]]]]|]; try constructor.
    destruct (String.eqb f "phi"), (tmp_name d) as [|x [|]]; try constructor.
    destruct (map_option _ args) eqn:M; constructor; [|constructor].
    refine (mapped (fun _ => True) local _ _ _ _ _ M); [|apply Forall_forall; auto].
    intros a v _ V. destruct (pair_parts a); [eapply value; exact V|discriminate].
  - destruct (chain_reps _) eqn:C; [|discriminate]. refine (replace _ _ _ _ A E).
    eapply chains; [|exact C]. eapply Permutation_Forall; [apply Permutation_sym, CheckRenewProof.msort_perm|exact H].
Qed.

Lemma copies filc params bs ys : Forall (holds test) bs ->
  copy_blocks filc params bs = Some ys -> Forall (holds test) ys.
Proof.
  intros A E. unfold copy_blocks in E. destruct (calls_setjmp bs); [now injection E as <- |].
  destruct (term_cfg bs); [|discriminate]. destruct (cfg_idoms _); [|discriminate].
  destruct (negb _); [now injection E as <- |]. destruct (chain_reps _) eqn:C; [|discriminate].
  destruct (map_option _ bs) eqn:M; [|discriminate]. refine (trivial _ _ _ _ (replace _ _ _ _ A M) E).
  eapply chains; [|exact C]. apply Forall_flat_map, Forall_forall. intros b _.
  destruct (nm_mem _ _); [|constructor]. apply Forall_flat_map, Forall_forall. intros i _.
  destruct i as [| |f [|d [|k [|o [|[| | |[|src [|]]] [|]]]]]|]; try constructor.
  destruct (_ && _), (tmp_name d) as [|x [|]]; try constructor.
  destruct (copy_value _ _ _) eqn:V; constructor; [eapply value; exact V|constructor].
Qed.
End Substitution.

(** A pass can return the entire module unchanged. Otherwise it
    removes locations and transforms only the blocks of functions. *)
Lemma pass N P (transform : bool -> list term -> list tblock -> option (list tblock)) src dst :
  (forall filc ps bs ys, Forall (holds P) bs -> transform filc ps bs = Some ys -> Forall (holds P) ys) ->
  source N P src -> pass_module transform src = Some dst -> source N P dst.
Proof.
  intros Step H E. destruct src as [| |f [|[| | |items] [|]]|]; try discriminate.
  cbn [pass_module] in E. destruct (negb _); [discriminate|]. destruct (_ || _); [now injection E as <- |].
  destruct (map_option _ _) eqn:M; [|discriminate]. injection E as <-.
  refine (mapped _ _ _ _ _ _ (filtered _ _ _ H) M). intros i j I J.
  destruct i as [| |g xs|]; try discriminate. destruct (String.eqb g "func") eqn:F.
  - destruct xs as [|n [|lk [|r [|[| | |ps] [|[| | |bs] [|]]]]]]; try discriminate.
    destruct (I F) as [Name B]. destruct (map_option term_block bs) eqn:D; [|discriminate].
    destruct (transform _ _ _) eqn:T; [|discriminate]. injection J as <-. intros _. split; [exact Name|].
    apply Forall_map. refine (Step _ _ _ _ _ T). apply Forall_map.
    refine (mapped _ _ _ _ _ _ B D). intros b y Y R.
    destruct b as [| |h [|lab [|[| | |ph] [|[| | |ins] [|jump [|]]]]]|]; try discriminate.
    cbn [term_block] in R. destruct (String.eqb h "block"); [|discriminate]. injection R as <-. apply filtered. exact Y.
  - destruct (String.eqb g "data"); [|destruct (String.eqb g "alias"); [|discriminate]];
      destruct (arity _ _); [now injection J as <- |discriminate|now injection J as <- |discriminate].
Qed.

(** Substitution can change the arguments of a let instruction, but
    it leaves the operator in place. *)
Lemma unstaged_inst reps i j : table local reps -> unstaged i -> inst_reps reps i = Some j -> unstaged j.
Proof.
  intros _ H E. destruct i as [a| |f args|]; try discriminate.
  { cbn [inst_reps] in E. destruct (String.eqb a "fence"); [now injection E as <- |discriminate]. }
  cbn [inst_reps] in E. destruct (String.eqb f "loc"); [destruct (arity _ _); [now injection E as <- |discriminate]|].
  destruct (String.eqb f "let") eqn:L.
  - apply String.eqb_eq in L. subst f. destruct args as [|d [|k [|o [|[| | |vs] [|]]]]]; try discriminate.
    destruct (map_option _ vs); [|discriminate]. injection E as <-. exact H.
  - repeat match type of E with
    | (if ?b then _ else _) = _ => destruct b eqn:?; try discriminate
    | (match ?v with _ => _ end) = _ => destruct v; try discriminate
    end; injection E as <-;
      try match goal with H : (_ || _) = true |- _ => apply orb_true_iff in H as [H|H] end;
      match goal with H : String.eqb f _ = true |- _ => apply String.eqb_eq in H; subst f end; exact I.
Qed.

Theorem unstaged_copy N src dst : source N unstaged src -> copy_module src = Some dst -> source N unstaged dst.
Proof. exact (pass N _ _ src dst (copies unstaged unstaged_inst)). Qed.

(** A function can check the address of a local object, but it cannot
    pass that address to another function. We follow the [[capability]]
    of every pointer through the IR to show why the distinction holds
    even after a call suspends the current frame. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Dominance Sites Walk Invariant Identity Steps Evidence ExternalCalls ExternalMachine Single.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedCuts LocatedSharedCaps LocatedBindings LocatedMemory LocatedResult OpenIR.
From Backend Require Amd64AllocatedClasses.
Import ListNotations.
Local Open Scope Z_scope.

Section WithMarks.
(** We can check that every pointer names a registered object without
    tracking its read-only flag. To check both properties, we ask the
    mark to match the flag that the pointer carries. *)
Variable mark : oid -> bool -> Prop.

Definition registered_cap m (allowed : kind -> Prop) c :=
  match c with
  | Obj i => exists r, object_region i (m_regions m) = Some r /\ allowed (r_kind r) /\ mark i false
  | Ro i => exists r, object_region i (m_regions m) = Some r /\ allowed (r_kind r) /\ mark i true
  | _ => True
  end.
Definition ordinary m := registered_cap m (fun k => k <> Stack).
Definition sources_ok ge xs m :=
  (forall p, In p (map snd (ge_globals ge)) -> registered_cap m (eq GlobalData) (ptr_cap p)) /\
  (forall a, ordinary m (m_aux m a)) /\
  (forall p, In (WPtr p) xs -> ordinary m (ptr_cap p)).

Lemma offered_ordinary ge xs m c : sources_ok ge xs m ->
  supplied xs (map snd (ge_globals ge)) m c -> ordinary m c.
Proof.
  intros (G & A & X) H. destruct H as [p I|p I|c a H Read]; auto.
  specialize (G p I). unfold ordinary,registered_cap in *. destruct (ptr_cap p); auto;
    destruct G as (r & At & Eq & Flag); exists r; repeat split; congruence.
Qed.
Lemma transport m t allowed c : persists m t -> registered_cap m allowed c -> registered_cap t allowed c.
Proof.
  intros P. destruct c; simpl; auto; intros (r & At & Kind);
    destruct (P _ _ At) as [Same|Dead].
  all: eexists; split; [eassumption|exact Kind].
Qed.
Definition clean m x := match x with WPtr p => ordinary m (ptr_cap p) | _ => True end.

(** A [[temporary]] of class A records a checked address. Only these
    temporaries may hold pointers to stack objects. The validator
    excludes them from arguments, returns and values stored in memory. *)
Definition safe_env f m (e : env) := forall n p, lookup n e = Some (WPtr p) ->
  In (n,A) (temp_defs f) \/ ordinary m (ptr_cap p).
Definition safe_frame m fr := safe_env (fr_fn fr) m (fr_env fr) /\
  match fr_at fr with Snapshot xs _ => Forall (clean m) xs | _ => True end.
Definition sources_state ge c := sources_ok ge [] (c_mem c) /\ safe_frame (c_mem c) (c_frame c) /\
  Forall (fun saved => safe_env (fr_fn (fst saved)) (c_mem c) (fr_env (fst saved))) (c_callers c).

Lemma clean_put f m e d x : safe_env f m e -> In (d,A) (temp_defs f) \/ clean m x ->
  safe_env f m (put d x e).
Proof.
  intros Old New n p. rewrite lookup_put_name. destruct (name_eqb n d) eqn:E; [|apply Old].
  apply name_eqb_true in E. subst n. now intros [= ->].
Qed.

Lemma clean_value md ge f m e k v x : valid md = Some true -> In (IFunc f) md -> safe_env f m e ->
  k <> A -> valid_use (temp_defs f) k v = true -> value_x ge e k v = Some x -> clean m x.
Proof.
  intros V M Safe NotA Use Eval. destruct v as [n|z|s]; cbn [valid_use] in Use; try discriminate.
  - destruct (lookup n (temp_defs f)) as [j|] eqn:J; [|discriminate].
    destruct (lookup_some_in _ _ _ _ J) as (u & Eq & Decl). apply name_eqb_true in Eq. subst u.
    cbn [value_x] in Eval. destruct (lookup n e) as [[a|p|c size]|] eqn:Found; try discriminate.
    + destruct k; try discriminate; injection Eval as <-; exact I.
    + destruct (Safe _ _ Found) as [Proof|Good].
      * pose proof (unique_class _ _ _ _ (valid_temp_names _ _ V M) Decl Proof) as E. subst j.
        destruct k; try discriminate; contradiction.
      * destruct k; try discriminate; injection Eval as <-; exact Good.
    + destruct k; try discriminate; injection Eval as <-; exact I.
  - destruct k; try discriminate; injection Eval as <-; exact I.
Qed.

Lemma clean_args md ge f m e args xs : valid md = Some true -> In (IFunc f) md -> safe_env f m e ->
  forallb (fun a => negb (proof_class (arg_class a))) args = true ->
  forallb (fun a => valid_use (temp_defs f) (arg_class a) (arg_value a)) args = true ->
  map_option (arg_x ge e) args = Some xs -> Forall (clean m) xs.
Proof.
  intros V M E. revert xs. induction args as [|[k v] args IH]; intros xs P U X.
  - injection X as <-. constructor.
  - apply andb_true_iff in P as [P Ps]. apply andb_true_iff in U as [U Us].
    cbn [map_option arg_x] in X. destruct (value_x ge e k v) eqn:Y; [|discriminate].
    destruct (map_option _ _) eqn:Rest; [|discriminate]. injection X as <-. constructor.
    + eapply (clean_value _ _ _ _ _ k v); [exact V|exact M|exact E| |exact U|exact Y]. intro Bad. subst k. discriminate.
    + exact (IH _ Ps Us eq_refl).
Qed.
Lemma site_sources md ge c site xs : valid md = Some true -> state_form md c -> sources_state ge c ->
  open_site ge c site -> map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
  sources_ok ge xs (c_mem c).
Proof.
  intros V (_ & M & _ & D & R & _) ((G & Aux & _) & (Env & _) & _) Site X.
  destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind). rewrite At in R.
  inversion R as [| |b k ins Found Reach K Bound Scope]; subst.
  pose proof (proj1 (find_block_in _ _ _ Found)) as B.
  pose proof (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))) as I.
  pose proof (proj1 (proj2 (block_checks _ _ _ V M B))) as U.
  apply forallb_forall with (x:=i) in U; auto.
  pose proof (proj1 (restrictions _ _ V M)) as P. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=b) in P; auto. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=i) in P; auto.
  split; [exact G|]. split; [exact Aux|]. intros p Member.
  assert (Good : Forall (clean (c_mem c)) xs).
  { destruct Kind as [->|[q ->]]; apply andb_true_iff in P as [_ P]; apply andb_true_iff in U as [_ U];
      exact (clean_args _ _ _ _ _ _ _ V M Env P U X). }
  exact (proj1 (Forall_forall _ _) Good _ Member).
Qed.

Lemma safe_later f m t e : persists m t -> safe_env f m e -> safe_env f t e.
Proof.
  intros P E n p X. destruct (E _ _ X) as [A|Old]; [now left|right]. exact (transport _ _ _ _ P Old).
Qed.

Lemma clean_cast m k x y : clean m x -> word_at_class k x = Some y -> clean m y.
Proof. destruct x,k; intros Old X; try discriminate; injection X as <-; exact Old. Qed.

Lemma clean_result f m r o ys e t : safe_env f m e -> result_packet r o ys -> Forall (clean m) ys ->
  returned_env r o e = Some t -> safe_env f m t.
Proof.
  intros E Packet Good Bind. destruct r as [|d k|ds],o; try contradiction.
  - now injection Bind as <-.
  - destruct Packet as [-> _]. inversion Good; subst. cbn [returned_env] in Bind.
    destruct (word_at_class _ _) eqn:X; [|discriminate]. injection Bind as <-.
    apply clean_put; auto. right. eapply clean_cast; eassumption.
  - destruct Packet as [-> _]. cbn [returned_env] in Bind. destruct (negb _); [discriminate|].
    revert xs Good e E Bind. induction ds as [|[d k] ds IH]; intros [|x xs] Good e E Bind;
      try now injection Bind as <-.
    inversion Good; subst. cbn [combine fold_left fst snd] in Bind. destruct (word_at_class k x) eqn:X.
    + eapply IH; [eassumption| |exact Bind]. apply clean_put; auto. right. eapply clean_cast; eassumption.
    + clear - Bind. revert Bind. generalize (combine ds xs). induction l; cbn; auto; discriminate.
Qed.


(** ## Memory operations

    A pointer store writes a [[capability]] alongside the address. We
    check that a load can recover only a capability that the store
    could put there. *)
Definition clean_aux m := forall a, ordinary m (m_aux m a).

Lemma clean_store m a p es t : clean_aux m -> ordinary m (ptr_cap p) ->
  pointer_store_effects a p m es = Some t -> clean_aux t.
Proof.
  unfold pointer_store_effects. revert m. induction es as [|op es IH]; intros m M Ptr E.
  - now injection E as <-.
  - cbn [fold_left] in E. destruct op; cbn [pointer_store_effect] in E;
      try solve [eapply IH; [| |exact E]; [|exact Ptr]; intro b; cbn [store_aux store_atomic m_aux];
                 try destruct (b =? a); first [exact Ptr|apply M]].
    all: clear IH; induction es; [discriminate|exact (IHes E)].
Qed.

Lemma clean_load m a p es : clean_aux m -> pointer_load_effects m a es = Some p -> ordinary m (ptr_cap p).
Proof.
  intros M. unfold pointer_load_effects.
  assert (B : ordinary m CNone /\ ordinary m (ptr_cap (mkPtr 0 CNone))) by now split.
  revert B. generalize (mkPtr 0 CNone). generalize CNone.
  induction es as [|op es IH]; intros c x [C X] E.
  - injection E as <-. exact X.
  - cbn [fold_left] in E. destruct op; cbn [pointer_load_effect] in E;
      try solve [eapply IH; [|exact E]; split; first [exact C|exact X|apply M]].
    all: clear IH; induction es; [discriminate|exact (IHes E)].
Qed.

Lemma clean_stored w m a c x r t : clean_aux m -> clean m x ->
  store_res w m a c x = Some (r,t) -> clean_aux t.
Proof.
  intros M X E. destruct w,x; cbn [store_res] in E; try discriminate;
    destruct (access_res _ _ _ _ _ _) as [[]|]; try discriminate;
    injection E as <- <-; try exact M.
  intro b. cbn [store_aux m_aux]. destruct (b =? a); [exact X|apply M].
Qed.

Lemma clean_cas t k m a c e n x u : clean_aux m -> clean m n ->
  cas_res t k m a c e n = Some (RVal x,u) -> clean_aux u /\ clean m x.
Proof.
  intros M N E. unfold cas_res,extended in E. cases E; injection E as <- <-;
    split; try exact M; try exact I; try apply M.
  1: intro b; cbn [store_atomic m_aux]; destruct (b =? a); [exact N|apply M].
  all: destruct (modulus k); try discriminate;
    match goal with H : Some (WInt _) = Some _ |- _ => injection H as <-; exact I end.
Qed.

Lemma clean_va k p m x u : clean_aux m -> va_arg_res k p m = Some (RVal x,u) -> clean_aux u /\ clean m x.
Proof.
  intros M E. unfold va_arg_res in E.
  destruct (access_res _ _ _ _ _ _) as [[]|]; try discriminate.
  destruct (va_cell k) as [[step align]|]; [|discriminate].
  destruct (class_width _) as [w|]; [|discriminate].
  destruct (access_res _ _ _ _ _ _) as [[]|]; try discriminate.
  destruct (store_res _ _ _ _ _) as [[[] t]|] eqn:S; try discriminate.
  pose proof (clean_stored _ _ _ _ (WInt _) _ _ M I S) as After.
  generalize dependent x. match goal with |- context [aux_at t ?a] => generalize a end.
  intros a x E. destruct k; injection E as <- <-; split; try exact After; try exact I.
  eapply transport; [apply persists_same; symmetry; eapply store_res_regions; exact S|apply After].
Qed.

Definition operand m k x := k <> A -> clean m x.

Lemma clean_operands md ge f m e cs vs xs : valid md = Some true -> In (IFunc f) md -> safe_env f m e ->
  forallb (fun cv => valid_use (temp_defs f) (fst cv) (snd cv)) (combine cs vs) = true ->
  map2_option (value_x ge e) cs vs = Some xs -> Forall2 (operand m) cs xs.
Proof.
  intros V F B. revert vs xs. induction cs as [|k cs IH]; intros [|v vs] xs U E; try discriminate.
  - injection E as <-. constructor.
  - apply andb_true_iff in U as [U T]. cbn [map2_option] in E. cases E. injection E as <-.
    constructor; [intro N; eapply clean_value; eassumption|eapply IH; eassumption].
Qed.

Lemma clean_operation m o k xs cs x t : clean_aux m -> op_result_ok o k = true ->
  op_arg_classes o k = Some cs -> Forall2 (operand m) cs xs -> form k x ->
  op_res o k xs m = Some (OpRes (RVal x) t) -> clean_aux t /\ operand m k x.
Proof.
  intros M Ok C Args Form E.
  assert (Plain : k <> P -> k <> F -> operand m k x) by (intros NP NF NA; destruct k,x; first [exact I|contradiction]).
  destruct o; unfold op_res, op_res_int, float_integer in E; cases E; inversion E; subst;
    try solve [split; [exact M|first [intro; exact I|apply Plain; intro Bad; subst; discriminate]]].
  all: try solve [split; [exact M|]; destruct k; try discriminate; try solve [apply Plain; discriminate];
    injection C as <-; unfold additive_res in Heqo0; cases Heqo0; injection Heqo0 as <-; inversion Args; subst; assumption].
  - split; [exact M|]. injection C as <-. unfold alu in Heqo0. cases Heqo0. injection Heqo0 as <-. inversion Args; subst; assumption.
  - split; [exact M|]. unfold alu in Heqo. cases Heqo. injection Heqo as <-. intro. exact I.
  - split; [exact M|]. apply Plain; intro; subst; destruct k0; discriminate.
  - split; [exact M|]. apply Plain; intro; subst; destruct t0; discriminate.
  - split; [exact M|]. apply Plain; intro; subst; destruct t0; discriminate.
  - split; [exact M|]. intro. exact (clean_load _ _ _ _ M Heqo0).
  - destruct p0 as [[u| |] t]; cbn in *; try discriminate. injection H0 as <-. injection C as <-.
    assert (N : clean m w1).
    { repeat match goal with H : Forall2 _ (_::_) _ |- _ => inversion H; subst; clear H end.
      apply (ltac:(assumption) : operand m k w1). intro Bad. subst k. destruct t0; discriminate. }
    destruct (clean_cas _ _ _ _ _ _ _ _ _ M N Heqo); split; [assumption|now intro].
  - destruct p0 as [[u| |] t]; cbn in *; try discriminate. injection E as <-.
    destruct (clean_va _ _ _ _ _ M Heqo); split; [assumption|now intro].
  - destruct p0 as [r t]. split; [eapply clean_stored; [exact M| |exact Heqo]; exact I|apply Plain; discriminate].
Qed.

Lemma clean_let ge fr m d k o args e ls t : valid (ge_module ge) = Some true -> In (IFunc (fr_fn fr)) (ge_module ge) ->
  canonical_memory m -> bindings (fr_fn fr) (fr_env fr) -> sources_ok ge [] m -> safe_env (fr_fn fr) m (fr_env fr) ->
  In (d,k) (temp_defs (fr_fn fr)) -> valid_inst (ge_module ge) (temp_defs (fr_fn fr)) (Let d k o args) = true ->
  inst_step ge fr m (Let d k o args) = Some (IContinue e ls t) ->
  persists m t /\ clean_aux t /\ safe_env (fr_fn fr) t e.
Proof.
  intros V Member Canon B Good Env Def U E. pose proof (proj1 (proj2 Good)) as M.
  destruct (special_let o) eqn:S.
  - destruct o; try discriminate S; unfold inst_step, bind_res, checked_res in E; cases E; inversion E; subst.
    all: split; [apply persists_refl|split; [exact M|apply clean_put; [exact Env|]]]; try now left.
    + right. destruct r; try discriminate. injection Heqr0 as <-. unfold function_check_res in Heqo0.
      destruct p as [a c]. destruct c; try discriminate; exact I.
    + right. destruct (Env _ _ Heqo) as [Bad|Y]; [|exact Y].
      discriminate (Amd64AllocatedClasses.validated_name _ _ _ _ V Member Bad).
  - rewrite (inst_step_let _ _ _ _ _ _ _ S) in E. destruct (op_arg_classes _ _) as [cs|] eqn:C; [|discriminate].
    destruct (let_checks _ _ _ _ _ _ _ U C) as [OK [(-> & -> & s & ->)|A]].
    + injection C as <-. cbn [op_arg_classes map2_option value_x] in E.
      destruct (lookup _ _) eqn:X; injection E as <- _ <-.
      all: split; [apply persists_refl|split; [exact M|apply clean_put; [exact Env|right]]].
      * destruct (lookup_some_in _ _ _ _ X) as (u & T & K). eapply offered_ordinary; [exact Good|].
        apply global_cap. now apply in_map with (f:=@snd name ptr) in K.
      * exact I.
    + cbv beta iota zeta in E. destruct (map2_option _ _ _) eqn:X; [|discriminate].
      destruct (op_res _ _ _ _) as [[[x| |] m1| |]|] eqn:Y; try discriminate. injection E as <- _ <-.
      pose proof (result_form _ _ _ _ _ _ _ Canon OK C (uses_form _ _ _ _ _ _ B A X) Y) as F.
      pose proof (persists_same _ _ (op_res_regions _ _ _ _ _ _ Y)) as Later.
      destruct (clean_operation _ _ _ _ _ _ _ M OK C (clean_operands _ _ _ _ _ _ _ _ V Member Env A X) F Y) as [Aux Value].
      split; [exact Later|]. split; [exact Aux|]. apply clean_put; [exact (safe_later _ _ _ _ Later Env)|].
      destruct k; try now left. all: right; specialize (Value ltac:(discriminate)); destruct x; try exact I; exact (transport _ _ _ _ Later Value).
Qed.

(** Even an indirect call to free converts its argument to a pointer
    before it reaches the deallocator. We need no equation for other
    kinds of words. *)
Definition deallocator ge := forall p m, ge_free ge (WPtr p) m = free_res (WPtr p) m.

Lemma clean_free ge x m r t : deallocator ge -> form P x -> clean_aux m -> ge_free ge x m = Some (r,t) ->
  persists m t /\ clean_aux t.
Proof.
  intros Free F M E. destruct x; try contradiction. rewrite Free in E.
  assert (Later : persists m t).
  { apply lifetime_ids_persists; [exact (free_res_lifetime _ _ _ _ E)|].
    intros i reg At. pose proof (free_res_keeps_ids _ _ _ _ E i ltac:(congruence)) as Found.
    destruct (object_region i (m_regions t)); [eauto|contradiction]. }
  split; [exact Later|]. intro a. destruct (free_res_frees _ _ _ _ E) as [->|(_ & _ & _ & _ & _ & _ & _ & Aux)];
    [apply M|rewrite Aux; exact (transport _ _ _ _ Later (M a))].
Qed.

Lemma indirect_release ge g r args xs f m e ls v ls' t : deallocator ge ->
  Forall2 form (map arg_class args) xs -> safe_env f m e -> clean_aux m ->
  indirect_free ge g r args xs e ls m = Some (IContinue v ls' t) ->
  persists m t /\ clean_aux t /\ safe_env f t v.
Proof.
  intros Free Args Env Aux. unfold indirect_free. intro H. cases H.
  match goal with C : indirect_call_conv _ _ _ _ = Some _ |- _ =>
    unfold indirect_call_conv in C; destruct (Nat.ltb _ _) eqn:Len; [discriminate|];
    destruct (map2_option _ _ _) eqn:Map; [|discriminate]; injection C as -> <- end.
  match goal with R : map2_option _ _ _ = Some ?ys |- _ =>
    assert (Y : Forall2 form (map fst (fn_params (free_signature g))) ys) by
      (eapply convert_words; [exact Args|rewrite length_map with (f:=arg_class); now apply Nat.ltb_ge|rewrite firstn_map; exact R]) end.
  inversion Y; subst.
  match goal with X : ge_free _ _ _ = Some _ |- _ =>
    destruct (clean_free _ _ _ _ _ Free ltac:(eassumption) Aux X) as [Later After] end.
  pose proof (safe_later _ _ _ _ Later Env) as Still.
  destruct (same_words _ []); destruct r as [|d k|[|[d k] [|z zs]]]; try destruct k;
    cbn in H; try discriminate H; injection H as <- <- <-; split; try assumption.
  all: split; [assumption|first [assumption|apply clean_put; [exact Still|right; exact I]]].
Qed.

Lemma clean_continue ge fr m i e ls t : valid (ge_module ge) = Some true -> In (IFunc (fr_fn fr)) (ge_module ge) ->
  deallocator ge -> canonical_memory m -> bindings (fr_fn fr) (fr_env fr) -> sources_ok ge [] m -> safe_env (fr_fn fr) m (fr_env fr) ->
  incl (inst_temp_defs i) (temp_defs (fr_fn fr)) -> valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true ->
  inst_step ge fr m i = Some (IContinue e ls t) -> persists m t /\ clean_aux t /\ safe_env (fr_fn fr) t e.
Proof.
  intros V Member Free Canon B Good Env Def U E. pose proof (proj1 (proj2 Good)) as M. destruct i.
  { eapply clean_let; try eassumption. apply Def. now left. }
  { apply andb_true_iff in U as [_ Lower]. unfold inst_step,flight_cap in E. cases E; inversion E; subst.
    all: split; [apply persists_refl|]. split; [exact M|]. apply clean_put; [exact Env|right].
    destruct lower as [|v]; [injection Heqo2 as <-; exact I|].
    destruct (value_x ge (fr_env fr) P v) as [[|p|]|] eqn:X; try discriminate. injection Heqo2 as <-.
    exact (clean_value _ _ _ _ _ P _ _ V Member Env ltac:(discriminate) Lower X). }
  { unfold inst_step,store_out in E. cases E; inversion E; subst.
    match goal with H : store_res _ _ _ _ _ = Some _ |- _ =>
      pose proof (persists_same _ _ (store_res_regions _ _ _ _ _ _ _ H)) as Later end.
    split; [exact Later|]. split; [|exact (safe_later _ _ _ _ Later Env)].
    eapply clean_stored; [exact M| |eassumption].
    destruct w; try discriminate; apply andb_true_iff in U as [U _];
      match goal with H : width_value_class _ = Some _ |- _ => injection H as <- end;
      eapply clean_value; try eassumption; discriminate. }
  { apply andb_true_iff in U as [U _]. apply andb_true_iff in U as [_ U].
    unfold inst_step in E. cases E; inversion E; subst.
    match goal with H : pointer_store_effects _ _ _ _ = Some _ |- _ =>
      pose proof (persists_same _ _ (pointer_store_effects_regions _ _ _ _ _ H)) as Later end.
    split; [exact Later|]. split; [|exact (safe_later _ _ _ _ Later Env)].
    eapply clean_store; [exact M| |eassumption].
    match goal with H : value_x _ _ P _ = Some (WPtr ?p) |- _ => exact (clean_value _ _ _ _ _ P _ _ V Member Env ltac:(discriminate) U H) end. }
  { destruct callee; try discriminate. apply andb_true_iff in U as [_ Uses].
    unfold inst_step,external_call in E. cases E; inversion E; subst.
    match goal with H : map_option _ _ = Some _ |- _ => pose proof (arguments_form _ _ _ _ _ B Uses H) as Typed end.
    inversion Typed; subst.
    match goal with X : ge_free _ _ _ = Some _ |- _ => destruct (clean_free _ _ _ _ _ Free ltac:(eassumption) M X) as [Later After] end.
    exact (conj Later (conj After (safe_later _ _ _ _ Later Env))). }
  { apply andb_true_iff in U as [_ Uses]. unfold inst_step in E. cases E.
    eapply indirect_release; [exact Free| |exact Env|exact M|exact E]. eapply arguments_form; eassumption. }
  all: unfold inst_step in E; cases E; inversion E; subst; exact (conj (persists_refl _) (conj M Env)).
Qed.

(** ## Calls and returns

    An indirect call can change the classes of its arguments and results.
    We follow each pointer through the conversion, including the copy
    that a variadic function keeps in its argument snapshot. *)

Lemma clean_generic m a b x y : clean m x -> generic_word a b x = Some y -> clean m y.
Proof. destruct a,b,x; intros X H; try discriminate; injection H as <-; first [exact X|exact I]. Qed.

Lemma clean_map m T (f : T -> word -> option word) ts xs ys :
  (forall a x y, clean m x -> f a x = Some y -> clean m y) -> Forall (clean m) xs ->
  map2_option f ts xs = Some ys -> Forall (clean m) ys.
Proof.
  intros Good Old. revert ts ys. induction Old as [|x xs X Old IHOld]; intros [|a ts] ys H; try discriminate.
  - injection H as <-. constructor.
  - cbn [map2_option] in H. cases H. injection H as <-. constructor; [eapply Good|eapply IHOld]; eassumption.
Qed.

Lemma clean_first m n xs : Forall (clean m) xs -> Forall (clean m) (firstn n xs).
Proof. intro X. rewrite <- (firstn_skipn n xs) in X. now apply Forall_app in X as [X _]. Qed.

Lemma clean_packet m g xs ys fr : Forall (clean m) xs -> Forall (clean m) ys ->
  packet_frame g (xs,ys) = Some fr -> safe_frame m fr.
Proof.
  intros X Y E. unfold packet_frame in E. destruct (Nat.ltb _ _); [discriminate|].
  destruct (fn_blocks g); [discriminate|]. injection E as <-.
  split; [|cbn [fr_at]; destruct (variadic_func g); auto].
  cbn [fr_fn fr_env]. generalize (clean_first _ (length (fn_params g)) _ X).
  generalize (firstn (length (fn_params g)) xs). generalize (fn_params g).
  match goal with |- forall ps ws, _ -> safe_env _ _ (fold_left ?step _ _) =>
    enough (Fold : forall ps ws acc, Forall (clean m) ws -> safe_env g m acc ->
      safe_env g m (fold_left step (combine ps ws) acc)) by (intros; apply Fold; [assumption|intros n p; discriminate]) end.
  intro ps. induction ps as [|[k d] ps IH]; intros [|x ws] acc All Old; try exact Old.
  inversion All; subst. cbn [combine fold_left]. apply IH; [assumption|apply clean_put; auto].
Qed.

Definition passable i := match i with Call _ _ args | RawCall _ _ args =>
  forallb (fun a => negb (proof_class (arg_class a))) args = true | _ => True end.

Lemma clean_call ge fr m i g packet pd callee : valid (ge_module ge) = Some true ->
  In (IFunc (fr_fn fr)) (ge_module ge) -> safe_env (fr_fn fr) m (fr_env fr) -> passable i ->
  valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true -> inst_step ge fr m i = Some (ICall g packet pd) ->
  packet_frame g packet = Some callee -> safe_frame m callee.
Proof.
  intros V Member Env P U E.
  destruct (proj2 (inst_step_call_shape _ _ _ _ _ _ _ E)) as [(r & v & args & ->)|(r & v & args & ->)].
  - destruct v as [| |s]; try discriminate E. apply andb_true_iff in U as [_ Values]. cbn [inst_step] in E.
    destruct (map_option _ _) as [xs|] eqn:X; [|discriminate].
    destruct (find_fn _ _) as [[gf|n]|] eqn:F; [|discriminate|unfold external_call in E; cases E; discriminate].
    injection E as -> <- <-. apply clean_packet; exact (clean_args _ _ _ _ _ _ _ V Member Env P Values X).
  - apply andb_true_iff in U as [_ Values]. unfold inst_step,indirect_free,free_return in E. cases E. injection E as -> <- <-.
    match goal with H : map_option _ _ = Some _ |- _ => pose proof (clean_args _ _ _ _ _ _ _ V Member Env P Values H) as Good end.
    match goal with R : indirect_call_conv _ _ _ _ = Some _ |- _ => rename R into Conv end.
    unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _); [discriminate|].
    destruct (map2_option _ _ _) eqn:Map; [|discriminate]. injection Conv as <- <-.
    apply clean_packet; [|exact Good]. eapply clean_map; [|apply clean_first; exact Good|exact Map].
    intros a x' y H H0. exact (clean_generic _ (fst a) (snd a) _ _ H H0).
Qed.

Lemma clean_allocated m q b : clean_aux m -> clean_aux (allocated m q b).
Proof.
  intros M a. cbn [allocated m_aux]. destruct (_ && _)%bool; [exact I|].
  eapply transport; [apply allocated_persists|apply M].
Qed.

Lemma clean_new m q b ro : req_kind q <> Stack -> mark (new_id m b) ro ->
  ordinary (allocated m q b) (if ro then Ro (new_id m b) else Obj (new_id m b)).
Proof.
  intros K Flag. destruct ro; unfold ordinary,registered_cap; eexists.
  all: split; [cbn [allocated m_regions object_region r_id]; rewrite oid_eqb_refl; reflexivity|auto].
Qed.

Lemma clean_snapshot m a xs : clean_aux m -> Forall (clean m) xs -> clean_aux (snapshot_values xs a m).
Proof.
  revert m a. induction xs as [|[n|p|c size] xs IH]; intros m a M X; [exact M| | |]; inversion X; subst; cbn [snapshot_values].
  all: apply IH; try exact M; try assumption.
  intro b. cbn [store_aux m_aux]. destruct (b =? a); [assumption|apply M].
Qed.

Lemma clean_fresh ge fr m i q h b : mark (new_id m b) false -> valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true ->
  safe_env (fr_fn fr) m (fr_env fr) -> clean_aux m -> inst_step ge fr m i = Some (IFresh q h) ->
  let t := snd (h b) in persists m t /\ clean_aux t /\ safe_env (fr_fn fr) t (fst (fst (h b))).
Proof.
  intros Flag U Env M H. destruct (inst_step_fresh_shape _ _ _ _ _ _ H) as [(d & k & al & args & -> & _)|(? & ? & -> & _)].
  - rewrite (inst_step_let _ _ _ _ _ (Alloc al) args eq_refl) in H. cbv beta iota zeta in H.
    destruct (op_arg_classes _ _) as [cs|] eqn:C; [|discriminate].
    pose proof (proj1 (let_checks _ _ _ _ _ _ _ U C)) as OK. destruct k; try discriminate OK.
    destruct (map2_option _ _ _) as [xs|]; [|discriminate]. destruct xs as [|[n| |] [|x xs]]; try discriminate.
    cbn [op_res op_res_int] in H. destruct (max_allocation_size <? n); [discriminate|]. injection H as <- <-.
    split; [apply allocated_persists|]. split; [now apply clean_allocated|].
    apply clean_put; [eapply safe_later; [apply allocated_persists|exact Env]|right; apply (clean_new _ _ _ false); [discriminate|exact Flag]].
  - cbn [inst_step] in H. cases H. inversion H; subst. split; [apply allocated_persists|].
    split; [now apply clean_allocated|]. eapply safe_later; [apply allocated_persists|exact Env].
Qed.

Lemma clean_phis md f ge m b from e e' : valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  safe_env f m e -> phis_env ge (b_phis b) from e = Some e' -> safe_env f m e'.
Proof.
  intros V M Block B. pose proof (proj1 (block_checks _ _ _ V M Block)) as U.
  pose proof (proj1 (restrictions _ _ V M)) as P. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=b) in P; auto. apply andb_true_iff in P as [P _].
  unfold phis_env. destruct from as [p|]; [|destruct (b_phis b); [now intros [= <-]|discriminate]].
  remember (b_phis b) as ps. clear Heqps.
  match goal with |- fold_left ?step _ _ = _ -> _ =>
    enough (Fold : forall acc, safe_env f m acc -> fold_left step ps (Some acc) = Some e' ->
      safe_env f m e') by exact (Fold e B) end.
  revert U P. induction ps as [|[d k pairs] ps IH]; intros U P acc E H.
  - now injection H as <-.
  - cbn [fold_left] in H. destruct (lookup p pairs) as [v|] eqn:X; [|rewrite phis_fold_none in H; discriminate].
    destruct (value_x _ _ _ _) as [x|] eqn:Y; [|rewrite phis_fold_none in H; discriminate].
    apply andb_true_iff in U as [U Us]. apply andb_true_iff in U as [_ U]. apply andb_true_iff in P as [P Ps].
    destruct (lookup_some_in _ _ _ _ X) as (u & _ & K). apply forallb_forall with (x:=(u,v)) in U; auto.
    eapply IH; [exact Us|exact Ps| |exact H]. apply clean_put; [assumption|right].
    eapply (clean_value _ _ _ _ _ k v); [exact V|exact M|exact B| |exact U|exact Y]. intro Bad. subst. discriminate.
Qed.

(** A suspended caller has advanced past its call. It cannot resume
    at the instruction that constructs the initial argument snapshot. *)
Definition saved_points (cs : list (frame * pending)) := Forall (fun pair =>
  match fr_at (fst pair) with Snapshot _ _ => False | _ => True end) cs.
Definition safe_state ge c := sources_state ge c /\ saved_points (c_callers c).

Definition good_out m o := match o with
  | Ret x => clean m x | Rets xs | RetData xs => Forall (clean m) xs | RetVoid => True | _ => False end.

Lemma packed m xs : Forall (clean m) xs -> good_out m (words_outcome xs).
Proof. destruct xs as [|x [|y xs]]; intro H; [exact I|inversion H; assumption|exact H]. Qed.

Lemma converted m cw kw o v : good_out m o -> converted_outcome cw kw o = Some v -> good_out m v.
Proof.
  intro Good. unfold converted_outcome. destruct (fixed_packet kw o) as [ks u] eqn:Fixed.
  assert (U : good_out m u) by (destruct kw,o; injection Fixed as _ <-; first [exact I|exact Good]).
  destruct (outcome_words u) as [xs|] eqn:X; [|now intros [= <-]].
  assert (All : Forall (clean m) xs).
  { destruct u; try discriminate; try (injection X as <-; constructor; [exact U|constructor]);
      try (injection X as <-; constructor). destruct xs0 as [|a [|b zs]]; try discriminate. now injection X as <-. }
  destruct (_ || _)%bool; [discriminate|]. destruct (map2_option _ _ _) eqn:Map; [|discriminate].
  intros [= <-]. apply packed. eapply clean_map; [|apply clean_first; exact All|exact Map].
  intros a x y H Y. exact (clean_generic _ (fst a) (snd a) _ _ H Y).
Qed.

Lemma clean_returned f m e r o t : safe_env f m e -> good_out m o -> returned_env r o e = Some t -> safe_env f m t.
Proof.
  intros E Good Bind. destruct r as [|d k|ds],o; try discriminate; try now injection Bind as <-.
  - cbn [returned_env] in Bind. destruct (word_at_class _ _) eqn:X; [|discriminate]. injection Bind as <-.
    apply clean_put; [exact E|right]. exact (clean_cast _ _ _ _ Good X).
  - cbn [returned_env] in Bind. destruct (negb _); [discriminate|]. cbn [good_out] in Good.
    revert xs Good e E Bind. induction ds as [|[d k] ds IH]; intros [|x xs] Good e E Bind; try now injection Bind as <-.
    inversion Good; subst. cbn [combine fold_left fst snd] in Bind. destruct (word_at_class k x) eqn:X.
    + eapply IH; [eassumption| |exact Bind]. apply clean_put; [exact E|right]. eapply clean_cast; eassumption.
    + clear - Bind. revert Bind. generalize (combine ds xs). induction l; cbn; auto; discriminate.
Qed.

Lemma invalidated ls m t : invalidate_locals ls m = Some t -> m_aux t = m_aux m.
Proof.
  unfold invalidate_locals. revert m. induction ls as [|[x slot] ls IH]; intros m E.
  { now injection E as <-. }
  cbn [fold_left snd] in E. destruct slot; [|exact (IH _ E)].
  destruct (object_region _ _) as [r|]; try destruct (r_kind r); try destruct (r_life r);
    try destruct (replace_region _ _ _); try solve [exact (IH _ E)].
  all: clear IH; induction ls; [discriminate|exact (IHls E)].
Qed.

Lemma restore_sources ge c o d : safe_state ge c -> good_out (c_mem c) o -> return_step c o = Next d -> safe_state ge d.
Proof.
  intros (((G & A & _) & _ & Stack) & Points) Good E. unfold return_step in E. apply or_stuck_next in E.
  destruct (invalidate_locals _ _) as [m|] eqn:Inv; [|discriminate].
  pose proof (kept_ids_persists _ _ (invalidate_locals_kept _ _ _ Inv) (invalidate_locals_ids _ _ _ Inv)) as Later.
  destruct (c_callers c) as [|[fr pd] cs]; [discriminate|]. inversion Stack; subst. inversion Points; subst.
  assert (Finish : forall v e, good_out (c_mem c) v -> returned_env (pd_res pd) v (fr_env fr) = Some e ->
    safe_state ge (mkConfig (mkFrame (fr_fn fr) e (fr_locals fr) (fr_doomed fr) (fr_at fr)) cs m (c_fuel c))).
  { intros v e Out Bind. split; [|assumption]. split.
    - split; [intros p I; exact (transport _ _ _ _ Later (G p I))|]. split; [|contradiction].
      intro a. cbn [c_mem]. rewrite (invalidated _ _ _ Inv). exact (transport _ _ _ _ Later (A a)).
    - split.
      + split; [eapply safe_later; [exact Later|eapply clean_returned; [eassumption|exact Out|exact Bind]]|].
        cbn [fr_at fst c_frame] in *. destruct (fr_at fr); auto. contradiction.
      + eapply Forall_impl; [|exact H2]. intros [f p] S. exact (safe_later _ _ _ _ Later S). }
  destruct o; try contradiction.
  all: try (destruct (short_fixed _ _); [discriminate|]; destruct (pd_conv pd) as [[cw kw]|];
    [destruct (converted_outcome _ _ _) eqn:Y; [|discriminate]|]).
  all: try solve [destruct (returned_env _ _ _) eqn:B; [|discriminate]; injection E as <-;
    eapply Finish; [|exact B]; first [exact Good|eapply converted; eassumption]].
  destruct (Nat.ltb _ _); [discriminate|]. destruct (map2_option _ _ _) eqn:Y; [|discriminate].
  destruct (returned_env _ _ _) eqn:B; [|discriminate]. injection E as <-.
  eapply Finish; [apply packed|exact B]. eapply clean_map; [|apply clean_first; exact Good|exact Y].
  intros a x y H Z. exact (clean_generic _ P a _ _ H Z).
Qed.

Lemma clean_data m x xs : clean_aux m -> returned_data m x = Some (inl xs) -> Forall (clean m) xs.
Proof.
  intro M. assert (Read : forall n a, Forall (clean m) (data_words m a n)).
  { induction n; intro a; constructor; [exact (M a)|apply IHn]. }
  unfold returned_data. intro E. cases E; injection E as <-; auto; constructor.
Qed.

Lemma clean_jump md ge c d l j D : let f := fr_fn (c_frame c) in
  valid md = Some true -> In (IFunc f) md -> ready f D (Exec l [] j) ->
  safe_state ge c -> jump_step ge c l j = Next d -> safe_state ge d.
Proof.
  intros f V M R Safe H. pose proof Safe as [((G & Aux & Z) & [E _] & S) Pts].
  assert (J : valid_jump f (temp_defs f) j = true).
  { inversion R as [| |b k ins F]; subst l j. exact (proj2 (proj2 (block_checks _ _ _ V M (proj1 (find_block_in _ _ _ F))))). }
  assert (RetOK : match fn_ret f with
    | RClass k => any_class k = true
    | RTuple ks => forallb (fun k => existsb (class_eqb k) [L; P; Single; Double]) ks = true
    | _ => True end).
  { unfold valid, valid_items in V. destruct (existsb _ md); [discriminate|].
    injection V as V. apply andb_true_iff in V as [_ V]. apply forallb_forall with (x:=IFunc f) in V; auto.
    change (valid_func md f = true) in V. unfold valid_func in V.
    destruct (fn_blocks f) as [|b bs]; [discriminate|]. destruct (block_intervals _); [|discriminate].
    destruct (fn_ret f); repeat rewrite andb_true_iff in V; tauto. }
  assert (Edge : forall t, edge_step c l t = Next d -> safe_state ge d).
  { intros t X. rewrite (proj1 (InterpSingle.I.edge_step_next' _ _ _ _ X)). repeat split; assumption. }
  unfold jump_step in H. destruct (fr_doomed _), j; try discriminate;
    try solve [eapply Edge; exact H];
    try solve [apply or_stuck_next in H; destruct (value_x _ _ _ _) as [[n| |]|]; try discriminate; injection H as H; eapply Edge; exact H].
  - apply or_stuck_next in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
    + cbn [valid_jump] in J. rewrite T in J. destruct (value_x _ _ _ _) eqn:X; [|discriminate].
      injection H as H. eapply restore_sources; [exact Safe| |exact H]. cbn [good_out].
      eapply clean_value; [exact V|exact M|exact E| |exact J|exact X]. intro Bad. subst. discriminate.
    + destruct (value_x _ _ _ _); [|discriminate]. destruct (returned_data _ _) as [[xs|why]|] eqn:X; try discriminate.
      injection H as H. eapply restore_sources; [exact Safe| |exact H]. exact (clean_data _ _ _ Aux X).
  - apply or_stuck_next in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
    cbn [valid_jump] in J. rewrite T in J. apply andb_true_iff in J as [_ U].
    destruct (map2_option _ _ _) as [xs|] eqn:X; [|discriminate]. injection H as H.
    pose proof (clean_operands _ _ _ _ _ _ _ _ V M E U X) as A.
    eapply restore_sources; [exact Safe| |exact H]. clear - A RetOK.
    induction A; constructor. all: apply andb_true_iff in RetOK as [One Tail].
    + apply H. intro Bad. subst. discriminate.
    + exact (IHA Tail).
  - eapply restore_sources; [exact Safe| |exact H]. exact I.
Qed.

(** ## A single IR step

    What if a check fails but execution continues until the access
    that will report the fault? The [[doomed|doomed frame]] records
    the address in a temporary of class A. The caller cannot pass
    that temporary as a pointer argument. *)
Lemma deferred ge fr m i out od e ls t : doomed_result ge fr m i out = Some od ->
  fst od = IContinue e ls t -> out = IContinue e ls t \/
  exists d x, In (d,A) (inst_temp_defs i) /\ e = put d x (fr_env fr) /\ t = m.
Proof.
  intros H E. destruct (ahead_inst i) eqn:Ahead.
  - destruct i; try discriminate. destruct k; try discriminate. destruct o; try discriminate.
    destruct args as [|v [|w args]]; try discriminate.
    unfold doomed_result in H. destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left).
    + destruct why; try (injection H as <-; now left).
      destruct (value_x _ _ _ _) as [x|] eqn:X; [|discriminate]. injection H as <-. injection E as <- _ <-.
      right. exists d,x. split; [now left|auto].
    + destruct (fr_doomed fr), why; injection H as <-; discriminate.
  - rewrite (doomed_result_other _ _ _ _ _ Ahead) in H. destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left). destruct (fr_doomed fr), why; injection H as <-; discriminate.
Qed.

Lemma clean_step ge c d : valid (ge_module ge) = Some true -> deallocator ge -> canonical_memory (c_mem c) ->
  (forall b, mark (new_id (c_mem c) b) (match fr_at (c_frame c) with Snapshot _ _ => true | _ => false end)) ->
  state_form (ge_module ge) c -> safe_state ge c -> step_rel ge c d -> safe_state ge d.
Proof.
  intros V Free Mem FreshFlag (_ & M & B & D & R & Pr) Safe Step. set (f := fr_fn (c_frame c)) in *.
  pose proof Safe as ((Old & (Env & Snap) & Stack) & Points). pose proof Old as (G & Aux & _).
  assert (Advance : forall e ls doom pt t fuel, persists (c_mem c) t -> clean_aux t -> safe_env f t e ->
    (match pt with Snapshot _ _ => False | _ => True end) ->
    safe_state ge (mkConfig (mkFrame f e ls doom pt) (c_callers c) t fuel)).
  { intros e ls doom pt t fuel Later A E K. split; [|exact Points]. split.
    - split; [intros p I; exact (transport _ _ _ _ Later (G p I))|]. split; [exact A|contradiction].
    - split; [split; [exact E|destruct pt; [contradiction|exact I|exact I]]|].
      eapply Forall_impl; [|exact Stack]. intros [fr pd] X. exact (safe_later _ _ _ _ Later X). }
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst d]; unfold step in H; rewrite At in H;
      destruct xs as [|x xs]; try discriminate; try (destruct (negb _); try discriminate).
    + injection H as <-. apply Advance; [apply persists_refl|exact Aux| |exact I]. apply clean_put; [exact Env|right; exact I].
    + injection H as <- <-.
      set (u := allocated (c_mem c) (heap_req 16 (8 * Z.of_nat (length (x::xs)))) base).
      assert (Later : persists (c_mem c) u) by apply allocated_persists.
      assert (Last : persists u (snapshot_values (x::xs) base u)).
      { intros i r F. rewrite snapshot_values_regions. auto. }
      apply Advance; [exact (persists_trans _ _ _ Later Last)| | |exact I].
      * apply (clean_snapshot u base (x::xs)); [now apply clean_allocated|]. eapply Forall_impl; [|exact Snap].
        intros [n|p|a b] Good; [exact I|exact (transport _ _ _ _ Later Good)|exact I].
      * apply clean_put; [exact (safe_later _ _ _ _ (persists_trans _ _ _ Later Last) Env)|right].
        eapply transport; [exact Last|apply (clean_new _ _ _ true); [discriminate|apply FreshFlag]].
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst d].
    + destruct (step_enter _ _ _ _ _ At H) as (b & e & F & Phis & ->).
      apply Advance; [apply persists_refl|exact Aux| |exact I]. exact (clean_phis _ _ _ _ _ _ _ _ V M (proj1 (find_block_in _ _ _ F)) Env Phis).
    + exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst d]; unfold step in H; rewrite At in H.
    + exact (clean_jump _ _ _ _ _ _ _ V M R Safe H).
    + exfalso. exact (jump_step_not_fresh _ _ _ _ _ _ H).
  - assert (Here : exists b, In b (fn_blocks f) /\ In i (b_insts b)).
    { inversion R as [| |b k ins F Reach K Bound S]; subst.
      exists b. split; [exact (proj1 (find_block_in _ _ _ F))|].
      exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))). }
    destruct Here as (b & Block & InI).
    pose proof (proj1 (proj2 (block_checks _ _ _ V M Block))) as U.
    apply forallb_forall with (x:=i) in U; auto.
    assert (Defs : incl (inst_temp_defs i) (temp_defs f)).
    { intros z Z. apply in_or_app. right. apply in_flat_map. exists b. split; auto.
      apply in_or_app. right. apply in_flat_map. exists i. auto. }
    inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst d];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & NextStep); pose proof (continued _ _ _ _ _ _ Doom) as Cases.
    + destruct (inst_next_next _ _ _ _ _ _ _ NextStep) as [(e & ls & m & E & ->)|(g & ys & pd & callee & E & Frame & ->)].
      * destruct (deferred _ _ _ _ _ _ _ _ _ Doom E) as [->|(n & x & Decl & -> & ->)].
        -- destruct (clean_continue _ _ _ _ _ _ _ V M Free Mem B Old Env Defs U X) as (Later & A & New).
           apply Advance; [exact Later|exact A|exact New|exact I].
        -- apply Advance; [apply persists_refl|exact Aux| |exact I]. apply clean_put; [exact Env|left; auto].
      * destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
        pose proof (proj1 (restrictions _ _ V M)) as Proofs. apply andb_true_iff in Proofs as [_ Proofs].
        apply forallb_forall with (x:=b) in Proofs; auto. apply andb_true_iff in Proofs as [_ Proofs].
        apply forallb_forall with (x:=i) in Proofs; auto.
        assert (Pass : passable i) by (destruct i; try exact I; now apply andb_true_iff in Proofs as [_ Proofs]).
        split; [|constructor; [exact I|exact Points]]. split; [exact Old|]. split.
        -- exact (clean_call _ _ _ _ _ _ _ _ V M Env Pass U X Frame).
        -- constructor; [exact Env|exact Stack].
    + destruct (inst_next_fresh _ _ _ _ _ _ _ _ NextStep) as (h & E & Eq).
      destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
      pose proof (clean_fresh _ _ _ _ _ _ base (FreshFlag base) U Env Aux X) as W. rewrite Eq. destruct (h base) as [[e ls] m].
      destruct W as (Later & A & New). apply Advance; [exact Later|exact A|exact New|exact I].
Qed.
End WithMarks.

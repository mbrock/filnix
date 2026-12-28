(** We describe the input to a lowering theorem by the
    instructions that a function may use. A function can
    have any number of blocks. The [[validator]] decides
    which checks justify its loads and stores, including
    uses across edges. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness.
From Backend Require Export Amd64EmitTest Amd64EmitIntegerLoad Amd64EmitArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The instruction set

    A function takes a pointer and up to two integers.
    It can return an integer or no value.
    It can load a byte, a halfword or a 32-bit or 64-bit
    integer. A signed or unsigned load extends the result
    to its destination class. Stores can use the same
    widths. Each check chooses its
    own proof name, width, rights and alignment.
    We admit both full checks and [[half_check|half checks]]
    on that pointer. A half check can name a proof
    made in another block. A span test produces
    a Boolean result and grants no access. A limit
    can supply a bound to a later check. *)

Inductive plain_op (p : name) : class -> op -> list value -> Prop :=
| ProbeWord lo hi : plain_op p W (SpanTest lo hi) [Tmp p]
| LimitWord size : plain_op p L (Limit size) [Tmp p].

Lemma plain_kind p k o vs :
  plain_op p k o vs -> k = W \/ k = L.
Proof. intro Op. destruct Op; auto. Qed.

Lemma plain_checked s p d k o vs rest live :
  plain_op p k o vs ->
  let i := Let d k o vs in
  checked_inst_rest s i rest live = Some (rest, evidence_after i live).
Proof. intro Op. now destruct Op. Qed.

Lemma plain_step p d k o vs single pr rest :
  plain_op p k o vs ->
  let i := Let d k o vs in
  Fuse.fused_step single pr (Fuse.prepared_check i) rest = Some (FPlain i,false).
Proof. intro Op. now destruct Op. Qed.

Lemma plain_fact p d k o vs :
  plain_op p k o vs -> check_fact (Let d k o vs) = None.
Proof. intro Op. now destruct Op. Qed.

Inductive supported_inst (p : name) : inst -> Prop :=
| TestWord q n r al o args origin :
    prepares origin q (Tmp p) n r al (Let q A o args) -> supported_inst p (Let q A o args)
| TestOnly q : supported_inst p (Touch q)
| ReadWord d k t off q :
    reads_integer t k = true -> supported_inst p (Let d k (RawLoad t off) [Tmp q])
| WriteWord w off v q :
    writes_integer w = true -> supported_inst p (RawStore w off v (Tmp q))
| PlainWord d k o vs :
    plain_op p k o vs -> supported_inst p (Let d k o vs).

Lemma full_word p q n r al : supported_inst p (Let q A (Check 0 n r al) [Tmp p]).
Proof. exact (TestWord p q n r al (Check 0 n r al) [Tmp p] None eq_refl). Qed.

Lemma half_word p q n r al side earlier :
  supported_inst p (Let q A (HalfCheck side 0 n r al) [Tmp earlier;Tmp p]).
Proof.
  exact (TestWord p q n r al (HalfCheck side 0 n r al) [Tmp earlier;Tmp p]
    (Some (side,earlier)) eq_refl).
Qed.

Lemma prepared_word p i :
  supported_inst p i -> supported_inst p (Fuse.prepared_check i).
Proof.
  intro Inst. destruct Inst as [q n r al o args origin Test| |d k t off q Int| |d k o vs Op]; try solve [constructor; assumption].
  - rewrite (prepared_test _ _ _ _ _ _ _ Test).
    destruct origin as [[bd earlier]|]; [apply half_word|apply full_word].
  - destruct (integer_class _ _ Int) as [->| ->]; constructor; exact Int.
  - destruct (plain_kind _ _ _ _ Op) as [->| ->]; apply PlainWord; exact Op.
Qed.

Lemma word_cons p i rest :
  supported_inst p i ->
  Fuse.prepared_insts (i :: rest) = Fuse.prepared_check i :: Fuse.prepared_insts rest.
Proof. intro Inst. now destruct Inst. Qed.

Lemma word_tail p ins take :
  Forall (supported_inst p) ins ->
  remaining take (Fuse.prepared_insts ins) = Fuse.prepared_insts (remaining take ins).
Proof.
  intro All. destruct take; [|reflexivity]. destruct All; [reflexivity|].
  now rewrite (word_cons _ _ _ H).
Qed.

Lemma word_raw p i raw :
  supported_inst p i -> Validate.raw_access i = Some raw ->
  (exists d k t off q, reads_integer t k = true /\ i = Let d k (RawLoad t off) [Tmp q]) \/
    (exists w off v q, writes_integer w = true /\ i = RawStore w off v (Tmp q)).
Proof.
  intros Sub Access. destruct Sub as [q n r al o args origin Test|q|d k t off q Int|w off v q Int|d k o vs Op].
  - rewrite (test_raw _ _ _ _ _ _ _ Test) in Access. discriminate.
  - discriminate.
  - left. now exists d,k,t,off,q.
  - right. now exists w,off,v,q.
  - now destruct Op.
Qed.

Definition supported_jump j :=
  match j with
  | JGoto _ | JBranch _ _ _ | JRet _ | JRetVoid => True
  | _ => False
  end.

Definition supported_block p b :=
  b_phis b = [] /\ Forall (supported_inst p) (b_insts b) /\ supported_jump (b_jump b).

Definition word_parameters (p : name) ps :=
  exists tail, ps = (P,p) :: tail /\ integer_parameters after_pointer tail.

Definition word_return r :=
  r = RVoid \/ r = RClass W \/ r = RClass L.

Definition supported_function p f :=
  word_parameters p (fn_params f) /\ word_return (fn_ret f) /\
  Forall (supported_block p) (fn_blocks f).

Lemma word_protocol p f :
  supported_function p f -> return_protocol (fn_ret f) = Some Registers.
Proof. intros [_ [[->|[->| ->]] _]]; reflexivity. Qed.

Definition word_functions (md : Syntax.module) :=
  forall f, In (IFunc f) md -> exists p, supported_function p f.

Lemma supported_member p f b i :
  supported_function p f -> In b (fn_blocks f) -> In i (b_insts b) -> supported_inst p i.
Proof.
  intros [_ [_ Blocks]] Member At.
  apply Forall_forall with (x := b) in Blocks; [|exact Member].
  destruct Blocks as [_ [Body _]]. now apply Forall_forall with (x := i) in Body.
Qed.

Lemma supported_convention p f :
  supported_function p f ->
  setjmp_func f = false /\ variadic_func f = false /\ body_params f = fn_params f.
Proof.
  intro Sub. destruct Sub as [Params [Ret Blocks]].
  assert (Clean : forall test : inst -> bool,
    (forall i, supported_inst p i -> test i = false) ->
    existsb (fun b => existsb test (b_insts b)) (fn_blocks f) = false).
  { intros test No. induction Blocks as [|b bs [_ [Body _]] Blocks IH]; [reflexivity|].
    cbn [existsb]. rewrite IH, orb_false_r.
    induction Body as [|i ins Ok Rest More]; [reflexivity|].
    cbn [existsb]. now rewrite (No i Ok), More. }
  split.
  - apply Clean. intros i H. destruct H as [q n r al o args origin Test| | | |d k o vs Op]; try reflexivity.
    2: now destruct Op.
    exact (proj2 (test_stage _ _ _ _ _ _ _ Test)).
  - assert (Fixed : variadic_func f = false).
    { unfold variadic_func. destruct Ret as [->|[->| ->]]; cbn [orb]; apply Clean.
      all: intros i H; destruct H as [| | | |d k o vs Op]; try reflexivity; try now destruct k.
      all: now destruct Op. }
    split; [exact Fixed|]. unfold body_params. now rewrite Fixed.
Qed.

(** ## The validator's tables

    We recover the exit table even if the whole module
    contains no checked instruction. In that case the
    instruction predicate forces every body to be empty. *)

Lemma unchecked_empty md f p :
  module_checked md = false -> In (IFunc f) md -> supported_function p f ->
  Forall (fun b => b_insts b = []) (fn_blocks f).
Proof.
  intros Stage Fn Sub. rewrite Forall_forall. intros b Member.
  destruct (b_insts b) as [|i ins] eqn:Body; [reflexivity|].
  assert (Checked : checked_inst i = true).
  { assert (In i (b_insts b)) by (rewrite Body; now left).
    pose proof (supported_member _ _ _ _ Sub Member H) as Ok.
    destruct Ok as [q n r al o args origin Test| | | |d k o vs Op]; try reflexivity.
    2: now destruct Op.
    exact (proj1 (test_stage _ _ _ _ _ _ _ Test)). }
  assert (Yes : module_checked md = true).
  { apply existsb_exists. exists (IFunc f). split; [exact Fn|].
    apply existsb_exists. exists b. split; [exact Member|].
    rewrite Body. cbn [existsb]. now rewrite Checked. }
  congruence.
Qed.


Lemma validated_blocks md f :
  valid md = Some true -> In (IFunc f) md ->
  no_dups (map b_label (fn_blocks f)) = true /\
  (forall b bs, fn_blocks f = b :: bs -> incoming (fn_blocks f) (b_label b) = []) /\
  (forall b, In b (fn_blocks f) -> valid_block md f (temp_defs f) b = true).
Proof.
  intros Valid Fn. pose proof (validated_function _ _ Valid Fn) as Good.
  unfold valid_func in Good. destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (block_intervals (b :: bs)); [|discriminate].
  repeat rewrite andb_true_iff in Good.
  destruct Good as [[[[[[[[_ Unique] _] NoEdge] _] _] _] Blocks] _].
  split; [exact Unique|]. split.
  - intros e tail Eq. injection Eq as <- <-. apply incoming_nil. now apply negb_true_iff.
  - now rewrite forallb_forall in Blocks.
Qed.

Lemma validated_exits md f p :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  exists exits, pass_exits (fn_src md f) f = Some exits.
Proof.
  intros Valid Fn Sub. destruct (module_checked md) eqn:Stage.
  - exact (proj2 (proj2 (module_func md f (conj Valid Stage) Fn))).
  - pose proof (unchecked_empty _ _ _ Stage Fn Sub) as Empty.
    unfold pass_exits. generalize (@nil (name * list fact)).
    induction Empty as [|b bs None All IH]; intro ex; [now exists ex|].
    cbn [fold_left]. rewrite pass_block_some, None. cbn [checked_insts].
    apply IH.
Qed.

(** The producer records the input to each block in the same
    order as the pass. It must use the partial table at this
    point because a later predecessor still contributes an
    empty fact set. *)
Fixpoint entry_table s f bs ex :=
  match bs with
  | [] => []
  | b :: rest =>
      (b_label b, entry_live f ex b) ::
      match pass_block s f (Some ex) b with
      | Some next => entry_table s f rest next
      | None => []
      end
  end.

Definition entries md f := entry_table (fn_src md f) f (fn_blocks f) [].

Definition facts_at table l :=
  match lookup l table with Some fs => fs | None => @nil fact end.

Lemma entry_table_at s f bs ex exits :
  fold_left (pass_block s f) bs (Some ex) = Some exits ->
  no_dups (map b_label bs) = true ->
  (forall b, In b bs -> lookup (b_label b) ex = None) ->
  forall b, In b bs ->
  exists prior out,
    (forall n v, lookup n prior = Some v -> lookup n exits = Some v) /\
    facts_at (entry_table s f bs ex) (b_label b) = entry_live f prior b /\
    lookup (b_label b) exits = Some out /\
    walks s (b_insts b) (entry_live f prior b) out.
Proof.
  revert ex. induction bs as [|a bs IH]; intros ex Pass Unique Fresh b Member; [contradiction|].
  cbn [map no_dups] in Unique. apply andb_true_iff in Unique as [New Unique].
  apply negb_true_iff in New.
  assert (Later : forall y, In y bs -> name_eqb (b_label a) (b_label y) = false).
  { intros y Y. apply (mem_false _ _ New). now apply in_map. }
  cbn [fold_left] in Pass. cbn [entry_table]. rewrite pass_block_some in Pass |- *.
  destruct (checked_insts _ _ _ (entry_live f ex a)) as [out|] eqn:Step;
    [|rewrite pass_fold_none in Pass; discriminate].
  unfold facts_at. cbn [lookup].
  destruct Member as [<-|Member].
  - exists ex,out. rewrite name_eqb_refl. split.
    + intros n v Hit. rewrite (pass_fold_keeps _ _ _ _ _ _ Pass).
      * rewrite lookup_put. destruct (name_eqb n (b_label a)) eqn:Same; [|exact Hit].
        apply term_eqb_eq in Same. subst n. rewrite Fresh in Hit by now left. discriminate.
      * intros y Y. destruct (name_eqb n (b_label y)) eqn:Same; [|reflexivity].
        apply term_eqb_eq in Same. subst n. rewrite Fresh in Hit by now right. discriminate.
    + split; [reflexivity|]. split; [|eexists; exact Step].
      now rewrite (pass_fold_keeps _ _ _ _ _ _ Pass Later), lookup_put, name_eqb_refl.
  - rewrite name_eqb_sym, (Later b Member). apply (IH _ Pass Unique); [|exact Member].
    intros y Y. rewrite lookup_put, name_eqb_sym, (Later y Y). apply Fresh. now right.
Qed.


Definition carries table b out :=
  forall t, In t (jump_targets (b_jump b)) ->
    incl (facts_at table (edge_label t)) (if is_poll t then [] else out).

Definition evidence_for s f table b :=
  let entry := facts_at table (b_label b) in
  sourced f entry /\
  exists out, walks s (b_insts b) entry out /\ carries table b out.

Lemma validated_successor md f b t :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In t (jump_targets (b_jump b)) ->
  exists next, In next (fn_blocks f) /\ b_label next = edge_label t.
Proof.
  intros Valid Fn Member Edge.
  pose proof (proj2 (proj2 (validated_blocks _ _ Valid Fn)) b Member) as Good.
  unfold valid_block in Good. apply andb_true_iff in Good as [Good _].
  apply andb_true_iff in Good as [_ Jump].
  assert (Hit : Validate.mem (edge_label t) (labels f) = true).
  { unfold valid_jump in Jump. destruct (b_jump b); try contradiction.
    - destruct Edge as [<-|[]]. exact Jump.
    - repeat rewrite andb_true_iff in Jump. destruct Edge as [<-|[<-|[]]]; tauto. }
  apply existsb_exists in Hit as (l & Seen & Same). apply term_eqb_eq in Same.
  apply in_map_iff in Seen as (next & Name & InFn). exists next. split; congruence.
Qed.

Lemma entry_empty f ex b :
  incoming (fn_blocks f) (b_label b) = [] -> entry_live f ex b = [].
Proof.
  intro NoEdges. apply (proj1 (length_zero_iff_nil _)).
  destruct (entry_live f ex b) as [|fa fs] eqn:Facts; [reflexivity|].
  assert (In fa (entry_live f ex b)) as Here by (rewrite Facts; now left).
  apply entry_kill_in in Here as [Meet _]. rewrite NoEdges in Meet. contradiction.
Qed.

(** At a join we use the intersection recorded by the pass.
    Every incoming edge supplies those facts. At a poll the
    intersection must be empty, even on a backedge. *)
Theorem validated_entries md f p :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  let table := entries md f in
  (forall b bs, fn_blocks f = b :: bs -> facts_at table (b_label b) = []) /\
  Forall (evidence_for (fn_src md f) f table) (fn_blocks f).
Proof.
  intros Valid Fn Sub table.
  destruct (validated_blocks _ _ Valid Fn) as (Distinct & First & _).
  destruct (validated_exits _ _ _ Valid Fn Sub) as (exits & Pass).
  pose proof (entry_table_at (fn_src md f) f (fn_blocks f) [] exits Pass Distinct
    (fun _ _ => eq_refl)) as At. fold (entries md f) in At. fold table in At.
  split.
  - intros b bs Start.
    assert (Member : In b (fn_blocks f)) by (rewrite Start; now left).
    destruct (At b Member) as (prior & out & _ & Entry & _).
    rewrite Entry. apply entry_empty. exact (First _ _ Start).
  - rewrite Forall_forall. intros b Member.
    destruct (At b Member) as (prior & out & Subset & Entry & Exit & Walk).
    unfold evidence_for. rewrite Entry. split.
    + apply entry_sources. intros l fs Hit.
      exact (exit_sources _ _ _ Pass _ _ (Subset _ _ Hit)).
    + exists out. split; [exact Walk|]. intros t Edge fa Here.
      destruct (validated_successor _ _ _ _ Valid Fn Member Edge) as (next & Next & Name).
      destruct (At next Next) as (prefix & result & Kept & Facts & _).
      rewrite <- Name, Facts in Here. unfold entry_live in Here.
      apply entry_kill_in in Here as [Meet _]. rewrite Name in Meet.
      pose proof (evidence_meet_in _ _ _ Meet
        (in_map (edge_set prefix) _ _ (incoming_in _ _ _ Member Edge))) as From.
      unfold edge_set in From. cbn [fst snd] in From.
      destruct (is_poll t); [exact From|].
      destruct (lookup (b_label b) prefix) as [fs|] eqn:Hit; [|contradiction].
      apply Kept in Hit. rewrite Exit in Hit. now injection Hit as <-.
Qed.


(** ## Values that need homes

    A branch or a narrow store can use the low part
    of a long integer. Either integer class therefore
    provides a suitable home. Both classes use a
    different spill pool from the pointer. *)

Definition scalar f n := In (n,L) (temp_defs f) \/ In (n,W) (temp_defs f).

Definition scalar_operand f v :=
  match v with Tmp n => scalar f n | Const _ => True | Global _ => False end.

Lemma parameter_def f p k : In (k,p) (fn_params f) -> In (p,k) (temp_defs f).
Proof.
  intro Param. apply in_or_app. left. apply in_map_iff. exists (k,p). now split.
Qed.

Lemma pointer_def f p : supported_function p f -> In (p,P) (temp_defs f).
Proof.
  intros [(tail & Shape & _) _]. apply parameter_def. rewrite Shape. now left.
Qed.

Lemma scalar_different md f p n :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  scalar f n -> n <> p.
Proof.
  intros Valid Fn Sub Value ->.
  pose proof (Amd64AllocatedClasses.classes_ok _ _ Valid Fn) as Typed.
  destruct Value as [Long|Short].
  - discriminate (Amd64AllocatedClasses.unique_class _ _ _ _ Typed (pointer_def _ _ Sub) Long).
  - discriminate (Amd64AllocatedClasses.unique_class _ _ _ _ Typed (pointer_def _ _ Sub) Short).
Qed.

Lemma defined_scalar f b d k o vs :
  (k = W \/ k = L) -> In b (fn_blocks f) -> In (Let d k o vs) (b_insts b) ->
  scalar f d.
Proof.
  intros Kind Block Inst.
  enough (In (d,k) (temp_defs f)) as Def by
    (destruct Kind as [->| ->]; unfold scalar; auto).
  unfold temp_defs. apply in_or_app. right.
  apply in_flat_map. exists b. split; [exact Block|]. apply in_or_app. right.
  apply in_flat_map. eexists. split; [exact Inst|now left].
Qed.

Lemma load_scalar f b d k t off q :
  reads_integer t k = true ->
  In b (fn_blocks f) -> In (Let d k (RawLoad t off) [Tmp q]) (b_insts b) ->
  scalar f d.
Proof. intro Int. exact (defined_scalar _ _ _ _ _ _ (integer_class _ _ Int)). Qed.

Lemma scalar_use f v k :
  (k = W \/ k = L) -> valid_use (temp_defs f) k v = true -> scalar_operand f v.
Proof.
  intros Kind Use. destruct v as [n|z|g]; [|exact I|destruct Kind as [->| ->]; discriminate].
  unfold valid_use in Use. destruct (lookup n (temp_defs f)) as [c|] eqn:Found; [|discriminate].
  destruct (Dominance.lookup_some_in _ _ _ _ Found) as (x & Eq & Def).
  apply term_eqb_eq in Eq. subst x. cbn [scalar_operand]. unfold scalar.
  destruct Kind as [->| ->]; destruct c; try discriminate; auto.
Qed.

Lemma scalar_store md f b w off v q :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In (RawStore w off v (Tmp q)) (b_insts b) ->
  writes_integer w = true -> scalar_operand f v.
Proof.
  intros Valid Fn Block Inst Int.
  pose proof (validated_inst _ _ _ _ Valid Fn Block Inst) as Good.
  destruct w; try discriminate Int; cbn [valid_inst width_value_ok] in Good.
  all: apply andb_true_iff in Good as [Use _]; eapply scalar_use; [|exact Use]; auto.
Qed.

Lemma validated_terminator md f b :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  valid_jump f (temp_defs f) (b_jump b) = true.
Proof.
  intros Valid Fn Member.
  pose proof (proj2 (proj2 (validated_blocks _ _ Valid Fn)) b Member) as Good.
  unfold valid_block in Good. apply andb_true_iff in Good as [Good _].
  now apply andb_true_iff in Good as [_ Jump].
Qed.

Lemma scalar_branch md f b v yes no :
  valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> b_jump b = JBranch v yes no -> scalar_operand f v.
Proof.
  intros Valid Fn Member Branch.
  pose proof (validated_terminator _ _ _ Valid Fn Member) as Jump.
  rewrite Branch in Jump.
  unfold valid_jump in Jump. apply andb_true_iff in Jump as [Jump _].
  apply andb_true_iff in Jump as [Use _].
  exact (scalar_use f v W (or_introl eq_refl) Use).
Qed.

Lemma scalar_return md f p b v :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> b_jump b = JRet v ->
  exists k, fn_ret f = RClass k /\ (k = W \/ k = L) /\ scalar_operand f v.
Proof.
  intros Valid Fn Sub Member Return.
  pose proof (validated_terminator _ _ _ Valid Fn Member) as Jump.
  rewrite Return in Jump. unfold valid_jump in Jump.
  destruct (proj1 (proj2 Sub)) as [Ret|[Ret|Ret]]; rewrite Ret in Jump; [discriminate| |].
  - exists W. split; [exact Ret|]. split; [now left|exact (scalar_use _ _ _ (or_introl eq_refl) Jump)].
  - exists L. split; [exact Ret|]. split; [now right|exact (scalar_use _ _ _ (or_intror eq_refl) Jump)].
Qed.

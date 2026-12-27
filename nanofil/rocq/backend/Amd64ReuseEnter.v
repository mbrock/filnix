(** On a jump into a block, only the facts common to the
    incoming edges can survive. We recover these facts from
    the [[interpreter]] at block entry, run the [[phi]] nodes
    and a straight-line prefix, and obtain the evidence for
    the native access at a given instruction index. *)

From Stdlib Require Import ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Runtime Machine Identity Evidence Walk Steps Invariant Single Persistence Chain.
From Backend Require Import Amd64ReusedPlan Amd64ReusePosition Amd64ReuseRun.
Import ListNotations.
Import InterpHull.P.I.
Import InterpHull.P.I.RM.
Local Open Scope nat_scope.

(** ## The incoming edge

    The interpreter records the exit table of the complete
    validation pass. Our scan stops before the target block.
    The two tables agree on every exit recorded by the scan,
    including an incoming edge that contributes a fact. *)

Lemma incoming_facts ge md fr m b from e entry :
  let f := fr_fn fr in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  point_ok ge md m fr -> fr_at fr = Enter (b_label b) from ->
  phis_env ge (b_phis b) from (fr_env fr) = Some e ->
  entry_facts md f b = Some entry ->
  facts_hold ge m e entry.
Proof.
  intros f Md Fn Block [exits [Pass Point]] At Phis Entry. rewrite At in Point.
  destruct (module_func _ _ Md Fn) as [Distinct [[head [bs [First NoJump]]] _]].
  pose proof (member_block _ _ _ Md Fn Block) as Found.
  destruct (earlier_split _ _ _ Found) as [rest Cut].
  unfold pass_exits in Pass. fold f in Pass. rewrite Cut, fold_left_app in Pass.
  unfold entry_facts in Entry.
  destruct (fold_left _ _ (Some [])) as [before|] eqn:Prefix in Entry; [|discriminate].
  injection Entry as <-. unfold entry_live. destruct from as [p|].
  - rewrite Cut in Distinct. rewrite Prefix in Pass.
    pose proof (exits_subset _ _ _ _ _ _ Distinct Prefix Pass) as Keep.
    apply (phis_facts_hold _ _ _ _ _ _ _ Phis).
    destruct Point as [src [t [Source [Edge [Target Runtime]]]]].
    destruct (find_block_in _ _ _ Source) as [Member Label].
    assert (Incoming : In (edge_set before (p,is_poll t))
      (map (edge_set before) (incoming (fn_blocks f) (b_label b)))).
    { apply in_map. rewrite <- Target, <- Label. now apply incoming_in. }
    intros fa Meet. pose proof (evidence_meet_in _ _ _ Meet Incoming) as Here.
    unfold edge_set in Here. cbn [fst snd] in Here. destruct (is_poll t); [contradiction|].
    destruct (lookup p before) as [facts|] eqn:Hit; [|contradiction].
    destruct Runtime as [Poll|[out [Lookup Holds]]]; [discriminate|].
    rewrite (Keep _ _ Hit) in Lookup. injection Lookup as <-. exact (Holds _ Here).
  - unfold entry_label in Point. fold f in Point. rewrite First in Point.
    injection Point as Label. rewrite <- Label, (incoming_nil _ _ NoJump).
    intros fa H. destruct (entry_kill_in _ _ _ H) as [[] _].
Qed.

(** ## Execution from block entry

    A successful entry step spends one unit of fuel and binds
    the block parameters. The prefix uses ordinary interpreter
    steps, so we can take it without changing the state of the
    allocator or performing any intervening [[safepoint]]. *)

Definition enter_and_run ge c b k :=
  let fr := c_frame c in
  match step ge c with
  | Next start =>
      run_prefix ge (fr_fn fr) b (fr_locals fr) k (b_insts b)
        (fr_env (c_frame start)) (c_mem start)
  | _ => None
  end.

Definition prefix_end c b ins e m :=
  let fr := c_frame c in
  mkConfig (block_frame (fr_fn fr) b (fr_locals fr) ins e)
    (c_callers c) m (c_fuel c - 1).

Lemma prefix_mreachable ge f b locals k ins e m e' m' callers fuel s :
  let cfg tail u w := mkConfig (block_frame f b locals tail u) callers w fuel in
  run_prefix ge f b locals k ins e m = Some (e',m') ->
  mreachable ge (cfg ins e m,s) (cfg (skipn k ins) e' m',s).
Proof.
  intro cfg. induction k as [|k IH] in ins, e, m |- *.
  - intro Run. injection Run as <- <-. apply rt_refl.
  - destruct ins as [|i rest]; [discriminate|]. cbn [run_prefix skipn].
    destruct (local_step _ _ _ _) as [[u v]|] eqn:Step; [|discriminate].
    intros Run. eapply rt_trans; [|exact (IH rest u v Run)].
    apply rt_step, mstep_next.
    destruct (local_step_sound _ _ _ _ _ _ Step) as [One _].
    cbn [step cfg block_frame c_frame fr_at fr_doomed c_mem]. rewrite One.
    cbn beta iota zeta. unfold doomed_result. destruct i; try reflexivity.
    destruct k0, o; try reflexivity. destruct args as [|x [|y ys]]; reflexivity.
Qed.

Lemma entered_reuse_site ge md c s b from k raw rest q x off need p e' m' :
  let fr := c_frame c in
  let f := fr_fn fr in
  let finish := prefix_end c b (raw :: rest) e' m' in
  checked_module md -> sinv ge md c -> frame_ok ge md (c_mem c) fr ->
  objects_fit (m_regions (c_mem c)) ->
  fr_doomed fr = None -> fr_at fr = Enter (b_label b) from -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest -> raw_access raw = Some (q,x,off,need) ->
  reuse_operand md f b k q = Some (Tmp p) ->
  enter_and_run ge c b k = Some (e',m') ->
  mreachable ge (c,s) (finish,s) /\ reuse_site ge md (c_frame finish) m' b raw q p.
Proof.
  intros fr f finish Md Single [Fn [Pos [Doomed|Point]]] Fit Clear At Block Here Raw Op Run;
    [contradiction|].
  unfold enter_and_run in Run.
  destruct (step ge c) as [start| | |] eqn:Enter; try discriminate.
  destruct (step_enter _ _ _ _ _ At Enter) as [target [e [Found [Phis Start]]]].
  fold fr in Found. rewrite (member_block _ _ _ Md Fn Block) in Found. injection Found as <-.
  assert (Eq : start = prefix_end c b (b_insts b) e (c_mem c)).
  { rewrite Start. unfold prefix_end, block_frame. unfold fr in Clear. now rewrite Clear. }
  rewrite Eq in Enter, Run. clear Eq Start start.
  pose proof (InterpHull.S.next_sinv_enter _ _ _ _ _ _ Md At Enter
    (persists_refl _) Single) as [[Shaped [Doomed|Scope]] _]; [contradiction|].
  destruct Shaped as [_ [Reach _]].
  split.
  - eapply rt_trans; [apply rt_step, mstep_next; exact Enter|].
    unfold finish, prefix_end. rewrite <- Here. apply prefix_mreachable. exact Run.
  - refine (block_reuse_site ge md f b (fr_locals fr) k e (c_mem c) e' m'
      raw rest q x off need p Md Fn Block Reach Fit Pos Scope _ Here Raw Op Run).
    intros entry Entry. exact (incoming_facts _ _ _ _ _ _ _ _ Md Fn Block Point At Phis Entry).
Qed.

(** We start the interpreter with a checked function and a
    ready memory. The path to the target block may include
    calls, allocations and polls. Only the prefix from the
    block's entry to the access needs to run straight through. *)
Theorem interp_reuse_site md globals main args initial m fuel s0
    c s b from k raw rest q x off need p e' m' :
  let ge := mkGenv md globals InterpRuntime.free in
  let start := mkConfig initial [] m fuel in
  let fr := c_frame c in
  let f := fr_fn fr in
  let finish := prefix_end c b (raw :: rest) e' m' in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (start,s0) (c,s) ->
  fr_doomed fr = None -> fr_at fr = Enter (b_label b) from -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest -> raw_access raw = Some (q,x,off,need) ->
  reuse_operand md f b k q = Some (Tmp p) ->
  enter_and_run ge c b k = Some (e',m') ->
  mreachable ge (start,s0) (finish,s) /\ objects_fit (m_regions m') /\
    reuse_site ge md (c_frame finish) m' b raw q p.
Proof.
  intros ge start fr f finish Md Main Call Ready Path Clear At Block Here Raw Op Run.
  pose proof (InterpHull.S.run_sinv ge md main args initial m fuel s0 (c,s) Md eq_refl eq_refl
    Main Call Ready (InterpHull.mreachable_same _ _ _ Path)) as Single.
  pose proof (InterpHull.P.start_inv ge md main args initial m fuel s0 Md Main Call) as Initial.
  destruct (InterpHull.P.mreachable_inv ge md _ _ eq_refl Md eq_refl Path Ready Initial)
    as [Frame _].
  pose proof (mreachable_objects_fit ge _ _ eq_refl Path Ready) as Fit.
  destruct (entered_reuse_site ge md c s b from k raw rest q x off need p e' m' Md Single Frame Fit
    Clear At Block Here Raw Op Run) as [Steps Site].
  assert (Whole : mreachable ge (start,s0) (finish,s)) by (eapply rt_trans; eassumption).
  split; [exact Whole|]. split; [|exact Site].
  exact (mreachable_objects_fit ge _ _ eq_refl Whole Ready).
Qed.

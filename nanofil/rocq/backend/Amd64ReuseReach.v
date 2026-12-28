(** We follow the [[validator]] and the [[interpreter]] to the
    same instruction in an undoomed frame. A standalone access
    has all the facts computed there. A paired access has the
    evidence from its preceding check. Calls and allocations
    clear the facts, so no additional evidence needs to travel
    on the call stack. *)

From Stdlib Require Import ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Runtime Machine Identity Evidence Walk Steps Invariant Single Persistence Chain.
From Backend Require Import Amd64ReusedPlan Amd64ReusePosition Amd64ReuseRun
  Amd64ReuseEnter Amd64ReuseCursor.
Import ListNotations.
Import InterpHull.P.I.
Import InterpHull.P.I.RM.
Local Open Scope nat_scope.

(** ## Entering a block

    The [[phi]] nodes can bind new values to names that earlier
    proofs mention. We start the scan after those bindings,
    using the facts that survive the incoming edge and the
    bindings together. *)

Local Lemma cursor_enter ge md c l from c' :
  checked_module md -> frame_ok ge md (c_mem c) (c_frame c) ->
  fr_at (c_frame c) = Enter l from -> step ge c = Next c' ->
  frame_cursor ge md (c_frame c') (c_mem c').
Proof.
  intros Md [Fn [_ Point]] At Step.
  destruct (step_enter _ _ _ _ _ At Step) as [b [e [Found [Phis ->]]]].
  intro Clear. cbn [c_frame fr_doomed] in Clear.
  destruct Point as [Doomed|Point]; [contradiction|].
  destruct (find_block_in _ _ _ Found) as [Block Label].
  destruct (validated_entry _ _ _ Md Fn (member_block _ _ _ Md Fn Block))
    as [entry [out [Start _]]].
  exists b, 0. split; [exact Found|]. split; [reflexivity|]. split; [lia|].
  cbn [fr_fn c_frame fr_at c_mem]. unfold position_facts. rewrite Start.
  subst l. exact (incoming_facts _ _ _ _ _ _ _ _ Md Fn Block Point At Phis Start).
Qed.

Local Lemma cursor_call ge md f xs fr m :
  packet_frame f xs = Some fr -> frame_cursor ge md fr m.
Proof.
  intro Call. destruct (call_frame_entry _ _ _ Call) as [_ [_ [l [_ [At|[ys At]]]]]].
  all: intro Clear; cbv zeta; rewrite At; exact I.
Qed.

(** ## Returning and allocating

    A waiting caller records the index of its call. The same
    scan rule that clears evidence after a direct call also
    clears it after an indirect call paired with a function
    check, or after an allocation. *)

Local Lemma skipn_at (ins : list inst) k i :
  nth_error ins k = Some i -> skipn k ins = i :: skipn (S k) ins.
Proof.
  induction k as [|k IH] in ins |- *; destruct ins as [|a rest]; try discriminate.
  - intro H. now injection H as <-.
  - apply IH.
Qed.

Local Lemma cursor_return ge md c o c' :
  checked_module md -> sinv ge md c -> return_step c o = Next c' ->
  frame_cursor ge md (c_frame c') (c_mem c').
Proof.
  intros Md [_ Stack] Step.
  destruct (return_step_next _ _ _ Step) as [caller [pd [others [e [m [Waiting ->]]]]]].
  rewrite Waiting in Stack. apply Forall_inv in Stack.
  destruct Stack as [[Fn _] [_ [Wait _]]].
  destruct Wait as [l [rest [j [b [k [i [At [Found [Index [-> Call]]]]]]]]]].
  cbn [fst] in Fn, At, Found. rewrite At.
  apply (cursor_after_reset _ _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Found (skipn_at _ _ _ Index)).
  all: destruct Call as [[cl [args ->]]|[cl [args ->]]]; reflexivity.
Qed.

Local Lemma cursor_allocate ge md c q k base :
  checked_module md -> sinv ge md c -> step ge c = Fresh q k ->
  frame_cursor ge md (c_frame (k base)) (c_mem (k base)).
Proof.
  intros Md [[Shape _] _] Step.
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - destruct (step_snapshot_fresh _ _ _ _ _ _ At Step base) as [_ [_ [_ [_ Start]]]].
    intro Clear. cbv zeta. rewrite Start. exact I.
  - exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At Step)).
  - unfold step in Step. rewrite At in Step.
    exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ Step)).
  - destruct (shaped_exec _ _ _ _ _ Shape At)
      as [Fn [_ [b [n [Found [_ [Here _]]]]]]].
    destruct (step_exec_cons _ _ _ _ _ _ _ At Step ltac:(discriminate) ltac:(discriminate))
      as [_ [out [od [One [Update Next]]]]].
    destruct (inst_next_fresh _ _ _ _ _ _ _ _ Next) as [alloc [Result Resume]].
    rewrite Resume. destruct (alloc base) as [[e locals] m].
    destruct (doomed_cases _ _ _ _ _ _ Update) as [Doomed|[_ ->]].
    + intro Clear. exact (False_rect _ (Doomed Clear)).
    + cbn [fst] in Result. subst out.
      pose proof (inst_step_fresh_shape _ _ _ _ _ _ One) as Allocation.
      apply (cursor_after_reset _ _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Found (eq_sym Here)).
      all: destruct Allocation as [[d [cl [al [args [-> _]]]]]|[x [size [-> _]]]];
        [destruct cl|]; reflexivity.
Qed.

(** ## One machine step

    An instruction that continues in the same frame advances
    the scan. A failed [[check_ahead|scheduled check]] can
    instead mark the frame as doomed. In that case the proof
    makes no claim about the facts that would follow success. *)

Lemma cursor_next ge md c c' :
  checked_module md -> sinv ge md c -> frame_ok ge md (c_mem c) (c_frame c) ->
  objects_fit (m_regions (c_mem c)) -> frame_cursor ge md (c_frame c) (c_mem c) ->
  step ge c = Next c' -> frame_cursor ge md (c_frame c') (c_mem c').
Proof.
  intros Md Single Frame Fit Cursor Step.
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - destruct (step_snapshot _ _ _ _ _ At Step) as [_ [_ [_ [_ Start]]]].
    intro Clear. cbv zeta. rewrite Start. exact I.
  - exact (cursor_enter _ _ _ _ _ _ Md Frame At Step).
  - unfold step in Step. rewrite At in Step.
    destruct (jump_step_next _ _ _ _ _ Step) as [[edge [_ ->]]|[_ [o Return]]].
    + intros _. exact I.
    + exact (cursor_return _ _ _ _ _ Md Single Return).
  - destruct (step_exec_cons _ _ _ _ _ _ _ At Step ltac:(discriminate) ltac:(discriminate))
      as [_ [out [od [One [Update Next]]]]].
    destruct (inst_next_next _ _ _ _ _ _ _ Next)
      as [[e [locals [m [Result ->]]]]|[g [args [pd [callee [_ [Call ->]]]]]]].
    + destruct (doomed_cases _ _ _ _ _ _ Update) as [Doomed|[Clear ->]].
      * intro H. exact (False_rect _ (Doomed H)).
      * cbn [fst] in Result. subst out. destruct Frame as [Fn [Pos _]].
        exact (cursor_after_continue _ _ _ _ _ _ _ _ _ _ _ Md Fn Cursor Clear At Fit Pos One).
    + exact (cursor_call _ _ _ _ _ _ Call).
Qed.

Definition current_cursor ge md (st : mstate) :=
  frame_cursor ge md (c_frame (fst st)) (c_mem (fst st)).

Lemma cursor_mstep ge md st st' :
  checked_module md -> ready_state st -> inv ge md st -> sinv ge md (fst st) ->
  current_cursor ge md st -> mstep ge st st' -> current_cursor ge md st'.
Proof.
  intros Md Ready [Frame _] Single Cursor Step.
  destruct Step as [c c' s Next|c q k s base s' Fresh _ _|c s s' m' _ [_ ->]].
  - exact (cursor_next _ _ _ _ Md Single Frame
      (InterpRuntime.address_space _ _ Ready) Cursor Next).
  - exact (cursor_allocate _ _ _ _ _ base Md Single Fresh).
  - exact Cursor.
Qed.

(** ## Reaching an instruction

    The interpreter already preserves evidence at the exits of
    blocks and records which definitions remain in scope. We
    use those two invariants at intermediate states of a run.
    The scan supplies the exact facts at every reached index. *)

Lemma cursor_mreachable ge md st st' :
  ge_module ge = md -> checked_module md -> ge_free ge = InterpRuntime.free ->
  mreachable ge st st' -> ready_state st -> inv ge md st -> sinv ge md (fst st) ->
  current_cursor ge md st -> current_cursor ge md st'.
Proof.
  intros Env Md Free Run.
  induction Run as [st st' Step|st|st mid st' First IH1 Last IH2];
    intros Ready Inv Single Cursor.
  - exact (cursor_mstep _ _ _ _ Md Ready Inv Single Cursor Step).
  - exact Cursor.
  - apply IH2.
    + exact (mreachable_ready ge _ _ Free First Ready).
    + exact (InterpHull.P.mreachable_inv ge _ _ _ Env Md Free First Ready Inv).
    + exact (InterpHull.S.mreachable_sinv ge _ _ _ Env Md Free
        (InterpHull.mreachable_same _ _ _ First) Ready Single).
    + exact (IH1 Ready Inv Single Cursor).
Qed.

Theorem run_cursor ge md main args initial m fuel s0 st :
  checked_module md -> ge_module ge = md -> ge_free ge = InterpRuntime.free ->
  In (IFunc main) md -> call_frame main args = Some initial -> InterpRuntime.ready s0 m ->
  mreachable ge (mkConfig initial [] m fuel,s0) st -> current_cursor ge md st.
Proof.
  intros Md Env Free Main Call Ready Run.
  exact (cursor_mreachable _ _ _ _ Env Md Free Run Ready
    (InterpHull.P.start_inv _ _ _ _ _ _ _ _ Md Main Call)
    (InterpHull.S.start_sinv _ _ _ _ _ _ _ Md Main Call)
    (cursor_call _ _ _ (args,args) _ _ Call)).
Qed.

(** At a standalone access the scan has no pending check. Its
    facts hold in the current environment, and validation has
    already established their dominance and their origin. *)
Lemma current_reuse_site ge md fr m b k raw rest q x off need p :
  let f := fr_fn fr in
  checked_module md -> running ge md m fr -> frame_cursor ge md fr m ->
  fr_doomed fr = None -> fr_at fr = Exec (b_label b) (raw :: rest) (b_jump b) ->
  In b (fn_blocks f) -> skipn k (b_insts b) = raw :: rest ->
  raw_access raw = Some (q,x,off,need) ->
  reuse_operand md f b k q = Some (Tmp p) ->
  reuse_site ge md fr m b raw q p.
Proof.
  intros f Md [Shape [Doomed|Scope]] Cursor Clear At Block Here Raw Operand;
    [contradiction|].
  destruct (shaped_exec _ _ _ _ _ Shape At) as [Fn [Reach _]].
  pose proof (member_block _ _ _ Md Fn Block) as Found.
  destruct (skipn_cons _ _ _ _ _ Here) as [_ [_ Bound]].
  pose proof (cursor_at _ _ _ _ _ _ _ _ Cursor Clear At Found Here ltac:(lia)) as Holds.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as [entry [before [out [_ [Index _]]]]].
  unfold reuse_operand in Operand. unfold f in Operand. rewrite Index in Operand.
  destruct (pending_check _ _) as [check|] eqn:NoCheck; [discriminate|].
  destruct (standalone_position _ _ _ _ _ _ _ _ _ _ Md Fn Block Here NoCheck Raw)
    as [live [fa [Scan [Fact Site]]]].
  rewrite Scan in Index, Holds. injection Index as <-.
  rewrite Fact in Operand. injection Operand as Temp.
  exact (Site ge fr m p eq_refl At Clear (scope_plain_of _ _ _ Scope) Reach Holds Temp).
Qed.

Theorem reached_reuse_site md globals main args initial m fuel s0 c s
    b k raw rest q x off need p :
  let ge := mkGenv md globals InterpRuntime.free in
  let fr := c_frame c in
  let f := fr_fn fr in
  checked_module md -> In (IFunc main) md -> call_frame main args = Some initial ->
  InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (c,s) ->
  fr_doomed fr = None -> fr_at fr = Exec (b_label b) (raw :: rest) (b_jump b) ->
  In b (fn_blocks f) -> skipn k (b_insts b) = raw :: rest ->
  raw_access raw = Some (q,x,off,need) ->
  reuse_operand md f b k q = Some (Tmp p) ->
  objects_fit (m_regions (c_mem c)) /\ reuse_site ge md fr (c_mem c) b raw q p.
Proof.
  intros ge fr f Md Main Call Ready Run Clear At Block Here Raw Op.
  pose proof (run_cursor ge md _ _ _ _ _ _ _ Md eq_refl eq_refl Main Call Ready Run) as Cursor.
  destruct (InterpHull.S.run_sinv ge md _ _ _ _ _ _ _ Md eq_refl eq_refl Main Call Ready
    (InterpHull.mreachable_same _ _ _ Run)) as [Active _].
  split; [exact (mreachable_objects_fit ge _ _ eq_refl Run Ready)|].
  exact (current_reuse_site _ _ _ _ _ _ _ _ _ _ _ _ _ Md Active Cursor Clear At Block Here Raw Op).
Qed.

(** The [[validator]] can justify an access with a check that
    ran earlier in the same block. We execute the instructions
    up to that access and show that the computed facts hold in
    the resulting frame. At function entry the proof needs no
    incoming facts or assumptions about earlier definitions. *)

From Stdlib Require Import ZArith List Bool Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Runtime Machine Identity Evidence Walk Steps Dominance Sites Invariant Single.
From Backend Require Import Amd64ReusedPlan Amd64ReusePosition.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Executing part of a block

    We consider straight-line instructions that continue in the
    same frame without a call or allocation. A store can change
    the bytes and the [[aux]] table. The region table and the
    local addresses stay the same. *)

Definition block_frame f b locals ins e :=
  mkFrame f e locals None (Exec (b_label b) ins (b_jump b)).

(** We exclude both kinds of call to keep the same prefixes now that
    an indirect call to `c: free` can change the region table and continue. *)
Definition local_step ge fr m i :=
  match i with
  | Call _ _ _ | RawCall _ _ _ => None
  | _ => match inst_step ge fr m i with
         | Some (IContinue e _ m') => Some (e,m')
         | _ => None
         end
  end.

Fixpoint run_prefix ge f b locals k ins e m :=
  match k with
  | O => Some (e,m)
  | S j => match ins with
           | [] => None
           | i :: rest =>
               match local_step ge (block_frame f b locals ins e) m i with
               | Some (e',m') => run_prefix ge f b locals j rest e' m'
               | None => None
               end
           end
  end.

Lemma local_step_sound ge fr m i e' m' :
  local_step ge fr m i = Some (e',m') ->
  inst_step ge fr m i = Some (IContinue e' (fr_locals fr) m') /\
  m_regions m' = m_regions m.
Proof.
  unfold local_step.
  destruct (inst_step ge fr m i) as [[e l result | | | | ]|] eqn:Step;
    try (destruct i; discriminate).
  destruct i; try discriminate; intro Run; injection Run as <- <-.
  all: split; [now rewrite (inst_step_locals _ _ _ _ _ _ _ Step)|].
  1: destruct (special_let o) eqn:S;
       [destruct o; try discriminate S | rewrite (inst_step_let _ _ _ _ _ _ _ S) in Step].
  all: unfold inst_step, bind_res, store_out in Step; cases Step; inversion Step; subst;
    try reflexivity.
  - eapply Identity.op_res_regions. eassumption.
  - eapply Identity.store_res_regions. eassumption.
  - eapply Identity.pointer_store_effects_regions. eassumption.
Qed.

Lemma prefix_reachable ge f b locals k ins e m e' m' callers fuel :
  let cfg tail u w := mkConfig (block_frame f b locals tail u) callers w fuel in
  run_prefix ge f b locals k ins e m = Some (e',m') ->
  reachable ge (cfg ins e m) (cfg (skipn k ins) e' m') /\
    m_regions m' = m_regions m.
Proof.
  intro cfg. induction k as [|k IH] in ins, e, m |- *.
  - cbn [run_prefix skipn]. intro H. injection H as <- <-.
    split; [apply rt_refl|reflexivity].
  - destruct ins as [|i rest]; [discriminate|]. cbn [run_prefix skipn].
    destruct (local_step _ _ _ _) as [[u v]|] eqn:Step; [|discriminate].
    intros Run. destruct (IH rest u v Run) as [Steps Regions].
    destruct (local_step_sound _ _ _ _ _ _ Step) as [One Same].
    split; [|congruence]. eapply rt_trans; [|exact Steps]. apply rt_step, step_next.
    cbn [step cfg block_frame c_frame fr_at fr_doomed c_mem]. rewrite One.
    cbn beta iota zeta. unfold doomed_result. destruct i; try reflexivity.
    destruct k0, o; try reflexivity. destruct args as [|x [|y ys]]; reflexivity.
Qed.

(** ## Facts at the next instruction

    An ordinary instruction advances execution and validation
    by one step each. After a successful check we take a second
    execution step for the paired access before comparing facts
    with the validator again. *)

Lemma prefix_facts ge f b locals s k ins e m entry e' m' live :
  objects_fit (m_regions m) -> InterpSingle.I.locals_pos (block_frame f b locals ins e) ->
  facts_hold ge m e entry ->
  scan_to s k ins entry = Some (live,None) ->
  run_prefix ge f b locals k ins e m = Some (e',m') ->
  facts_hold ge m' e' live.
Proof.
  revert k ins e m entry. fix IH 1.
  intros [|k] ins e m entry Fit Locals Holds Scan Run.
  - clear IH. injection Scan as <-. injection Run as <- <-. exact Holds.
  - destruct ins as [|i rest]; [discriminate|]. cbn [scan_to] in Scan.
    cbn [run_prefix] in Run.
    destruct (checked_inst_rest s i rest entry) as [[tail after]|] eqn:Valid in Scan;
      [|discriminate].
    destruct (local_step _ _ _ _) as [[u v]|] eqn:Step in Run; [|discriminate].
    destruct (local_step_sound _ _ _ _ _ _ Step) as [One Same].
    pose proof (checked_width _ _ _ _ _ _ Valid) as Width.
    destruct (InterpSingle.I.pass_step _ _ _ _ _ _ _ _ _ _ _ _
      (block_frame f b locals rest u) Fit Locals (fun _ => Holds) Valid One eq_refl)
      as [[-> Next]|[a [-> Pair]]].
    + destruct (pass_special i).
      * destruct Width as [a [Eq _]]. apply (f_equal (@length inst)) in Eq. cbn in Eq. clear IH. lia.
      * exact (IH k rest u v after (eq_ind_r objects_fit Fit Same) Locals Next Scan Run).
    + destruct (pass_special i); [|apply (f_equal (@length inst)) in Width; cbn in Width; clear IH; lia].
      destruct k as [|k]; [discriminate|]. cbn [run_prefix] in Run.
      destruct (local_step _ _ _ _) as [[u1 v1]|] eqn:Step2 in Run; [|discriminate].
      destruct (local_step_sound _ _ _ _ _ _ Step2) as [Two More].
      pose proof (InterpSingle.I.pair_continue _ _ _ _ _ _ _ _ Pair Two) as Next.
      exact (IH k tail u1 v1 after (eq_ind_r objects_fit Fit (eq_trans More Same)) Locals Next Scan Run).
Qed.

(** Each single definition in scope must still name its earlier
    result. When the current instruction adds such a definition,
    validation ensures that it leaves its own single-definition
    operands unchanged. *)
Local Lemma advance_scope ge md f b locals i rest e m u v k :
  let fr := block_frame f b locals (i :: rest) e in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  is_reachable (fn_doms f) (b_label b) = true ->
  skipn k (b_insts b) = i :: rest ->
  objects_fit (m_regions m) -> scope_holds ge fr m ->
  inst_step ge fr m i = Some (IContinue u locals v) ->
  m_regions v = m_regions m ->
  scope_holds ge (block_frame f b locals rest u) v.
Proof.
  intros fr Md Fn Block Reach Point Fit Scope One Same.
  destruct (skipn_cons _ _ _ _ _ Point) as [Index [At Bound]].
  pose proof (member_block _ _ _ Md Fn Block) as Found.
  refine (scope_step _ _ fr (block_frame f b locals rest u) _ _ _ _ _ i Md Fn eq_refl Reach Found Index _ _
    (inst_step_env _ _ _ _ _ _ _ One) (persists_same _ _ Same) _ Scope).
  - unfold fr. cbn [block_frame fr_at fr_fn]. rewrite <- Point. apply point_site_exec; [exact Found|lia].
  - cbn [block_frame fr_at fr_fn]. rewrite <- At. apply point_site_exec; [exact Found|lia].
  - intros n Replay Single. exists fr, m, u, locals, v.
    split; [exact One|]. split; [reflexivity|]. split.
    + destruct (func_facts _ _ Md Fn) as [head [blocks [First [Intervals [_ Dom]]]]].
      intros a Use Once. symmetry. apply (inst_step_env _ _ _ _ _ _ _ One).
      exact (operand_not_defined _ _ _ _ _ _ _ First Intervals Dom Block Reach Index Use Once).
    + rewrite Same. exact (conj (persists_refl _) Fit).
Qed.

Lemma prefix_scope ge md f b locals k ins e m e' m' j :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  is_reachable (fn_doms f) (b_label b) = true ->
  skipn j (b_insts b) = ins ->
  objects_fit (m_regions m) -> scope_holds ge (block_frame f b locals ins e) m ->
  run_prefix ge f b locals k ins e m = Some (e',m') ->
  scope_holds ge (block_frame f b locals (skipn k ins) e') m'.
Proof.
  intros Md Fn Block Reach. induction k as [|k IH] in ins, j, e, m |- *.
  - intros _ _ Scope Run. injection Run as <- <-. exact Scope.
  - destruct ins as [|i rest]; [discriminate|]. cbn [run_prefix skipn].
    intros Point Fit Scope.
    destruct (local_step _ _ _ _) as [[u v]|] eqn:Step; [|discriminate].
    destruct (local_step_sound _ _ _ _ _ _ Step) as [One Same].
    destruct (skipn_cons _ _ _ _ _ Point) as [_ [After _]].
    apply (IH rest u v (S j) After); [now rewrite Same|].
    exact (advance_scope _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Block Reach Point Fit Scope One Same).
Qed.

(** ## Reaching a reused access

    We look up the pointer operand by proof name at the index
    of the access. The lookup excludes an access that belongs
    to the preceding check. The resulting site supplies the
    premises of the stack and allocated execution proofs. *)

Definition reuse_operand md f b k q :=
  match position_facts md f b k with
  | Some (live,None) => option_map f_p (fact_of q live)
  | _ => None
  end.

Theorem block_reuse_site ge md f b locals k e m e' m' i rest q x off need p :
  let start := block_frame f b locals (b_insts b) e in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  is_reachable (fn_doms f) (b_label b) = true ->
  objects_fit (m_regions m) -> InterpSingle.I.locals_pos start ->
  scope_holds ge start m ->
  (forall entry, entry_facts md f b = Some entry -> facts_hold ge m e entry) ->
  skipn k (b_insts b) = i :: rest -> raw_access i = Some (q,x,off,need) ->
  reuse_operand md f b k q = Some (Tmp p) ->
  run_prefix ge f b locals k (b_insts b) e m = Some (e',m') ->
  reuse_site ge md (block_frame f b locals (i :: rest) e') m' b i q p.
Proof.
  intros start Md Fn Block Reach Fit Pos Scope Incoming Here Raw Pointer Run.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as [entry [before [out [Entry [At _]]]]].
  unfold reuse_operand in Pointer. rewrite At in Pointer.
  destruct (pending_check _ _) as [check|] eqn:NoCheck; [discriminate|].
  destruct (standalone_position _ _ _ _ _ _ _ _ _ _ Md Fn Block Here NoCheck Raw)
    as [live [fa [Scan [Fact Site]]]].
  rewrite Scan in At. injection At as <-. rewrite Fact in Pointer. injection Pointer as Temp.
  apply Site; try reflexivity; [|exact Reach| |exact Temp].
  - apply scope_plain_of. rewrite <- Here.
    exact (prefix_scope _ _ _ _ _ _ _ _ _ _ _ 0 Md Fn Block Reach eq_refl Fit Scope Run).
  - unfold position_facts in Scan. rewrite Entry in Scan.
    exact (prefix_facts _ _ _ _ _ _ _ _ _ _ _ _ _ Fit Pos (Incoming _ Entry) Scan Run).
Qed.

(** At the first instruction of a function no earlier definition
    can dominate the program point. No jump targets the entry,
    so no facts can arrive from another block either. *)
Theorem entry_reuse_site ge md f b blocks locals k e m e' m' i rest q x off need p :
  checked_module md -> In (IFunc f) md -> fn_blocks f = b :: blocks ->
  objects_fit (m_regions m) -> InterpSingle.I.locals_pos (block_frame f b locals (b_insts b) e) ->
  skipn k (b_insts b) = i :: rest -> raw_access i = Some (q,x,off,need) ->
  reuse_operand md f b k q = Some (Tmp p) ->
  run_prefix ge f b locals k (b_insts b) e m = Some (e',m') ->
  reuse_site ge md (block_frame f b locals (i :: rest) e') m' b i q p.
Proof.
  intros Md Fn First Fit Pos Here Raw Pointer Run.
  assert (Block : In b (fn_blocks f)) by (rewrite First; now left).
  refine (block_reuse_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Block _ Fit Pos _ _
    Here Raw Pointer Run).
  - destruct (func_facts _ _ Md Fn) as [head [bs [Start [Intervals _]]]].
    rewrite First in Start. injection Start as <- <-. exact (dom_entry _ _ _ Intervals).
  - intros l k0 n site def Point Single Replay At Dom.
    pose proof (member_block _ _ _ Md Fn Block) as Found.
    pose proof (point_site_exec f _ _ 0 (b_jump b) Found (Nat.le_0_l _)) as Zero.
    cbn [fr_fn block_frame fr_at] in Point, At, Dom. cbn [skipn] in Zero. rewrite Zero in Point.
    injection Point as <- <-.
    pose proof (site_first _ _ _ _ _ _ At Dom) as Before.
    assert (Label : entry_label f = Some (b_label b)) by (unfold entry_label; now rewrite First).
    now rewrite (scope_entry _ _ _ _ _ _ Md Fn Label At) in Before.
  - intros entry Start.
    destruct (module_func _ _ Md Fn) as [_ [[head [bs [Eq NoEdge]]] _]].
    rewrite First in Eq. injection Eq as <- <-.
    unfold entry_facts in Start. rewrite First in Start.
    cbn [earlier_blocks] in Start. rewrite name_eqb_refl in Start.
    cbn [fold_left] in Start. injection Start as <-. unfold entry_live.
    rewrite (incoming_nil _ _ NoEdge).
    intros fa H. destruct (entry_kill_in _ _ _ H) as [[] _].
Qed.

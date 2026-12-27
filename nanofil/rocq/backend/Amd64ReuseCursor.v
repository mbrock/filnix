(** The [[validator]] can treat a check and an access as a
    single step. The [[interpreter]] visits both instructions.
    We relate the facts at successive instruction indices, even
    when one of those indices lies inside a pair. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Runtime Evidence Walk Steps Invariant Single Persistence Chain.
From Backend Require Import Amd64ReusePosition.
Import ListNotations.
Import InterpHull.P.I.
Local Open Scope nat_scope.

(** ## Advancing the scan

    At an ordinary instruction the next index receives the
    facts after validation. At a check it receives the facts
    from before the check and the check itself. Only after
    the paired access do we see the updated facts. *)

Definition cursor := option (list fact * option inst).

Inductive cursor_step s i rest : cursor -> cursor -> Prop :=
| StepSingle live after :
    checked_inst_rest s i rest live = Some (rest,after) ->
    cursor_step s i rest (Some (live,None)) (Some (after,None))
| StepCheck live a tail after :
    rest = a :: tail ->
    checked_inst_rest s i rest live = Some (tail,after) ->
    cursor_step s i rest (Some (live,None)) (Some (live,Some i))
| StepAccess live test after :
    checked_inst_rest s test (i :: rest) live = Some (rest,after) ->
    cursor_step s i rest (Some (live,Some test)) (Some (after,None)).

Lemma scan_step s ins entry out k i rest :
  walks s ins entry out -> skipn k ins = i :: rest ->
  cursor_step s i rest (scan_to s k ins entry) (scan_to s (S k) ins entry).
Proof.
  intros [fuel Walk]. revert ins entry k Walk.
  induction fuel as [|fuel IH]; intros [|head ins] entry k Walk Here;
    try (rewrite skipn_nil in Here; discriminate); try discriminate Walk.
  cbn [checked_insts] in Walk.
  destruct (checked_inst_rest s head ins entry) as [[tail after]|] eqn:Step; [|discriminate].
  pose proof (checked_width _ _ _ _ _ _ Step) as Width.
  destruct k as [|k].
  - injection Here as <- <-. cbn [scan_to]. rewrite Step. destruct (pass_special head).
    + destruct Width as [a [Eq _]]. eapply StepCheck; eassumption.
    + subst tail. now apply StepSingle.
  - cbn [scan_to]. rewrite Step. destruct (pass_special head).
    + destruct Width as [a [-> _]]. destruct k as [|k].
      * injection Here as <- <-. now apply StepAccess.
      * exact (IH tail after k Walk Here).
    + subst tail. exact (IH ins after k Walk Here).
Qed.

Lemma position_step md f b k i rest :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = i :: rest ->
  cursor_step (fn_src md f) i rest (position_facts md f b k) (position_facts md f b (S k)).
Proof.
  intros Md Fn Block Here.
  destruct (validated_entry _ _ _ Md Fn (member_block _ _ _ Md Fn Block))
    as [entry [out [Start [_ [_ Walk]]]]].
  unfold position_facts. rewrite Start. exact (scan_step _ _ _ _ _ _ _ Walk Here).
Qed.

(** ## Execution and validation

    A fact at the start of a step must hold in the current
    memory and environment. Between a check and its consumer
    the interpreter instead needs the claim about the pair.
    We index both cases by the answer of the static scan. *)

Definition cursor_holds ge m fr s ins (at_index : cursor) : Prop :=
  match at_index with
  | Some (live,None) => facts_hold ge m (fr_env fr) live
  | Some (live,Some check) =>
      exists a tail after, ins = a :: tail /\
        checked_inst_rest s check ins live = Some (tail,after) /\
        pair_claim ge m fr a after
  | None => False
  end.

Local Lemma tail_shorter (i : inst) rest : rest <> i :: rest.
Proof. intro H. apply (f_equal (@length inst)) in H. cbn in H. lia. Qed.

Lemma cursor_continue ge m fr s i rest before next e l m' fr' :
  cursor_step s i rest before next ->
  cursor_holds ge m fr s (i :: rest) before ->
  objects_fit (m_regions m) -> locals_pos fr ->
  inst_step ge fr m i = Some (IContinue e l m') -> fr_env fr' = e ->
  cursor_holds ge m' fr' s rest next.
Proof.
  intros Step At Fit Pos One Env.
  destruct Step as [live after Valid|live a tail after Shape Valid|live check after Valid];
    cbn [cursor_holds] in At |- *.
  - destruct (pass_step _ _ _ _ _ _ _ _ _ _ _ _ _ Fit Pos (fun _ => At) Valid One Env)
      as [[_ Holds]|[a [Eq _]]].
    + now rewrite Env.
    + exact (False_rect _ (tail_shorter _ _ Eq)).
  - destruct (pass_step _ _ _ _ _ _ _ _ _ _ _ _ _ Fit Pos (fun _ => At) Valid One Env)
      as [[Same _]|[access [Match Pair]]].
    + subst tail. exact (False_rect _ (tail_shorter _ _ Shape)).
    + exists access, tail, after. auto.
  - destruct At as [a [tail [post [Shape [Checked Pair]]]]].
    injection Shape as <- <-. rewrite Valid in Checked. injection Checked as <-.
    rewrite Env. exact (pair_continue _ _ _ _ _ _ _ _ Pair One).
Qed.

(** Calls and allocations discard every fact. A suspended caller
    therefore needs no extra record of its live facts when
    execution resumes after the call. *)
Local Lemma pair_reset s test i rest live after :
  relies s i = false ->
  checked_inst_rest s test (i :: rest) live = Some (rest,after) ->
  after = [].
Proof.
  intros Clear Valid. pose proof (relies_preserving _ _ Clear) as Drops.
  destruct (check_fact test) as [fa|] eqn:Fact.
  - destruct (access_fact_some _ _ Fact) as [fb Access].
    destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact Access Valid)
      as [a [Shape [_ ->]]].
    injection Shape as <-. unfold evidence_after. now rewrite Drops.
  - destruct (is_check_local test) eqn:Local.
    + destruct test as [q k o args| | | | | | | | | | ]; try discriminate Local.
      destruct k; try discriminate Local. destruct o; try discriminate Local.
      destruct args; try discriminate Local.
      destruct (checked_inst_rest_local_cov _ _ _ _ _ _ _ _ _ _ _ Valid)
        as [a [Shape [_ ->]]].
      injection Shape as <-. unfold evidence_after. now rewrite Drops.
    + destruct (pass_special test) eqn:Special.
      * destruct (pass_special_cases _ Special Fact) as [Bad|Function]; [congruence|].
        destruct test as [q k o args| | | | | | | | | | ]; try discriminate Function.
        destruct k; try discriminate Function. destruct o; try discriminate Function.
        exact (checked_inst_rest_function _ _ _ _ _ _ _ Valid).
      * rewrite checked_inst_rest_generic in Valid by exact Special.
        exact (False_rect _ (tail_shorter _ _ (proj1 (generic_rest_shape _ _ _ _ _ _ Valid)))).
Qed.

Lemma cursor_reset s i rest before next :
  cursor_step s i rest before next ->
  relies s i = false -> is_check_function i = false ->
  next = Some ([],None).
Proof.
  intros Step Clear Plain.
  destruct Step as [live after Valid|live a tail after Shape Valid|live check after Valid].
  - now rewrite (relies_false _ _ _ _ _ _ Clear Valid).
  - destruct (relies_false_rest _ _ _ _ _ _ Clear Plain Valid) as [-> _].
    exact (False_rect _ (tail_shorter _ _ Shape)).
  - now rewrite (pair_reset _ _ _ _ _ _ Clear Valid).
Qed.

(** ## The active frame

    The interpreter records the suffix of instructions remaining
    in the block. The length of that suffix determines the index.
    A frame waiting to trap after an early check failure makes
    no claim about the facts at its current index. *)

Definition frame_cursor ge md fr m :=
  fr_doomed fr = None ->
  let f := fr_fn fr in
  match fr_at fr with
  | Exec l ins _ =>
      exists b k, find_block l (fn_blocks f) = Some b /\
        skipn k (b_insts b) = ins /\ k <= length (b_insts b) /\
        cursor_holds ge m fr (fn_src md f) ins (position_facts md f b k)
  | _ => True
  end.

Lemma cursor_at ge md fr m b k ins j :
  frame_cursor ge md fr m -> fr_doomed fr = None ->
  fr_at fr = Exec (b_label b) ins j ->
  find_block (b_label b) (fn_blocks (fr_fn fr)) = Some b ->
  skipn k (b_insts b) = ins -> k <= length (b_insts b) ->
  cursor_holds ge m fr (fn_src md (fr_fn fr)) ins (position_facts md (fr_fn fr) b k).
Proof.
  intros Cursor Clear At Found Here Bound. specialize (Cursor Clear).
  cbv zeta in Cursor. rewrite At in Cursor.
  destruct Cursor as [b' [n [Label [Tail [Limit Holds]]]]].
  rewrite Found in Label. injection Label as <-.
  pose proof (length_skipn k (b_insts b)) as K.
  pose proof (length_skipn n (b_insts b)) as N.
  rewrite Here in K. rewrite Tail in N. now replace k with n by lia.
Qed.

Lemma cursor_after_continue ge md fr m l i rest j e locals m' :
  checked_module md -> In (IFunc (fr_fn fr)) md ->
  frame_cursor ge md fr m -> fr_doomed fr = None ->
  fr_at fr = Exec l (i :: rest) j -> objects_fit (m_regions m) -> locals_pos fr ->
  inst_step ge fr m i = Some (IContinue e locals m') ->
  frame_cursor ge md (mkFrame (fr_fn fr) e locals None (Exec l rest j)) m'.
Proof.
  intros Md Fn Cursor Clear At Fit Pos Step _. specialize (Cursor Clear).
  cbv zeta in Cursor. rewrite At in Cursor.
  destruct Cursor as [b [k [Found [Here [_ Holds]]]]].
  destruct (skipn_cons _ _ _ _ _ Here) as [_ [Tail Bound]].
  pose proof (proj1 (find_block_in _ _ _ Found)) as Block.
  pose proof (position_step _ _ _ _ _ _ Md Fn Block Here) as Advance.
  exists b, (S k). split; [exact Found|]. split; [exact Tail|]. split; [exact Bound|].
  eapply cursor_continue; [exact Advance|exact Holds|exact Fit|exact Pos|exact Step|reflexivity].
Qed.

Lemma cursor_after_reset ge md f b k i rest l j e locals why m :
  checked_module md -> In (IFunc f) md ->
  find_block l (fn_blocks f) = Some b ->
  skipn k (b_insts b) = i :: rest ->
  relies (fn_src md f) i = false -> is_check_function i = false ->
  frame_cursor ge md (mkFrame f e locals why (Exec l rest j)) m.
Proof.
  intros Md Fn Found Here Clear Plain _.
  destruct (skipn_cons _ _ _ _ _ Here) as [_ [Tail Bound]].
  pose proof (proj1 (find_block_in _ _ _ Found)) as Block.
  pose proof (position_step _ _ _ _ _ _ Md Fn Block Here) as Advance.
  exists b, (S k). split; [exact Found|]. split; [exact Tail|]. split; [exact Bound|].
  cbn [fr_fn]. rewrite (cursor_reset _ _ _ _ _ Advance Clear Plain).
  exact (facts_hold_nil _ _ _).
Qed.

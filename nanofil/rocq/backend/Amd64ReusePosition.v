(** The [[validator]] can consume an access with its preceding
    check or authorize it with an older proof. Given a block and
    instruction index, we recover the facts the validator saw
    there. When the access stands alone, these facts identify the
    pointer that fusion will reload. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Backend Require Import Amd64ProofSources Amd64ProofPrefix Amd64ReusedPlan.
Import ListNotations.
Local Open Scope nat_scope.

(** ## The table at block entry

    A block sees the exit facts of earlier blocks. A predecessor
    that occurs later in the function has no entry yet. We replay
    exactly the part of the fold that precedes the requested block. *)

Fixpoint earlier_blocks l bs :=
  match bs with
  | [] => []
  | b :: rest =>
      if name_eqb (b_label b) l then [] else b :: earlier_blocks l rest
  end.

Definition entry_facts md f b :=
  let before := earlier_blocks (b_label b) (fn_blocks f) in
  match fold_left (pass_block (fn_src md f) f) before (Some []) with
  | Some exits => Some (entry_live f exits b)
  | None => None
  end.

Local Lemma earlier_split bs l b :
  find_block l bs = Some b ->
  exists rest, bs = earlier_blocks l bs ++ b :: rest.
Proof.
  induction bs as [|head bs IH]; [discriminate|].
  cbn [find_block earlier_blocks]. destruct (name_eqb (b_label head) l).
  - intro H. injection H as <-. now exists bs.
  - intro H. destruct (IH H) as [rest Cut]. exists rest. cbn [app]. now f_equal.
Qed.

Local Lemma distinct_parts left right x y :
  no_dups (map b_label (left ++ right)) = true ->
  In x left -> In y right -> name_eqb (b_label x) (b_label y) = false.
Proof.
  induction left as [|head left IH]; [contradiction|].
  cbn [app map no_dups]. intros Distinct [<-|InTail] Member;
    apply andb_true_iff in Distinct as [Fresh More].
  - apply negb_true_iff in Fresh. apply (mem_false _ _ Fresh).
    apply in_map, in_or_app. now right.
  - now apply IH.
Qed.

(** Distinct block labels ensure that later updates do not
    replace any entry in the earlier table. We can therefore
    read the source and dominance of each earlier fact from
    the final table. *)
Local Lemma exits_subset s f left right before after :
  no_dups (map b_label (left ++ right)) = true ->
  fold_left (pass_block s f) left (Some []) = Some before ->
  fold_left (pass_block s f) right (Some before) = Some after ->
  forall l fs, lookup l before = Some fs -> lookup l after = Some fs.
Proof.
  intros Distinct Prefix Suffix l fs Hit.
  rewrite (pass_fold_keeps s f right before after l Suffix); [exact Hit|].
  intros y Y. destruct (name_eqb l (b_label y)) eqn:Eq; [|reflexivity].
  apply term_eqb_eq in Eq. subst l.
  rewrite (pass_fold_keeps s f left [] before (b_label y) Prefix) in Hit; [discriminate|].
  intros x X. rewrite name_eqb_sym. exact (distinct_parts _ _ _ _ Distinct X Y).
Qed.

Theorem validated_entry md f b :
  checked_module md -> In (IFunc f) md -> find_block (b_label b) (fn_blocks f) = Some b ->
  exists entry out, entry_facts md f b = Some entry /\
    sourced f entry /\ live_dom f (b_label b) 0 entry /\
    walks (fn_src md f) (b_insts b) entry out.
Proof.
  intros Md Fn Block.
  pose proof (proj1 (find_block_in _ _ _ Block)) as InBlock.
  destruct (module_func _ _ Md Fn) as [Distinct [_ [exits Run]]].
  destruct (earlier_split _ _ _ Block) as [rest Cut].
  pose proof Run as Fold. unfold pass_exits in Fold. rewrite Cut, fold_left_app in Fold.
  unfold entry_facts.
  destruct (fold_left _ _ (Some [])) as [before|] eqn:Prefix;
    [|rewrite pass_fold_none in Fold; discriminate].
  rewrite Cut in Distinct.
  pose proof (exits_subset _ _ _ _ _ _ Distinct Prefix Fold) as Subset.
  cbn [fold_left] in Fold. rewrite pass_block_some in Fold.
  destruct (checked_insts _ _ _ _) as [out|] eqn:Walk;
    [|rewrite pass_fold_none in Fold; discriminate].
  exists (entry_live f before b), out. split; [reflexivity|]. split.
  - apply entry_sources. intros l fs H. exact (exit_sources _ _ _ Run l fs (Subset _ _ H)).
  - split; [|eexists; exact Walk].
    apply (entry_dom _ _ _ _ Md Fn InBlock).
    intros bp fs B H. exact (pass_exits_dom _ _ _ Md Fn Run bp fs B (Subset _ _ H)).
Qed.

(** ## Counting instructions in a block

    A special step takes the check and its consumer together.
    The second instruction cannot start another pair. Looking
    back one instruction is therefore enough to tell whether
    the current index starts a step. *)

Definition pending_check ins k :=
  match k with
  | O => None
  | S j => match nth_error ins j with
           | Some i => if pass_special i then Some i else None
           | None => None
           end
  end.

Local Lemma covered_plain a q lo hi r al :
  covered_access a q lo hi r al = true -> pass_special a = false.
Proof.
  unfold covered_access. destruct (raw_access a) as [[[[p x] off] need]|] eqn:Raw;
    [|discriminate].
  intros _. exact (raw_access_not_special _ _ Raw).
Qed.

Lemma checked_width s i rest live rest' live' :
  checked_inst_rest s i rest live = Some (rest',live') ->
  if pass_special i then exists a, rest = a :: rest' /\ pass_special a = false
  else rest' = rest.
Proof.
  intro Valid. destruct (pass_special i) eqn:Special.
  2: { rewrite checked_inst_rest_generic in Valid by exact Special.
       exact (proj1 (generic_rest_shape _ _ _ _ _ _ Valid)). }
  destruct (check_fact i) as [fa|] eqn:Fact.
  - destruct (access_fact_some _ _ Fact) as [fb Access].
    destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact Access Valid)
      as [a [-> [Use _]]].
    exists a. split; [reflexivity|]. destruct a; try reflexivity.
    apply andb_true_iff in Use as [Cover _]. exact (covered_plain _ _ _ _ _ _ Cover).
  - destruct (pass_special_cases _ Special Fact) as [Local|Function].
    + destruct i as [q k o args| | | | | | | | | | ]; try discriminate Local.
      destruct k; try discriminate Local. destruct o; try discriminate Local.
      destruct args; try discriminate Local.
      destruct (checked_inst_rest_local_cov _ _ _ _ _ _ _ _ _ _ _ Valid)
        as [a [-> [Cover _]]].
      exists a. exact (conj eq_refl (covered_plain _ _ _ _ _ _ Cover)).
    + destruct i as [q k o args| | | | | | | | | | ]; try discriminate Function.
      destruct k; try discriminate Function. destruct o; try discriminate Function.
      destruct (checked_inst_rest_function_rest _ _ _ _ _ _ _ Valid) as [_ [r [xs ->]]].
      eexists. split; reflexivity.
Qed.

(** The scan returns the live facts just before the step that
    covers index k. It also returns the check itself when k is
    the second instruction of that step. *)
Fixpoint scan_to (s : src) (k : nat) (ins : list inst) (live : list fact)
    : option (list fact * option inst) :=
  match k with
  | O => Some (live,None)
  | S j =>
      match ins with
      | [] => None
      | i :: rest =>
          match checked_inst_rest s i rest live with
          | None => None
          | Some (rest',live') =>
              if pass_special i then
                match j with
                | O => Some (live,Some i)
                | S n => scan_to s n rest' live'
                end
              else scan_to s j rest' live'
          end
      end
  end.

Definition step_tail prev (tail : list inst) :=
  match prev with None => tail | Some i => i :: tail end.

Local Lemma prefix_cons s i rest entry rest' live' tail live :
  checked_inst_rest s i rest entry = Some (rest',live') ->
  validation_prefix s rest' live' tail live ->
  validation_prefix s (i :: rest) entry tail live.
Proof.
  intros Valid Prefix. induction Prefix.
  - exact (ValidationNext _ _ _ _ _ _ _ _ (ValidationStart _ _ _) Valid).
  - eapply ValidationNext; eassumption.
Qed.

Lemma scan_walk s ins entry out k :
  walks s ins entry out -> k <= length ins ->
  let prev := pending_check ins k in
  exists live, scan_to s k ins entry = Some (live,prev) /\
    validation_prefix s ins entry (step_tail prev (skipn k ins)) live /\
    walks s (step_tail prev (skipn k ins)) live out.
Proof.
  intros [fuel Walk]. revert ins entry k Walk.
  induction fuel as [|fuel IH]; intros ins entry [|k] Walk Bound prev.
  1,3: exists entry; split; [reflexivity|split; [constructor|eexists; exact Walk]].
  all: destruct ins as [|i rest]; [inversion Bound|].
  - discriminate.
  - cbn [checked_insts] in Walk.
    destruct (checked_inst_rest s i rest entry) as [[rest' live']|] eqn:Step; [|discriminate].
    pose proof (checked_width _ _ _ _ _ _ Step) as Width.
    unfold prev. cbn [scan_to skipn]. rewrite Step.
    destruct (pass_special i) eqn:Special.
    + destruct Width as [a [-> Plain]]. destruct k as [|k].
      * cbn [pending_check nth_error]. rewrite Special.
        exists entry. split; [reflexivity|]. split; [constructor|].
        exists (S fuel). cbn [checked_insts step_tail skipn]. now rewrite Step.
      * replace (pending_check (i :: a :: rest') (S (S k))) with (pending_check rest' k).
        2: { destruct k; [cbn [pending_check nth_error]; now rewrite Plain|reflexivity]. }
        destruct (IH rest' live' k Walk ltac:(cbn in Bound; lia))
          as [live [Scan [Prefix Continue]]].
        exists live. exact (conj Scan (conj (prefix_cons _ _ _ _ _ _ _ _ Step Prefix) Continue)).
    + subst rest'. replace (pending_check (i :: rest) (S k)) with (pending_check rest k).
      2: { destruct k; [cbn [pending_check nth_error]; now rewrite Special|reflexivity]. }
      destruct (IH rest live' k Walk ltac:(cbn in Bound; lia))
        as [live [Scan [Prefix Continue]]].
      exists live. exact (conj Scan (conj (prefix_cons _ _ _ _ _ _ _ _ Step Prefix) Continue)).
Qed.

(** ## The prefix at a known position

    Each step preserves dominance of the live facts. The
    instruction index advances by the width of the step, so
    the length of the unconsumed suffix determines the index
    where these facts hold. *)

Local Lemma prefix_dominance md f b entry tail live :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  live_dom f (b_label b) 0 entry ->
  validation_prefix (fn_src md f) (b_insts b) entry tail live ->
  exists k, skipn k (b_insts b) = tail /\ k <= length (b_insts b) /\
    live_dom f (b_label b) k live.
Proof.
  intros Md Fn Block Start Prefix. induction Prefix.
  - exists 0. split; [reflexivity|]. split; [lia|exact Start].
  - destruct IHPrefix as [j [At [_ Dom]]].
    destruct (skipn_cons _ _ _ _ _ At) as [Index [After Bound]].
    pose proof (pass_step_dom _ _ _ _ _ _ _ _ _ Md Fn Block Index H Dom) as Next.
    destruct (proj1 (pass_live_after _ _ _ _ _ _ H)) as [->|[a ->]].
    + exists (S j). auto.
    + destruct (skipn_cons _ _ _ _ _ After) as [_ [Suffix Length]].
      exists (S (S j)). split; [exact Suffix|]. split; [exact Length|].
      exact (live_dom_mono _ _ _ _ _ (le_S _ _ (le_n _)) Next).
Qed.

Lemma member_block md f b :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  find_block (b_label b) (fn_blocks f) = Some b.
Proof.
  intros Md Fn Block.
  assert (Found : exists x, find_block (b_label b) (fn_blocks f) = Some x).
  { clear Md Fn. induction (fn_blocks f) as [|x bs IH]; [contradiction|].
    cbn [find_block]. destruct (name_eqb (b_label x) (b_label b)) eqn:Eq; [eauto|].
    destruct Block as [->|Here]; [now rewrite name_eqb_refl in Eq|now apply IH]. }
  destruct Found as [x Found].
  rewrite Found. f_equal. symmetry.
  exact (find_block_unique _ _ _ _ (proj1 (module_func _ _ Md Fn)) Found Block eq_refl).
Qed.

Definition position_facts md f b k :=
  match entry_facts md f b with
  | Some entry => scan_to (fn_src md f) k (b_insts b) entry
  | None => None
  end.

Theorem validated_position md f b k i rest :
  let ins := b_insts b in
  let prev := pending_check ins k in
  let tail := step_tail prev (i :: rest) in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k ins = i :: rest ->
  exists entry live out,
    entry_facts md f b = Some entry /\ position_facts md f b k = Some (live,prev) /\
    sourced f entry /\ validation_prefix (fn_src md f) ins entry tail live /\
    live_dom f (b_label b) k live /\ walks (fn_src md f) tail live out.
Proof.
  intros ins prev tail Md Fn Block Here.
  pose proof (member_block _ _ _ Md Fn Block) as Found.
  destruct (validated_entry _ _ _ Md Fn Found)
    as [entry [out [Entry [Sources [Start Walk]]]]].
  destruct (skipn_cons _ _ _ _ _ Here) as [_ [_ Bound]].
  destruct (scan_walk _ _ _ _ k Walk ltac:(fold ins; lia))
    as [live [Scan [Prefix Continue]]].
  fold ins prev in Scan, Prefix, Continue. rewrite Here in Prefix, Continue.
  exists entry, live, out. split; [exact Entry|]. split.
  - unfold position_facts. now rewrite Entry.
  - split; [exact Sources|]. split; [exact Prefix|]. split; [|exact Continue].
    destruct (prefix_dominance _ _ _ _ _ _ Md Fn Block Start Prefix) as [j [At [Limit Dom]]].
    refine (live_dom_mono _ _ _ _ _ _ Dom).
    fold ins in At, Limit.
    pose proof (length_skipn j ins) as J. pose proof (length_skipn k ins) as K.
    rewrite At in J. rewrite Here in K. destruct prev; cbn [step_tail length] in *; lia.
Qed.

(** ## Reading the fact of a reused access

    A raw instruction with a pending check is the second half
    of a pair. Otherwise validation has found a live fact by
    proof name. The position in the block determines that fact
    independently of the current machine state. *)

Lemma paired_position md f b k i rest test :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = i :: rest ->
  pending_check (b_insts b) k = Some test ->
  exists entry live after,
    entry_facts md f b = Some entry /\
    position_facts md f b k = Some (live,Some test) /\
    validation_prefix (fn_src md f) (b_insts b) entry (test :: i :: rest) live /\
    checked_inst_rest (fn_src md f) test (i :: rest) live = Some (rest,after) /\
    validation_prefix (fn_src md f) (b_insts b) entry rest after.
Proof.
  intros Md Fn Block Here Pending.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as [entry [live [out [Entry [At [_ [Prefix [_ Walk]]]]]]]].
  rewrite Pending in At, Prefix, Walk.
  assert (Special : pass_special test = true).
  { unfold pending_check in Pending. destruct k as [|j]; [discriminate|].
    destruct (nth_error _ _) as [c|]; [|discriminate].
    destruct (pass_special c) eqn:S; [|discriminate]. now injection Pending as <-. }
  cbn [step_tail] in Walk.
  destruct (walks_cons _ _ _ _ _ Walk) as [tail [after [Valid _]]].
  pose proof (checked_width _ _ _ _ _ _ Valid) as Width. rewrite Special in Width.
  destruct Width as [a [Eq _]]. injection Eq as _ <-.
  exists entry, live, after. split; [exact Entry|]. split; [exact At|].
  split; [exact Prefix|]. split; [exact Valid|].
  exact (ValidationNext _ _ _ _ _ _ _ _ Prefix Valid).
Qed.

Theorem standalone_position md f b k i rest q x off need :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = i :: rest ->
  pending_check (b_insts b) k = None ->
  raw_access i = Some (q,x,off,need) ->
  exists live fa,
    position_facts md f b k = Some (live,None) /\ fact_of q live = Some fa /\
    forall ge fr m p, fr_fn fr = f ->
      fr_at fr = Exec (b_label b) (i :: rest) (b_jump b) ->
      fr_doomed fr = None -> scope_plain ge fr m ->
      is_reachable (fn_doms f) (b_label b) = true ->
      facts_hold ge m (fr_env fr) live -> f_p fa = Tmp p ->
      reuse_site ge md fr m b i q p.
Proof.
  intros Md Fn Block Here NoCheck Raw.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as [entry [live [out [Entry [At [Source [Prefix [Dom Walk]]]]]]]].
  rewrite NoCheck in At, Prefix, Walk. cbn [step_tail] in Prefix, Walk.
  destruct (walks_cons _ _ _ _ _ Walk) as [tail [after [Valid _]]].
  pose proof Valid as Generic.
  rewrite checked_inst_rest_generic in Generic by exact (raw_access_not_special _ _ Raw).
  destruct (generic_rest_shape _ _ _ _ _ _ Generic) as [-> [_ Lookup]].
  destruct (Lookup _ _ _ _ Raw) as [fa [Found _]].
  exists live, fa. split; [exact At|]. split; [exact Found|].
  intros ge fr m p Function Point Clear Scope Reach Holds Temp.
  unfold reuse_site. rewrite Function.
  split; [exact Md|]. split; [exact Fn|]. split; [exact Block|]. split; [exact Reach|].
  split; [exact Scope|]. split; [exact Clear|].
  exists (Z.of_nat k), entry, live, after, rest, fa.
  split; [exact Point|]. split.
  - rewrite Point, <- Here. apply point_site_exec; [exact (member_block _ _ _ Md Fn Block)|].
    destruct (skipn_cons _ _ _ _ _ Here) as [_ [_ Bound]]. lia.
  - split; [exact Holds|]. split; [exact (Dom Reach)|].
    exact (conj Source (conj Prefix (conj Valid (conj Found Temp)))).
Qed.

(** A reused [[check]] may come from an earlier block. In this
    case the compiler looks up the pointer in a table of proofs
    with one definition. We show that the pointer it finds is
    the one named by the [[validator]]'s live fact, even after
    the compiler prepares the blocks for fusion. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Invariant.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Counting definitions

    The backend records a bit at each name it sees. The second
    occurrence sets the bit, which stays set for all later
    occurrences. A clear bit rules out two different definitions
    with that name. *)

Local Lemma count_small q ds m :
  Fuse.multiple
    (fold_left (fun m n => nm_add n (nm_mem n m) m) (map fst ds) m) q = false ->
  length (filter (fun d : name * def => name_eqb q (fst d)) ds) +
    match nm_find q m with None => 0 | Some false => 1 | Some true => 2 end <= 1.
Proof.
  revert m. induction ds as [|[n d] ds IH]; intro m.
  - cbn [fold_left map Fuse.multiple filter length].
    unfold Fuse.multiple. destruct (nm_find q m) as [[]|]; cbn; congruence || lia.
  - cbn [fold_left map filter fst]. intro H. apply IH in H. rewrite nm_find_add in H.
    destruct (name_eqb q n) eqn:Eq; [|exact H].
    apply term_eqb_eq in Eq. subst n. unfold nm_mem in H.
    destruct (nm_find q m) as [[]|]; cbn [length] in *; lia.
Qed.

Local Lemma one_definition q (ds : list (name * def)) x y :
  Fuse.multiple (Fuse.counted (map fst ds)) q = false ->
  In (q,x) ds -> In (q,y) ds -> x = y.
Proof.
  intros Count X Y. pose proof (count_small q ds nm_empty Count) as Small.
  rewrite nm_find_empty in Small.
  assert (Member : forall z, In (q,z) ds ->
    In (q,z) (filter (fun d => name_eqb q (fst d)) ds)).
  { intros z Z. apply filter_In. split; [exact Z|apply name_eqb_refl]. }
  apply Member in X, Y.
  destruct (filter _ ds) as [|u [|v rest]]; cbn in X, Y, Small; try lia; intuition congruence.
Qed.

Local Lemma defined_names f :
  Fuse.defined_names (fn_params f) (fn_blocks f) = map fst (all_defs f).
Proof.
  unfold Fuse.defined_names, all_defs. rewrite map_app, map_map. f_equal.
  induction (fn_blocks f) as [|b bs IH]; [reflexivity|].
  cbn [flat_map]. rewrite map_app, <- IH, map_app, map_map. f_equal. f_equal.
  - apply map_ext. intros []; reflexivity.
  - induction (b_insts b) as [|i rest IH']; [reflexivity|].
    cbn [flat_map]. now rewrite map_app, map_map, IH'.
Qed.

(** ## Finding the defining check

    Preparing a block removes location markers and turns a
    scheduled check into a check of its whole range. Neither
    operation changes the pointer in the recorded fact. *)

Definition source_in bs fa :=
  exists b i, In b bs /\ In i (b_insts b) /\ check_fact i = Some fa.

Lemma prepared_source bs fa :
  source_in bs fa -> source_in (map Fuse.prepared_block bs) fa.
Proof.
  intros [b [i [Block [Inst Check]]]]. exists (Fuse.prepared_block b).
  destruct i as [q k o args| | | | | | | | | | ]; try discriminate.
  destruct k; try discriminate. destruct o; try discriminate.
  all: eexists; split; [now apply in_map|];
    split; [apply in_flat_map; eexists; split; [exact Inst|left; reflexivity]|].
  all: try exact Check.
Qed.

Local Lemma check_defines i fa :
  check_fact i = Some fa -> In (f_q fa,A) (inst_temp_defs i).
Proof.
  destruct i as [q k o args| | | | | | | | | | ]; try discriminate.
  destruct k, o; try discriminate; destruct args as [|a1 [|a2 [|a3 [|a4 rest]]]];
    try discriminate; intro H; injection H as <-; left; reflexivity.
Qed.

Local Lemma check_unique f fa fb :
  Fuse.multiple (Fuse.counted (Fuse.defined_names (fn_params f) (fn_blocks f))) (f_q fa) = false ->
  source_in (fn_blocks f) fa -> source_in (fn_blocks f) fb -> f_q fa = f_q fb ->
  fa = fb.
Proof.
  assert (Origin : forall b i fact, In b (fn_blocks f) -> In i (b_insts b) ->
      check_fact i = Some fact -> In (f_q fact,DInst i) (all_defs f)).
  { intros b i fact Block Inst Check. unfold all_defs. apply in_or_app. right.
    apply in_flat_map. exists b. split; [exact Block|]. apply in_or_app. right.
    apply in_flat_map. exists i. split; [exact Inst|].
    apply in_map_iff. exists (f_q fact,A). split; [reflexivity|now apply check_defines]. }
  rewrite defined_names.
  intros Count [b [i [B [I X]]]] [c [j [C [J Y]]]] Eq.
  pose proof (Origin _ _ _ C J Y) as Def. rewrite <- Eq in Def.
  pose proof (one_definition _ _ _ _ Count (Origin _ _ _ B I X) Def) as D. congruence.
Qed.

(** Each table entry was added while visiting some check in the
    function. That check defined the proof name exactly once. *)
Local Lemma lookup_fold {X} (step : nmap value -> X -> nmap value)
    (xs : list X) m q p (P : Prop) :
  nm_find q (fold_left step xs m) = Some p ->
  (forall x u, In x xs -> nm_find q (step u x) = Some p -> nm_find q u = Some p \/ P) ->
  nm_find q m = Some p \/ P.
Proof.
  revert m. induction xs as [|x xs IH]; intros m Found Add.
  - now left.
  - cbn [fold_left] in Found.
    destruct (IH _ Found (fun y u InY => Add y u (or_intror InY))) as [Hit|Done].
    + exact (Add x m (or_introl eq_refl) Hit).
    + now right.
Qed.

Definition unique_source f q p :=
  let names := Fuse.defined_names (fn_params f) (fn_blocks f) in
  Fuse.multiple (Fuse.counted names) q = false /\
  exists fa, source_in (fn_blocks f) fa /\ f_q fa = q /\ f_p fa = p.

Lemma single_source f q p :
  nm_find q (Fuse.single_proofs (fn_params f) (fn_blocks f)) = Some p ->
  unique_source f q p.
Proof.
  unfold Fuse.single_proofs. set (m := Fuse.counted _). intro Found.
  cut (nm_find q nm_empty = Some p \/ unique_source f q p).
  { rewrite nm_find_empty. intuition congruence. }
  refine (lookup_fold _ _ _ _ _ _ Found _). intros b u Block Hit.
  refine (lookup_fold _ _ _ _ _ _ Hit _). intros i v Inst Add.
  destruct i as [d k o args| | | | | | | | | | ]; try now left.
  destruct k; try now left. destruct o; try now left.
  all: destruct args as [|x [|y [|z rest]]]; try now left.
  all: try (destruct x; try now left).
  all: try (destruct y; try now left).
  all: destruct (Fuse.multiple m d) eqn:One; [now left|].
  all: repeat match type of Add with
       | context [if ?c then _ else _] => destruct c; [now left|]
       end.
  all: rewrite nm_find_add in Add; destruct (name_eqb q d) eqn:Eq; [|now left].
  all: apply term_eqb_eq in Eq; subst d; injection Add as <-; right; split; [exact One|].
  all: eexists; split; [exists b; eexists; split; [exact Block|split; [exact Inst|reflexivity]]|].
  all: split; reflexivity.
Qed.

Definition single_table f :=
  Fuse.single_proofs (fn_params f) (map Fuse.prepared_block (fn_blocks f)).

Theorem single_table_agrees f fa p :
  source_in (fn_blocks f) fa ->
  nm_find (f_q fa) (single_table f) = Some p -> f_p fa = p.
Proof.
  intros Src Hit.
  set (g := mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f)
            (map Fuse.prepared_block (fn_blocks f))).
  destruct (single_source g _ _ Hit) as [Count [fb [Other [Eq Pointer]]]].
  rewrite (check_unique g fa fb Count (prepared_source _ _ Src) Other (eq_sym Eq)).
  exact Pointer.
Qed.

(** ## Carrying facts across blocks

    A block inherits facts from the intersection of its incoming
    sets. The evidence pass can keep an earlier fact or add the
    one established by the current check. Thus every fact in the
    exit table has a defining check in the function. *)

Definition sourced f live := forall fa, In fa live -> source_in (fn_blocks f) fa.

Lemma source_step s f b i rest live rest' live' :
  In b (fn_blocks f) -> In i (b_insts b) -> sourced f live ->
  checked_inst_rest s i rest live = Some (rest',live') -> sourced f live'.
Proof.
  intros Block Inst Old Valid fa Member.
  destruct (proj2 (pass_live_after _ _ _ _ _ _ Valid) _ Member) as [Earlier|New].
  - now apply Old.
  - exists b, i. auto.
Qed.

Local Lemma checked_sources s f b fuel ins live out :
  In b (fn_blocks f) -> incl ins (b_insts b) -> sourced f live ->
  checked_insts s fuel ins live = Some out -> sourced f out.
Proof.
  intro Block. revert ins live. induction fuel as [|fuel IH]; intros [|i rest] live Sub Old Run;
    try now injection Run as <-.
  - discriminate.
  - cbn [checked_insts] in Run.
    destruct (checked_inst_rest s i rest live) as [[rest' live']|] eqn:Step; [|discriminate].
    refine (IH rest' live' _ (source_step _ _ b _ _ _ _ _ Block
      (Sub i (or_introl eq_refl)) Old Step) Run).
    intros x X. apply Sub. right.
    destruct (proj1 (pass_live_after _ _ _ _ _ _ Step)) as [<-|[a ->]]; [exact X|now right].
Qed.

Definition sourced_exits f (exits : list (name * list fact)) :=
  forall l fs, lookup l exits = Some fs -> sourced f fs.

Lemma entry_sources f exits b :
  sourced_exits f exits -> sourced f (entry_live f exits b).
Proof.
  intros Sources fa F. unfold entry_live in F. apply entry_kill_in in F as [Meet _].
  unfold evidence_meet in Meet.
  destruct (map (edge_set exits) (incoming (fn_blocks f) (b_label b)))
    as [|fs rest] eqn:Sets; [contradiction|].
  apply filter_In in Meet as [InSet _].
  assert (Member : In fs (map (edge_set exits) (incoming (fn_blocks f) (b_label b)))).
  { rewrite Sets. now left. }
  apply in_map_iff in Member as [[l poll] [<- _]].
  unfold edge_set in InSet. cbn [fst snd] in InSet. destruct poll; [contradiction|].
  destruct (lookup l exits) as [out|] eqn:Out; [exact (Sources l _ Out fa InSet)|contradiction].
Qed.

Local Lemma fold_sources s f exits bs :
  incl bs (fn_blocks f) -> forall ex, sourced_exits f ex ->
    fold_left (pass_block s f) bs (Some ex) = Some exits -> sourced_exits f exits.
Proof.
  intro Sub. induction bs as [|b bs IH]; intros ex Old Run.
  - now injection Run as <-.
  - cbn [fold_left] in Run. rewrite pass_block_some in Run.
    destruct (checked_insts _ _ _ _) as [out|] eqn:Block;
      [|rewrite pass_fold_none in Run; discriminate].
    refine (IH (fun x X => Sub x (or_intror X)) _ _ Run).
    intros l fs Hit. rewrite lookup_put_name in Hit.
    destruct (name_eqb l (b_label b)); [|exact (Old l fs Hit)].
    injection Hit as <-.
    exact (checked_sources s f b _ _ _ _ (Sub b (or_introl eq_refl))
            (incl_refl _) (entry_sources _ _ b Old) Block).
Qed.

Theorem exit_sources s f exits :
  pass_exits s f = Some exits -> sourced_exits f exits.
Proof.
  apply (fold_sources s f exits (fn_blocks f) (incl_refl _) []).
  intros l fs H. discriminate.
Qed.

(** These are the entry facts at the moment the pass visits a
    block. Looking up predecessors in the final exit table could
    admit facts from blocks it has yet to visit. *)
Theorem block_sources s f exits b :
  pass_exits s f = Some exits -> no_dups (map b_label (fn_blocks f)) = true ->
  In b (fn_blocks f) ->
  exists earlier out, lookup (b_label b) exits = Some out /\
    sourced f (entry_live f earlier b) /\
    checked_insts s (S (length (b_insts b))) (b_insts b) (entry_live f earlier b) = Some out.
Proof.
  intros Run Distinct InBlock.
  destruct (pass_fold s f (fn_blocks f) [] exits Run Distinct (fun _ _ => eq_refl) b InBlock)
    as [earlier [out [Subset [Hit Walk]]]].
  exists earlier, out. split; [exact Hit|]. split; [|exact Walk].
  apply entry_sources. intros l fs Found. exact (exit_sources _ _ _ Run l fs (Subset _ _ Found)).
Qed.

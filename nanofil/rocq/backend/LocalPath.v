(** A linked execution alternates between instructions in this file
    and calls into other files. Each return has to restore the caller's
    typing evidence and preserve every older local. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
Local Open Scope Z_scope.
(** The first step preserves the exclusivity that the next step needs. *)
Lemma compose m u t : intact m u -> intact u t -> intact m t.
Proof.
  intros A B b n H At Own. destruct (A b n H At Own) as [U Same].
  destruct (B b n H U (fun i I => proj1 (Same i I))) as [T Kept]. split; [exact T|].
  intros i I. destruct (Same i I) as [_ [X Y]]. destruct (Kept i I) as [E [V W]].
  split; [exact E|]. now rewrite V,W.
Qed.
(** The initial source facts need no extra marks. *)
Lemma initial ge xs m : sources_ok ge xs m <-> Marked.sources_ok LocalNested.clear ge xs m.
Proof.
  split; intros (G & A & X).
  - split; [intros p I; exact (proj2 (unmarked _ _ _) (G p I))|].
    split; [intro a; exact (proj2 (unmarked _ _ _) (A a))|intros p I; exact (proj2 (unmarked _ _ _) (X p I))].
  - split; [intros p I; exact (proj1 (unmarked _ _ _) (G p I))|].
    split; [intro a; exact (proj1 (unmarked _ _ _) (A a))|intros p I; exact (proj1 (unmarked _ _ _) (X p I))].
Qed.
(** Binding a returned tuple cannot reveal the older object. *)
Lemma return_away b e r o e' m reg : object_region b (m_regions m) = Some reg -> r_kind reg = Stack ->
  avoids b e -> Marked.good_out LocalNested.clear m o -> returned_env r o e = Some e' -> avoids b e'.
Proof.
  intros At K E Good Bind. destruct r as [|d k|ds],o; try discriminate; try now injection Bind as <-.
  - cbn [returned_env] in Bind. destruct (word_at_class _ _) eqn:X; [|discriminate]. injection Bind as <-.
    apply put_away; [exact E|]. exact (clean_away _ _ _ _ At K (Marked.clean_cast _ _ _ _ _ Good X)).
  - cbn [returned_env] in Bind. destruct (negb _); [discriminate|]. cbn [Marked.good_out] in Good.
    revert xs Good e E Bind. induction ds as [|[d k] ds IH]; intros [|x xs] Good e E Bind; try now injection Bind as <-.
    inversion Good; subst. cbn [combine fold_left fst snd] in Bind. destruct (word_at_class k x) eqn:X.
    + eapply IH; [eassumption| |exact Bind]. apply put_away; [exact E|]. eapply clean_away; [exact At|exact K|].
      eapply Marked.clean_cast; eassumption.
    + clear - Bind. revert Bind. generalize (combine ds xs). induction l; cbn; auto; discriminate.
Qed.
Section Image.
Context {count:nat} (files:Fin.t count -> file).
(** The instruction fixes the classes of the argument words and the result. *)
Lemma site_input ge c site xs m : valid (ge_module ge) = Some true -> state files ge m c ->
  open_site ge c site -> map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
  input files ge site xs (c_mem c).
Proof.
  intros V (Canon & G & Form & [Safe _] & Book & _) Site X.
  split; [exact Canon|]. split; [exact (LinkedRows.empty_rows _ _ _ Book)|]. split; [exact G|].
  split; [apply initial; exact (Marked.site_sources _ _ _ _ _ _ V Form Safe Site X)|].
  destruct Form as (_ & M & B & D & R & _). destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind). rewrite At in R.
  inversion R as [| |blk k ins Found Reach K Bound Scope]; subst.
  pose proof (proj1 (find_block_in _ _ _ Found)) as Block.
  pose proof (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))) as I.
  pose proof (proj1 (proj2 (block_checks _ _ _ V M Block))) as U. apply forallb_forall with (x:=i) in U; auto.
  pose proof (proj1 (restrictions _ _ V M)) as P. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=blk) in P; auto. apply andb_true_iff in P as [_ P]. apply forallb_forall with (x:=i) in P; auto.
  destruct Kind as [->|[q ->]]; apply andb_true_iff in U as [_ Args]; split; try exact (arguments_form _ _ _ _ _ B Args X).
  all: destruct (site_result site); try exact Logic.I; apply andb_true_iff in P as [P _]; now apply andb_true_iff in P as [P _].
Qed.
(** The caller takes its bindings and protected bytes from the same return. *)
Lemma resume E ge c site xs o t e m : valid (ge_module ge) = Some true -> protects files E -> state files ge m c ->
  open_site ge c site -> map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
  E ge site xs (c_mem c) o t -> returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
  state files ge m (resume_external c site e t).
Proof.
  intros V IH S Site X Eff Bind.
  destruct (IH _ _ _ _ _ _ Eff (site_input _ _ _ _ _ V S Site X)) as (Bytes & New & Globals & Src & Rows & Result).
  destruct S as (Old & G & Form & Safe & Book & Kept & Sep).
  pose proof (LinkedRows.append_book _ _ _ _ Book New) as After.
  pose proof (LinkedRows.kept_ids _ _ _ New) as Later.
  assert (Good : Marked.good_out LocalNested.clear t o).
  { pose proof (source_words _ _ _ Src) as W. destruct o; try discriminate; try exact Logic.I; try exact W. now inversion W. }
  split; [exact Bytes|]. split; [exact Globals|]. split.
  - destruct Form as (Stack & M & B & D & R & Pr). destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
    split; [exact Stack|]. rewrite At in R. pose proof (route_ready _ _ _ _ _ _ V M R (instr _ _ i _ _)) as Next.
    assert (Defs : incl (inst_temp_defs i) (function_temps (fr_fn (c_frame c)))).
    { inversion R as [| |b k ins F Reach K Bound Scope]; subst.
      intros z Z. apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b.
      split; [exact (proj1 (find_block_in _ _ _ F))|]. apply in_or_app. right. apply in_flat_map.
      exists i. split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact Z]. }
    destruct Kind as [->|[q ->]]; rewrite ?call_defs, ?raw_call_defs in Next.
    all: destruct Result as [(ys & Packet)|(ys & -> & Accept)];
      [destruct (SelectTyped.import_form _ _ (site_result site) _ _ _ _ _ V M Defs B Pr Packet Bind) as [F Q]
      |destruct (returned_form _ _ (site_result site) _ _ _ _ V M Defs B Pr Accept Bind) as [F Q]];
      exact (conj M (conj F (ex_intro _ _ (conj Next Q)))).
  - split.
    + destruct Safe as ((_ & [Env _] & Stack) & Points). split; [|exact Points]. split.
      * apply initial in Src. destruct Src as (Gl & Aux & _). exact (conj Gl (conj Aux (fun _ H => False_rect _ H))).
      * split; [split; [|exact Logic.I]|].
        -- exact (Marked.clean_returned _ _ _ _ _ _ _ (Marked.safe_later _ _ _ _ _ Later Env) Good Bind).
        -- eapply Forall_impl; [|exact Stack]. intros [fr pd] A. exact (Marked.safe_later _ _ _ _ _ Later A).
    + split; [exact After|]. split; [exact (compose _ _ _ Kept Rows)|]. intros b r At K Life.
      destruct (Sep b r At K Life) as [Avoid Rest]. split; [|exact Rest].
      eapply return_away; [|exact K|exact Avoid|exact Good|exact Bind].
      assert (N : r_kind r <> Heap) by congruence.
      exact (proj1 (LinkedRows.untouched _ _ _ After b r At (or_introl N))).
Qed.
(** A step that stays inside this file needs no linked call hypothesis. *)
Definition core_case := forall ge c d m, valid (ge_module ge) = Some true -> ge_free ge = free_res ->
  canonical_environment ge -> state files ge m c -> step_rel ge c d ->
  intact m (c_mem d) /\ forall b r, object_region b (m_regions m) = Some r -> r_kind r = Stack -> r_life r = Live -> separate b d.
(** Induction on the path alternates ordinary steps with completed calls. *)
Theorem path : core_case -> forall E ge m c d, valid (ge_module ge) = Some true -> ge_free ge = free_res ->
  canonical_environment ge -> protects files E -> ImageExtended.identities files m -> open_reachable E ge c d -> state files ge m c -> state files ge m d.
Proof.
  intros Core E ge m c d V Free Env IH Init Run. induction Run as [c d Step|c|c u d L A R B]; [|auto|auto].
  intro Start. destruct Step as [c d S|c site xs o t e Site Args Eff Bind].
  - pose proof (Core ge c d m V Free Env Start S) as Rest.
    destruct Start as (Canon & G & Form & Safe & Book & _).
    pose proof (LinkedRows.core_book _ _ _ _ Free Book S) as New.
    split; [exact (memory_step _ _ _ Env Canon S)|]. split.
    + exact (retained files _ _ (LinkedRows.kept_ids _ _ _ New) Init).
    + split; [exact (state_step _ _ _ _ V eq_refl Env Canon S Form)|]. split; [|exact (conj New Rest)].
      eapply Marked.clean_step; [exact V|unfold Marked.deallocator; now rewrite Free|exact Canon|intro; exact I|exact Form|exact Safe|exact S].
  - exact (resume _ _ _ _ _ _ _ _ _ V IH Start Site Args Eff Bind).
Qed.
End Image.

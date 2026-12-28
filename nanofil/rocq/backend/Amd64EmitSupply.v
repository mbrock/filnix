(** We prove that lowering a graph without phi nodes
    supplies all the inputs that the allocator may
    request. The compiler has to justify local reads
    and preserve jump targets. A definition can disappear
    if no remaining read refers to its name. The proof follows
    both forward and backward edges. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Dominance Sites Walk Single.
From Backend Require Import Plan Abi Regs RegsProof RegsGenKill Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitEdges Amd64EmitScope
  Amd64EmitReads Amd64AllocatedCollision Amd64Survives RegsLiveFixed RegsLiveTotal RegsLivePaths RegsSupply RegsValidatorComplete.
From Backend Require Amd64WordSubset.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Record lowers_reads used f tm b eb : Prop := {
  same_label : eb_label eb = b_label b;
  no_source_phis : b_phis b = [];
  no_selected_phis : eb_phis eb = [];
  original_targets : incl (ejump_targets (eb_jump eb)) (jump_targets (b_jump b));
  reads_on_entry : reachable_block f b -> reads_block used f b tm eb
}.

Definition source_at f pl i b :=
  In b (fn_blocks f) /\ nm_find (b_label b) (block_numbers pl) = Some i /\ reachable_block f b.

Definition reached f pl i := exists b, source_at f pl i b.
Definition enters used f pl tm i t := forall b, source_at f pl i b -> incoming_id used f b tm t.

Lemma selected_target bm ts j poll :
  In (j,poll) (targets_to_succs_acc bm ts []) ->
  exists t, In t ts /\ nm_find (edge_label t) bm = Some j.
Proof.
  enough (forall acc, In (j,poll) (targets_to_succs_acc bm ts acc) ->
    In (j,poll) acc \/ exists t, In t ts /\ nm_find (edge_label t) bm = Some j) as Sources.
  { intro Hit. destruct (Sources _ Hit) as [[]|Found]. exact Found. }
  induction ts as [|t ts IH]; intros acc Hit.
  - cbn [targets_to_succs_acc] in Hit. unfold rev' in Hit. rewrite <- rev_alt, <- in_rev in Hit.
    now left.
  - cbn [targets_to_succs_acc] in Hit. destruct (nm_find (edge_label t) bm) as [i|] eqn:Found.
    + destruct (IH _ Hit) as [[Eq|Here]|(u & There & Number)].
      * injection Eq as -> _. right. exists t. split; [now left|exact Found].
      * now left.
      * right. exists u. split; [now right|exact Number].
    + destruct (IH _ Hit) as [Here|(u & There & Number)]; [now left|].
      right. exists u. split; [now right|exact Number].
Qed.

Lemma selected_mate {A B} (R : A -> B -> Prop) xs ys x :
  Forall2 R xs ys -> In x xs -> exists y, In y ys /\ R x y.
Proof.
  intro Pairs. induction Pairs as [|a b xs ys Pair Rest IH]; [contradiction|].
  intros [<-|Here].
  - exists b. split; [now left|exact Pair].
  - destruct (IH Here) as (y & Member & Mate). exists y. split; [now right|exact Mate].
Qed.

Section Graph.
Context {used : name -> Prop}.
Context {md : Syntax.module} {f : func} {pl : plan} {tm : nmap nat}.
Hypothesis Valid : valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Indexed : rblocks_indexed 0 (numbered_blocks pl tm).
Hypothesis Pairs : Forall2 (lowers_reads used f tm) (fn_blocks f) (allocated_blocks pl).
Hypothesis Unique : no_dups (map eb_label (allocated_blocks pl)) = true.

Lemma at_source b rb :
  In rb (numbered_blocks pl tm) -> source_at f pl (rb_idx rb) b ->
  exists eb, numbers_block pl tm eb rb /\ lowers_reads used f tm b eb.
Proof.
  intros Member [Block [Label Here]].
  destruct (selected_mate _ _ _ _ Pairs Block) as (eb & Seen & Pair).
  destruct (number_block _ tm _ Unique Seen) as (r & Numbers).
  pose proof (number_label _ _ _ _ Numbers) as Number.
  rewrite (same_label _ _ _ _ _ Pair), Label in Number.
  pose proof (block_at_index _ _ Indexed (number_member _ _ _ _ Numbers)) as At.
  injection Number as Eq. rewrite <- Eq, (block_at_index _ _ Indexed Member) in At.
  injection At as ->. exists eb. now split.
Qed.


Lemma edge_origin rb j poll b :
  In rb (numbered_blocks pl tm) -> source_at f pl (rb_idx rb) b ->
  In (j,poll) (rb_succs rb) ->
  exists c, source_at f pl j c /\
    forall n, enters_block f c n -> (exists k, declared_at b n k) \/ enters_block f b n.
Proof.
  intros Member Source Edge.
  destruct (at_source _ _ Member Source) as (eb & Numbers & Pair).
  destruct Source as (Block & Label & Reach).
  rewrite (number_targets _ _ _ _ Numbers) in Edge.
  destruct (selected_target _ _ _ _ Edge) as (t & Selected & Target).
  pose proof (original_targets _ _ _ _ _ Pair _ Selected) as Jump.
  destruct (Amd64WordSubset.validated_successor _ _ _ _ Valid Fn Block Jump)
    as (c & Next & Same).
  destruct (source_edge _ _ _ _ _ Valid Fn Block Reach Jump Same) as [There Supply].
  exists c. split; [|exact Supply]. split; [exact Next|]. split; [now rewrite Same|exact There].
Qed.

Lemma immediate_input rb t :
  In rb (numbered_blocks pl tm) -> generated rb t -> enters used f pl tm (rb_idx rb) t.
Proof.
  intros Member [_ Need] b Source.
  destruct (at_source _ _ Member Source) as (eb & Numbers & Pair).
  apply (block_input _ _ _ _ _ _ _ _ [] Numbers (no_source_phis _ _ _ _ _ Pair)
    (reads_on_entry _ _ _ _ _ Pair (proj2 (proj2 Source)))).
  - intros u Here. contradiction.
  - now rewrite app_nil_r.
Qed.

Lemma earlier_input rb j poll t :
  In rb (numbered_blocks pl tm) -> In (j,poll) (rb_succs rb) ->
  enters used f pl tm j t -> ~ killed rb t -> enters used f pl tm (rb_idx rb) t.
Proof.
  intros Member Edge Later NotDefined b Source.
  destruct (at_source _ _ Member Source) as (eb & Numbers & Pair).
  destruct (edge_origin _ _ _ _ Member Source Edge) as (c & Next & Origin).
  destruct (Later c Next) as (n & Number & Use & Data & Prior).
  apply (block_input _ _ _ _ _ _ _ _ [t] Numbers (no_source_phis _ _ _ _ _ Pair)
    (reads_on_entry _ _ _ _ _ Pair (proj2 (proj2 Source)))).
  - intros u [<-|[]]. exists n. split; [exact Number|]. split; [exact Use|]. now apply visible_exit, Origin.
  - apply need_extra. right. split; [now left|]. intro Write. apply NotDefined. now right.
Qed.

Lemma first_source e bs :
  fn_blocks f = e :: bs -> source_at f pl 0 e.
Proof.
  intro Body. pose proof Pairs as All. rewrite Body in All.
  inversion All as [|x eb xs ebs Pair Tail E Blocks].
  split; [rewrite Body; now left|]. split; [|exact (proj1 (function_inputs _ _ _ _ Valid Fn Body))].
  rewrite <- (same_label _ _ _ _ _ Pair). unfold block_numbers.
  apply (number_at _ 0 _ _ 0 Unique); [now rewrite <- Blocks|apply nm_find_empty].
Qed.

Theorem inputs_supplied :
  body_params f = fn_params f -> supplied (numbered_blocks pl tm) (parameters f tm).
Proof.
  intro Args. destruct (validated_entry _ _ Valid Fn) as (e & bs & Body & Empty).
  apply (justified_inputs _ _ (reached f pl) (enters used f pl tm)).
  constructor.
  - exists e. now apply (first_source _ bs).
  - intros t Available. destruct (Available _ (first_source _ _ Body)) as (n & Number & _ & _ & Prior).
    unfold parameters. rewrite Args. apply numbered_names. exists n.
    split; [exact (proj2 (function_inputs _ _ _ _ Valid Fn Body) n Prior)|exact Number].
  - intros b t Member _ Used. now apply immediate_input.
  - intros b next poll t Member Target Edge [a Source] _ Phi.
    destruct (edge_origin _ _ _ _ Member Source Edge) as (c & Next & _).
    destruct (at_source _ _ Target Next) as (eb & Numbers & Pair).
    rewrite (number_phis _ _ _ _ Numbers (no_selected_phis _ _ _ _ _ Pair)) in Phi.
    contradiction.
  - intros b j poll Member Edge [a Source]. split.
    + destruct (edge_origin _ _ _ _ Member Source Edge) as (c & Next & _). now exists c.
    + intros t. exact (earlier_input _ _ _ _ Member Edge).
Qed.
End Graph.


(** ## Calling the production allocator

    The IR block count bounds the solver because
    lowering keeps the same labels in the same order.
    The number of temporaries and the order in which
    the allocator tries registers are unrestricted. *)

Lemma numbered_size pl tm :
  length (numbered_blocks pl tm) = length (allocated_blocks pl).
Proof.
  unfold numbered_blocks. rewrite eblocks_to_r_acc_eq. cbn [rev app].
  set (bm := number_eblocks_labels _ _ _). clearbody bm. generalize 0.
  induction (allocated_blocks pl) as [|eb ebs IH]; intro i; [reflexivity|].
  cbn [eblocks_to_r_list length]. now rewrite IH.
Qed.

Lemma lowered_labels used f tm xs ys :
  Forall2 (lowers_reads used f tm) xs ys -> map eb_label ys = map b_label xs.
Proof.
  intro Pairs. induction Pairs as [|a b xs ys Pair Rest IH]; [reflexivity|].
  cbn [map]. now rewrite (same_label _ _ _ _ _ Pair), IH.
Qed.

Theorem lowered_allocation used md f sy pl tm cm ns count va :
  valid md = Some true -> In (IFunc f) md -> within_rounds (fn_blocks f) ->
  body_params f = fn_params f -> lower_function sy f = Some pl ->
  numbering f = (tm,cm,ns,count) ->
  Forall2 (lowers_reads used f tm) (fn_blocks f) (allocated_blocks pl) ->
  exists rm, allocate_regs cm va (parameters f tm) (numbered_blocks pl tm) = Some rm /\
    valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true.
Proof.
  intros Valid Fn Small Args Lower Numbers Pairs.
  pose proof (validated_numbering _ _ _ _ tm Valid Fn Lower) as Graph.
  pose proof (lowered_labels _ _ _ _ _ Pairs) as Labels.
  apply allocate_regs_total; [exact Graph| | |].
  - unfold within_rounds in *. rewrite Zlength_correct, numbered_size.
    rewrite <- (length_map eb_label), Labels, length_map. now rewrite Zlength_correct in Small.
  - pose proof (numbering_keys (fn_blocks f) (body_params f)) as Keys.
    fold (numbering f) in Keys. rewrite Numbers in Keys. exact Keys.
  - apply (@inputs_supplied _ _ _ _ _ Valid Fn (proj1 Graph) Pairs); [|exact Args].
    rewrite Labels. exact (proj1 (validated_dominance _ _ Valid Fn)).
Qed.

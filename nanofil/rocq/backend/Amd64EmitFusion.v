(** We prove that fusion reads only temporaries
    that the prepared function reads. A reused access
    can introduce a read in a different block. In that
    case the read comes from the check that put the
    pointer in the proof table. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Backend Require Import Plan Abi Amd64Lowering Amd64ProofMaps Amd64ProofPrefix
  Amd64ProofSources Amd64FullCheck.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.

Lemma value_names n vs : In n (value_temps vs) <-> In (Tmp n) vs.
Proof.
  split; [|apply value_temps_in].
  intros Read. apply in_flat_map in Read as ([m| |] & Here & Use); try contradiction.
  destruct Use as [<-|[]]. exact Here.
Qed.

Lemma access_inputs st q place i a n :
  Fuse.proven_access st i q place = Some a -> In n (access_uses a) ->
  In n (place_uses place) \/ In n (inst_uses i).
Proof.
  destruct i; try discriminate.
  - destruct k; destruct o; try discriminate.
    all: destruct args as [|[x0| |] [|e0 [|u0 [|v0 rest]]]]; try discriminate.
    all: cbn [Fuse.proven_access]; try discriminate.
    all: destruct st; try discriminate.
    all: match goal with
         | |- context [if ?c then _ else _] => destruct c
         end; try discriminate.
    all: intro Eq; injection Eq as <-; cbn [access_uses inst_uses]; try now left.
    all: intro Use; apply in_app_or in Use as [Place|Use]; [now left|right];
      apply value_names; right; now apply value_names.
  - destruct a0; try discriminate. cbn [Fuse.proven_access]. destruct (name_eqb _ _); try discriminate.
    intro Eq. injection Eq as <-. cbn [access_uses inst_uses].
    intro Use. apply in_app_or in Use as [Use|Place]; [right|now left].
    apply value_names in Use as [->|[]]. apply value_names. now left.
  - destruct a0; try discriminate. cbn [Fuse.proven_access]. destruct (_ && _); try discriminate.
    intro Eq. injection Eq as <-. cbn [access_uses inst_uses].
    intro Use. apply in_app_or in Use as [Use|Place]; [right|now left].
    apply value_names in Use as [->|[]]. apply value_names. now left.
  - destruct st; try discriminate. cbn [Fuse.proven_access]. destruct (name_eqb _ _); try discriminate.
    intro Eq. injection Eq as <-. now left.
Qed.


(** ## Ordinary fusion

    The fused instruction can keep a single operation
    or combine a check with the next operation. The
    pointer comes from the check and the other inputs
    come from its consumer. *)

Definition reads_in (ins : list inst) n :=
  exists i, In i ins /\ In n (inst_uses i).

Lemma direct_inputs i rest fi take n :
  Fuse.fused_inst i rest = Some (fi,take) -> In n (finst_uses fi) ->
  reads_in (i :: rest) n.
Proof.
  intro Step.
  assert (Plain : fi = FPlain i -> In n (finst_uses fi) -> reads_in (i :: rest) n).
  { intros -> Use. exists i. split; [now left|exact Use]. }
  destruct i; cbn [Fuse.fused_inst] in Step.
  all: try solve [destruct (Fuse.not_emitted _) in Step; [discriminate|injection Step as <- <-; now apply Plain]].
  destruct k; cbn [Fuse.fused_inst] in Step.
  all: try solve [destruct (Fuse.not_emitted _) in Step; [discriminate|injection Step as <- <-; now apply Plain]].
  all: destruct o; try discriminate Step.
  all: try solve [destruct (Fuse.not_emitted _) in Step; [discriminate|injection Step as <- <-; now apply Plain]].
  all: destruct args as [|p [|v [|w rest']]]; try discriminate Step.
  all: try solve [destruct (Fuse.not_emitted _) in Step; [discriminate|injection Step as <- <-; now apply Plain]].
  all: try solve [destruct p; discriminate Step].
  2: destruct p; try discriminate Step.
  all: destruct rest as [|j rest]; [discriminate Step|].
  4: { destruct j; try discriminate Step. destruct callee; try discriminate Step.
       destruct (name_eqb _ _) in Step; [|discriminate]. injection Step as <- <-.
       cbn [finst_uses]. intro Use. apply value_names in Use as [Eq|Arg].
       - eexists. split; [now left|]. apply value_names. now left.
       - eexists. split; [right; now left|]. apply value_names. now right. }
  all: destruct (Fuse.proven_access _ _ _ _) as [a|] eqn:Access; [|discriminate Step].
  all: cbn beta iota zeta in Step.
  all: match type of Step with
       | context [if ?c then _ else _] => destruct c; [|discriminate Step]
       end.
  all: injection Step as <- <-; intro Read;
    destruct (access_inputs _ _ _ _ _ _ Access Read) as [Place|Use].
  all: try solve [exists j; split; [right; now left|exact Use]].
  - eexists. split; [now left|exact Place].
  - eexists. split; [now left|]. cbn [inst_uses value_temps flat_map app]. now right.
  - contradiction.
Qed.


Lemma step_inputs single pr i rest fi take n :
  Fuse.fused_step single pr i rest = Some (fi,take) -> In n (finst_uses fi) ->
  reads_in (i :: rest) n \/
  exists q, nm_find q (Fuse.by_q pr) = Some (Tmp n) \/ nm_find q single = Some (Tmp n).
Proof.
  unfold Fuse.fused_step.
  destruct (Fuse.reusable i) as [[q off]|] eqn:Use.
  2: { intros Run Read. left. exact (direct_inputs _ _ _ _ _ Run Read). }
  destruct (nm_find q (Fuse.by_q pr)) as [p|] eqn:Local.
  2: destruct (nm_find q single) as [p|] eqn:Other.
  3: { intros Run Read. left. exact (direct_inputs _ _ _ _ _ Run Read). }
  all: destruct (_ && _); [|discriminate].
  all: destruct (Fuse.proven_access _ _ _ _) as [a|] eqn:Access; [|discriminate].
  all: intro Eq; injection Eq as <- <-; intro Read;
    destruct (access_inputs _ _ _ _ _ _ Access Read) as [Place|Here].
  all: try solve [left; exists i; split; [now left|exact Here]].
  all: right; exists q; change (In n (value_temps [p])) in Place;
    apply value_names in Place as [->|[]]; auto.
Qed.

(** ## The proof tables

    Each entry in the local table originates in the
    current block. The function table can refer to a
    check in any block. Both tables record a pointer
    operand of the defining instruction. *)

Lemma fact_reads i fa n :
  check_fact i = Some fa -> f_p fa = Tmp n -> In n (inst_uses i).
Proof.
  destruct i; try discriminate. destruct k; try discriminate.
  destruct o; try discriminate.
  all: destruct args as [|a [|b0 [|c [|x xs]]]]; try discriminate.
  all: intro Eq; injection Eq as <-; cbn [f_p inst_uses]; intro Name;
    apply value_names; cbn [In]; auto.
Qed.

Definition table_avoids n (m : nmap value) :=
  forall q, nm_find q m <> Some (Tmp n).

Lemma table_step i fi pr n :
  table_avoids n (Fuse.by_q pr) -> ~ In n (inst_uses i) ->
  table_avoids n (Fuse.by_q (after_inst i fi pr)).
Proof.
  intros Clean Unused q Find.
  destruct (Amd64ProofMaps.after_lookup _ _ _ _ _ Find) as [Old|(fa & Fact & _ & Pointer)].
  - exact (Clean q (before_lookup _ _ _ _ Old)).
  - exact (Unused (fact_reads _ _ _ Fact Pointer)).
Qed.


Lemma fused_inputs n single pr ins acc out fuel :
  (List.length ins <= fuel)%nat ->
  table_avoids n single -> table_avoids n (Fuse.by_q pr) ->
  ~ reads_in ins n -> (forall fi, In fi acc -> ~ In n (finst_uses fi)) ->
  Fuse.fused_insts single ins pr acc = Some out ->
  forall fi, In fi out -> ~ In n (finst_uses fi).
Proof.
  revert ins pr acc. induction fuel as [|fuel IH]; intros [|i rest] pr acc Bound Global Local Body Acc Built.
  all: try solve [injection Built as <-; unfold rev'; rewrite <- rev_alt;
    intros fi Member; apply Acc; now apply in_rev].
  - cbn [List.length] in Bound. lia.
  - rewrite fused_cons in Built.
    destruct (Fuse.fused_step _ _ _ _) as [[head take]|] eqn:Step; [|discriminate].
    refine (IH _ _ _ _ Global _ _ _ Built).
    + destruct take, rest; cbn [remaining tl List.length] in *; lia.
    + apply table_step; [exact Local|]. intro Use. apply Body. exists i. split; [now left|exact Use].
    + intros (x & Site & Use). apply Body. exists x. split; [right|exact Use].
      destruct take; [destruct rest; [contradiction|right; exact Site]|exact Site].
    + intros x [<-|Old]; [|now apply Acc]. intro Use.
      destruct (step_inputs _ _ _ _ _ _ _ Step Use) as [Read|[q [Read|Read]]].
      * exact (Body Read).
      * exact (Local q (before_lookup _ _ _ _ Read)).
      * exact (Global q Read).
Qed.

(** ## The whole graph

    The conclusion covers jumps and incoming phi
    operands as well as instruction bodies. It has no
    validation premise. The only requirement is that
    fusion actually produced the graph. *)

Definition block_reads b n :=
  In n (jump_uses (b_jump b)) \/
  (exists x k pairs, In (Phi x k pairs) (b_phis b) /\ In n (value_temps (map snd pairs))) \/
  reads_in (b_insts b) n.

Definition graph_reads bs n := exists b, In b bs /\ block_reads b n.

Theorem fusion_reads f bs n :
  Fuse.fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  In n (flat_map Abi.fused_reads bs) ->
  graph_reads (map Fuse.prepared_block (fn_blocks f)) n.
Proof.
  unfold Fuse.fused_blocks. set (blocks := map _ _).
  intros Built Read. apply in_flat_map in Read as (fb & Here & Read).
  destruct (all_some_out _ _ _ _ Built Here) as (b & Member & Body).
  destruct (Fuse.fused_insts _ _ _ _) as [code|] eqn:Code; [|discriminate].
  injection Body as <-. unfold Abi.fused_reads in Read.
  cbn [Fuse.fb_phis Fuse.fb_jump Fuse.fb_insts] in Read.
  rewrite !in_app_iff, !in_flat_map in Read.
  destruct Read as [Jump|[([x k pairs] & Site & Read)|(fi & Site & Read)]].
  - exists b. split; [exact Member|now left].
  - exists b. split; [exact Member|]. right. left. now exists x,k,pairs.
  - assert (Dec : forall x y : name, {x = y} + {x <> y}).
    { intros x y. destruct (name_eqb x y) eqn:Same.
      - left. exact (term_eqb_eq _ _ Same).
      - right. intro Eq. subst y. now rewrite name_eqb_refl in Same. }
    destruct (in_dec Dec n (flat_map (fun block => flat_map inst_uses (b_insts block)) blocks))
      as [Used|None].
    + apply in_flat_map in Used as (src & Source & Used).
      exists src. split; [exact Source|]. right. right. now apply in_flat_map in Used.
    + assert (Absent : forall b, In b blocks -> ~ reads_in (b_insts b) n).
      { intros src Source (i & At & Use). apply None. apply in_flat_map.
        exists src. split; [exact Source|]. apply in_flat_map. now exists i. }
      exfalso. refine (fused_inputs n _ _ _ _ _ _ (Nat.le_refl _) _ _ (Absent _ Member) _ Code _ Site Read).
      * intros q Found.
        set (prepared := mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f) blocks).
        destruct (single_source prepared _ _ Found) as (_ & fa & (src & i & Source & At & Fact) & _ & Pointer).
        apply (Absent _ Source). exists i. split; [exact At|exact (fact_reads _ _ _ Fact Pointer)].
      * intros q. cbn [Fuse.proofs_empty Fuse.by_q]. rewrite nm_find_empty. discriminate.
      * intros x Empty. contradiction.
Qed.

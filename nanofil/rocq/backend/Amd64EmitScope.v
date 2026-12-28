(** The register allocator must find every value
    read on a path from the function entry. We recover
    those values from the IR [[validator]] using
    [[dominance]]. A temporary may have several
    definitions, so we keep a witness for each use. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Dominance Sites Walk Single.
From Backend Require Import Plan Regs RegsProof Amd64EmitAllocation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition reachable_block f b := is_reachable (fn_doms f) (b_label b) = true.

Definition declared_at b n j :=
  exists d, In (n,SAt (b_label b) j,d) (block_positions b).

Definition enters_block f b n :=
  In n (map snd (fn_params f)) \/
  exists a j, In a (fn_blocks f) /\ declared_at a n j /\
    b_label a <> b_label b /\ dominates (fn_doms f) (b_label a) (b_label b) = true.

Definition reaches_use f b k n :=
  enters_block f b n \/ exists j, declared_at b n j /\ j < k.

Lemma validated_dominance md f :
  valid md = Some true -> In (IFunc f) md ->
  no_dups (map b_label (fn_blocks f)) = true /\
  definitions_dominate f (fn_doms f) = true /\
  exists b bs, fn_blocks f = b :: bs /\ block_intervals (b :: bs) = Some (fn_doms f).
Proof.
  intros Valid Fn. pose proof (validated_function _ _ Valid Fn) as Good.
  unfold valid_func in Good. unfold fn_doms in *.
  destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (block_intervals (b :: bs)) eqn:Dom; [|discriminate].
  repeat rewrite andb_true_iff in Good.
  destruct Good as [[[[[[[[_ Unique] _] _] _] Uses] _] _] _].
  split; [exact Unique|]. split; [exact Uses|]. now exists b,bs.
Qed.

Lemma unique_source_block bs a b :
  no_dups (map b_label bs) = true ->
  In a bs -> In b bs -> b_label a = b_label b -> a = b.
Proof.
  induction bs as [|c bs IH]; intros Unique A B Same; [contradiction|].
  cbn [map no_dups] in Unique. apply andb_true_iff in Unique as [Fresh Rest].
  apply negb_true_iff in Fresh.
  assert (Other : forall d, In d bs -> b_label c <> b_label d).
  { intros d D. apply name_eqb_false, (mem_false _ _ Fresh). now apply in_map. }
  destruct A as [<-|A], B as [Eq|B].
  - exact Eq.
  - contradiction (Other _ B).
  - subst c. exfalso. apply (Other _ A). now symmetry.
  - now apply IH.
Qed.

Lemma local_site b n s d :
  In (n,s,d) (block_positions b) -> exists j, s = SAt (b_label b) j.
Proof.
  intro Here. unfold block_positions in Here. apply in_app_or in Here as [Phi|Inst].
  - apply in_map_iff in Phi as ([x k pairs] & Eq & _). injection Eq as <- <- <-. now exists (-1).
  - destruct (inst_positions_in _ _ _ _ _ _ Inst) as (k & i & _ & Eq & _).
    eexists. exact Eq.
Qed.

Lemma use_source f b k n :
  no_dups (map b_label (fn_blocks f)) = true -> In b (fn_blocks f) ->
  dominated_use (temp_sites f) (fn_doms f) (b_label b) k n = true ->
  reaches_use f b k n.
Proof.
  intros Unique Member Use. unfold dominated_use in Use.
  destruct (nm_find _ _) as [sites|] eqn:Found; [|discriminate].
  apply existsb_exists in Use as (s & Here & Dominates).
  destruct (temp_sites_sound _ _ _ _ Found Here) as (d & Def).
  unfold def_positions in Def. apply in_app_or in Def as [Param|Body].
  - apply in_map_iff in Param as (arg & Eq & InArgs).
    injection Eq as <- <- <-. left. left. now apply in_map.
  - apply in_flat_map in Body as (a & Block & At).
    destruct (local_site _ _ _ _ At) as (j & ->).
    cbn [site_dominates] in Dominates.
    destruct (name_eqb (b_label a) (b_label b)) eqn:Same.
    + apply name_eqb_true in Same. rewrite (unique_source_block _ _ _ Unique Block Member Same) in At.
      right. exists j. split; [now exists d|now apply Z.ltb_lt].
    + left. right. exists a,j. split; [exact Block|]. split; [now exists d|].
      split; [now apply name_eqb_false|exact Dominates].
Qed.


(** ## Reads in a block

    We index instruction reads by their position
    in the original block. The jump sees the
    definitions from all the instructions. *)

Definition justified_reads f b :=
  fix justified_reads (ins : list inst) (i : Z) :=
  match ins with
  | [] => forallb (dominated_use (temp_sites f) (fn_doms f) (b_label b) i)
      (jump_uses (b_jump b))
  | x :: tail =>
      forallb (dominated_use (temp_sites f) (fn_doms f) (b_label b) i) (inst_uses x) &&
      justified_reads tail (i + 1)
  end.

Lemma validated_reads md f b :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> reachable_block f b ->
  justified_reads f b (b_insts b) 0 = true.
Proof.
  intros Valid Fn Member Reach.
  destruct (validated_dominance _ _ Valid Fn) as [_ [Uses _]].
  unfold definitions_dominate in Uses. apply forallb_forall with (x := b) in Uses; [|exact Member].
  unfold reachable_block in Reach. rewrite Reach in Uses. apply andb_true_iff in Uses as [Pass _]. exact Pass.
Qed.

Lemma reads_after_prefix f b pre tail i :
  justified_reads f b (pre ++ tail) i = true ->
  justified_reads f b tail (i + Zlength pre) = true.
Proof.
  revert i. induction pre as [|x pre IH]; intros i Test.
  - now rewrite Zlength_nil, Z.add_0_r.
  - cbn [app justified_reads] in Test. apply andb_true_iff in Test as [_ Rest].
    rewrite Zlength_cons. replace (i + Z.succ (Zlength pre)) with (i + 1 + Zlength pre) by lia.
    now apply IH.
Qed.

Lemma instruction_source md f b pre i tail n :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> reachable_block f b ->
  b_insts b = pre ++ i :: tail -> In n (inst_uses i) ->
  reaches_use f b (Zlength pre) n.
Proof.
  intros Valid Fn Member Reach Body Use.
  pose proof (validated_reads _ _ _ Valid Fn Member Reach) as Reads. rewrite Body in Reads.
  apply (reads_after_prefix _ _ pre _ _) in Reads. rewrite Z.add_0_l in Reads.
  cbn [justified_reads] in Reads. apply andb_true_iff in Reads as [Check _].
  apply (use_source _ _ _ _ (proj1 (validated_dominance _ _ Valid Fn)) Member).
  now apply forallb_forall with (x := n) in Check.
Qed.

Lemma jump_source md f b n :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> reachable_block f b ->
  In n (jump_uses (b_jump b)) -> reaches_use f b (Zlength (b_insts b)) n.
Proof.
  intros Valid Fn Member Reach Use.
  pose proof (validated_reads _ _ _ Valid Fn Member Reach) as Reads.
  rewrite <- (app_nil_r (b_insts b)) in Reads.
  apply (reads_after_prefix _ _ (b_insts b) _ _) in Reads.
  rewrite Z.add_0_l in Reads. cbn [justified_reads] in Reads.
  apply (use_source _ _ _ _ (proj1 (validated_dominance _ _ Valid Fn)) Member).
  now apply forallb_forall with (x := n) in Reads.
Qed.


(** ## Moving a demand back across a jump

    If a value enters the target, either the
    predecessor defines it or the same value enters
    the predecessor. At function entry only the
    parameters can supply a value. *)

Theorem source_edge md f b c t :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> reachable_block f b ->
  In t (jump_targets (b_jump b)) -> b_label c = edge_label t ->
  reachable_block f c /\
  forall n, enters_block f c n -> (exists j, declared_at b n j) \/ enters_block f b n.
Proof.
  intros Valid Fn Member Reach Target Label.
  destruct (validated_dominance _ _ Valid Fn) as (Unique & _ & e & bs & Blocks & Dom).
  assert (Edge : edge (fn_blocks f) (b_label b) (b_label c)).
  { exists b. split; [exact Member|]. split; [reflexivity|]. rewrite Label. now apply target_succ. }
  rewrite Blocks in Edge, Unique. split.
  - exact (dom_closed _ _ _ Dom _ _ Unique Reach Edge).
  - intros n [Arg|(a & j & Block & Defined & Other & Above)]; [right; now left|].
    destruct (dom_edge _ _ _ Dom _ _ _ Unique Reach Edge Above) as [Eq|Prior]; [contradiction|].
    destruct (name_eqb (b_label a) (b_label b)) eqn:Same.
    + apply name_eqb_true in Same. rewrite <- Blocks in Unique.
      rewrite (unique_source_block _ _ _ Unique Block Member Same) in Defined.
      left. now exists j.
    + right. right. exists a,j. split; [exact Block|]. split; [exact Defined|].
      split; [now apply name_eqb_false|exact Prior].
Qed.

Theorem function_inputs md f e bs :
  valid md = Some true -> In (IFunc f) md -> fn_blocks f = e :: bs ->
  reachable_block f e /\ forall n, enters_block f e n -> In n (map snd (fn_params f)).
Proof.
  intros Valid Fn Body.
  destruct (validated_dominance _ _ Valid Fn) as (_ & _ & b & rest & Blocks & Dom).
  rewrite Body in Blocks. injection Blocks as <- <-.
  split; [exact (dom_entry _ _ _ Dom)|].
  intros n [Arg|(a & j & _ & _ & Other & Above)]; [exact Arg|].
  exfalso. exact (Other (dom_entry_top _ _ _ Dom _ Above)).
Qed.

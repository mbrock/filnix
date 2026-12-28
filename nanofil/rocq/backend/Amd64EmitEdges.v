(** A jump in the emitter names a label. The register
    validator works with block numbers. We prove that a
    named edge carries the live registers required at its
    destination, including when a [[poll]] separates the
    two blocks. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate Walk.
From Backend Require Import Asm Plan Fuse Abi Layout Regs RegsProof Amd64Layout
  Amd64Lowering Amd64Survives Amd64AllocatedChoice Amd64AllocatedCollision
  Amd64EmitAllocation Amd64EmitLiveness Amd64AllocatedAfter.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Looking up a block

    The numbering pass keeps the first number it assigns
    to each label. Distinct labels let us recover the
    corresponding numbered block from any selected block. *)

Definition block_numbers pl := number_eblocks_labels (allocated_blocks pl) O nm_empty.

Lemma old_number bs i table l j :
  nm_find l table = Some j ->
  nm_find l (number_eblocks_labels bs i table) = Some j.
Proof.
  revert i table. induction bs as [|b bs IH]; intros i table Found; [exact Found|].
  cbn [number_eblocks_labels]. apply IH.
  unfold nm_mem. destruct (nm_find (eb_label b) table) eqn:Here; [exact Found|].
  rewrite nm_find_add. destruct (name_eqb l (eb_label b)) eqn:Same; [|exact Found].
  apply term_eqb_eq in Same. subst l. congruence.
Qed.

Lemma number_at bs i table eb pos :
  Validate.no_dups (map eb_label bs) = true ->
  nth_error bs pos = Some eb -> nm_find (eb_label eb) table = None ->
  nm_find (eb_label eb) (number_eblocks_labels bs i table) = Some (i + pos).
Proof.
  revert i table pos. induction bs as [|b bs IH]; intros i table [|pos] Unique Here Empty;
    try discriminate Here.
  - injection Here as <-. cbn [number_eblocks_labels]. apply old_number.
    unfold nm_mem. rewrite Empty, nm_find_add, Nat.add_0_r. now rewrite term_eqb_refl.
  - cbn [map Validate.no_dups] in Unique. apply andb_true_iff in Unique as [Fresh Unique].
    apply negb_true_iff in Fresh.
    cbn [number_eblocks_labels]. rewrite Nat.add_succ_r.
    apply (IH (S i) _ pos); [exact Unique|exact Here|].
    destruct (nm_mem _ _); [exact Empty|]. rewrite nm_find_add, Walk.name_eqb_sym.
    rewrite (Walk.mem_false _ _ Fresh (eb_label eb)); [exact Empty|].
    apply in_map. exact (@nth_error_In _ bs pos eb Here).
Qed.

Definition number_site := Amd64AllocatedAfter.number_instruction.

Record numbers_block pl tm eb rb : Prop := {
  number_member : In rb (numbered_blocks pl tm);
  number_label : nm_find (eb_label eb) (block_numbers pl) = Some (rb_idx rb);
  number_body : rb_insts rb = map (number_site tm) (eb_insts eb);
  number_phis : eb_phis eb = [] -> rb_phis rb = [];
  number_jump : rb_jump_uses rb = names_to_tids tm (ejump_uses (eb_jump eb));
  number_targets : rb_succs rb =
    targets_to_succs_acc (block_numbers pl) (ejump_targets (eb_jump eb)) []
}.

Lemma number_block pl tm eb :
  Validate.no_dups (map eb_label (allocated_blocks pl)) = true ->
  In eb (allocated_blocks pl) ->
  exists rb, numbers_block pl tm eb rb.
Proof.
  intros Distinct Member.
  destruct (In_nth_error _ _ Member) as (pos & Here).
  pose proof (number_at _ O nm_empty _ _ Distinct Here (nm_find_empty _ _)) as Label.
  fold (block_numbers pl) in Label.
  assert (Pick : forall bs i j,
    nth_error bs j = Some eb ->
    exists rb, In rb (eblocks_to_r_list tm (block_numbers pl) i bs) /\
      i + j = rb_idx rb /\
      rb_insts rb = map (number_site tm) (eb_insts eb) /\
      (eb_phis eb = [] -> rb_phis rb = []) /\
      rb_jump_uses rb = names_to_tids tm (ejump_uses (eb_jump eb)) /\
      rb_succs rb = targets_to_succs_acc (block_numbers pl) (ejump_targets (eb_jump eb)) []).
  { induction bs as [|b bs IH]; intros i [|j] At; try discriminate At.
    - injection At as <-. eexists. split; [now left|]. split; [apply Nat.add_0_r|].
      split; [cbn [rb_insts]; now rewrite Amd64AllocatedAfter.number_list|]. split.
      + intro Empty. cbn [rb_phis]. now rewrite Empty.
      + split; reflexivity.
    - destruct (IH (S i) j At) as (rb & InBs & Index & Rest).
      exists rb. split; [now right|]. split; [now rewrite Nat.add_succ_r|exact Rest]. }
  destruct (Pick _ O _ Here) as (rb & InBs & Index & Body & Phis & Jump & Targets).
  exists rb. constructor.
  - unfold numbered_blocks. rewrite eblocks_to_r_acc_eq. exact InBs.
  - now rewrite <- Index.
  - exact Body.
  - exact Phis.
  - exact Jump.
  - exact Targets.
Qed.


Lemma numbered_target bm ts t j :
  In t ts -> nm_find (edge_label t) bm = Some j ->
  In (j,Validate.is_poll t) (targets_to_succs_acc bm ts []).
Proof.
  intros Member Found.
  enough (forall acc, In t ts \/ In (j,Validate.is_poll t) acc ->
    In (j,Validate.is_poll t) (targets_to_succs_acc bm ts acc)) by auto.
  clear Member. induction ts as [|u ts IH]; intros acc Here.
  - cbn [targets_to_succs_acc]. unfold rev'. rewrite <- rev_alt, <- in_rev.
    destruct Here; [contradiction|assumption].
  - cbn [targets_to_succs_acc]. destruct Here as [[<-|Later]|Old].
    + rewrite Found. apply IH. right. now left.
    + destruct (nm_find (edge_label u) bm); apply IH; now left.
    + destruct (nm_find (edge_label u) bm); apply IH; right; [now right|exact Old].
Qed.

(** ## The emitter's view

    The live sets at the start and end of a block are
    functions of the compiler data. The proof uses the
    numbered graph internally. The caller needs only the
    labels and the selected instruction list. *)

Definition header_live pl tm rm l :=
  match nm_find l (block_numbers pl) with
  | Some i => at_header rm (numbered_blocks pl tm) i
  | None => []
  end.

Definition jump_live pl tm rm eb :=
  names_to_tids tm (ejump_uses (eb_jump eb)) ++
  match nm_find (eb_label eb) (block_numbers pl) with
  | Some i => at_exit rm (numbered_blocks pl tm) i
  | None => []
  end.

Definition body_live tm last es := insts_need (map (number_site tm) es) last.

Record named_rules pl tm rm eb : Prop := {
  takes_live : forall t,
    retain rm t (body_live tm (jump_live pl tm rm eb) (eb_insts eb)) = true ->
    retain rm t (header_live pl tm rm (eb_label eb)) = true;
  writes_live : separate_writes rm (map (number_site tm) (eb_insts eb)) (jump_live pl tm rm eb);
  supplies_live : forall t dest,
    In dest (ejump_targets (eb_jump eb)) ->
    In (edge_label dest) (map eb_label (allocated_blocks pl)) ->
    retain rm t (header_live pl tm rm (edge_label dest)) = true ->
    retain rm t (jump_live pl tm rm eb) = true /\
    (Validate.is_poll dest = true ->
      forall r, zmap_find_nat t rm = Some r -> hreg_callee_saved r = true)
}.

Theorem named_block_rules pl tm rm eb cm params :
  Validate.no_dups (map eb_label (allocated_blocks pl)) = true ->
  rblocks_wf (numbered_blocks pl tm) ->
  valid_alloc cm params (numbered_blocks pl tm) rm = true ->
  In eb (allocated_blocks pl) -> eb_phis eb = [] ->
  named_rules pl tm rm eb.
Proof.
  intros Unique Wf Pass Member Empty.
  destruct (number_block _ tm _ Unique Member)
    as [rb [InBs Label Body Phis Jump Edges]].
  pose proof (allocation_block_rules _ _ _ _ _ Wf Pass InBs) as Rules.
  assert (End : jump_live pl tm rm eb = end_need rm (numbered_blocks pl tm) rb).
  { unfold jump_live, end_need. now rewrite Label, Jump. }
  constructor.
  - intros t Live. unfold body_live in Live. rewrite <- Body, End in Live.
    unfold header_live. rewrite Label. apply (block_rule_at_entry _ _ _ _ Rules); [|exact Live].
    rewrite (Phis Empty). intros [].
  - rewrite <- Body, End. exact (live_writes _ _ _ Rules).
  - intros t dest Target Defined Live.
    apply in_map_iff in Defined as (next & Name & Next).
    destruct (number_block _ tm _ Unique Next) as [successor [InBs' Index _ _ _ _]].
    rewrite Name in Index. unfold header_live in Live. rewrite Index in Live.
    rewrite End. eapply block_rule_at_edge; [exact Rules|exact InBs'| |exact Live].
    rewrite Edges. exact (numbered_target _ _ _ _ Target Index).
Qed.

(** When a parameter is still needed at this instruction,
    the preceding code must have preserved its register.
    The register may become available immediately afterwards. *)
Lemma body_rule tm rm t ei es last :
  separate_writes rm (map (number_site tm) (ei :: es)) last ->
  ~ In t (names_to_tids tm (einst_defs ei)) ->
  let before := retain rm t (body_live tm last (ei :: es)) in
  let after := retain rm t (body_live tm last es) in
  (In t (names_to_tids tm (einst_uses ei)) -> before = true) /\
  (after = true -> before = true /\ protects rm t (number_site tm ei)) /\
  separate_writes rm (map (number_site tm) es) last.
Proof.
  intros Writes Fresh. exact (instruction_rule rm t (number_site tm ei) _ _ Writes Fresh).
Qed.


(** ## Moving from names to indices

    Instruction selection still names its operands.
    The following equivalence lets the proof use a
    temporary's name to establish both a read and the
    absence of a write to its index. *)

Lemma numbered_names tm ns t :
  In t (names_to_tids tm ns) <-> exists n, In n ns /\ nm_find n tm = Some t.
Proof.
  split.
  - unfold names_to_tids.
    enough (forall acc, In t (names_to_tids_acc tm ns acc) ->
      In t acc \/ exists n, In n ns /\ nm_find n tm = Some t) as Find.
    { intro Here. destruct (Find _ Here) as [[]|Hit]. exact Hit. }
    induction ns as [|n ns IH]; intros acc Here.
    + cbn [names_to_tids_acc] in Here. unfold rev' in Here. rewrite <- rev_alt, <- in_rev in Here.
      now left.
    + cbn [names_to_tids_acc] in Here.
      destruct (nm_find n tm) as [i|] eqn:Found.
      * destruct (IH _ Here) as [[->|Old]|(m & Seen & Hit)]; [|now left|].
        -- right. exists n. split; [now left|exact Found].
        -- right. exists m. split; [now right|exact Hit].
      * destruct (IH _ Here) as [Old|(m & Seen & Hit)]; [now left|].
        right. exists m. split; [now right|exact Hit].
  - intros (n & Here & Found). exact (Amd64Survives.numbered_use _ _ _ _ Found Here).
Qed.

Lemma parameter_registers md f sy pl tm cm ns count rm :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  forall x y i j r,
  In x (map snd (body_params f)) -> In y (map snd (body_params f)) ->
  nm_find x tm = Some i -> nm_find y tm = Some j ->
  x <> y -> zmap_find_nat i rm = Some r -> zmap_find_nat j rm <> Some r.
Proof.
  intros Valid Fn Lower Numbers Pass x y i j r X Y A B Diff Reg Other.
  pose proof (validated_numbering _ _ _ _ tm Valid Fn Lower) as Graph.
  assert (SomeBlock : numbered_blocks pl tm <> []).
  { destruct (validated_entry _ _ Valid Fn) as (b & bs & First & _).
    destruct (lowered_blocks _ _ _ Lower) as (payload & reads & _ & Blocks).
    rewrite First in Blocks. unfold numbered_blocks. rewrite allocated_blocks_map, eblocks_to_r_acc_eq.
    inversion Blocks. discriminate. }
  pose proof (Amd64AllocatedState.function_numbered f) as Numbered.
  unfold numbering in Numbers. rewrite Numbers in Numbered.
  destruct Numbered as [_ [_ [Lookup _]]].
  eapply (register_inputs_separate _ _ _ _ Graph SomeBlock Pass i j r).
  - apply numbered_names. exists x. now split.
  - apply numbered_names. exists y. now split.
  - intro Same. subst j. apply Lookup in A, B. congruence.
  - exact Reg.
  - exact Other.
Qed.

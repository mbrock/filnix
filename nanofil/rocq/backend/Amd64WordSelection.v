(** We follow each justified word access into the instruction
    list that the allocator sees. The instruction index, the
    block label and the jump all come from the compiler. We
    use the same argument for all block layouts. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64Patch Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64WriteKinds.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Instruction selection

    The backend can combine a pointer [[flight]] with an
    access or a comparison with a branch. The word subset
    contains neither producer. Each access survives as an
    individual instruction in the selected block. *)

Fixpoint select_words i ins :=
  match ins with
  | [] => []
  | fi :: tail => EPlain i (PInst fi) :: select_words (i + 1) tail
  end.

Lemma plan_words f p root addr cs ins out sy payload reads pis :
  word_rules f p root addr cs ins out ->
  all_some (lower_inst sy payload reads) ins = Some pis -> pis = map PInst ins.
Proof.
  revert cs pis. induction ins as [|fi rest IH]; intros cs pis Rules Plan.
  - now injection Plan as <-.
  - destruct Rules as [Head Tail]. cbn [all_some] in Plan.
    assert (Plain : lower_inst sy payload reads fi = Some (PInst fi)) by now destruct Head.
    rewrite Plain in Plan.
    destruct (all_some _ _) as [after|] eqn:Step in Plan; [|discriminate].
    injection Plan as <-. cbn [map]. f_equal. exact (IH _ _ Tail Step).
Qed.

Lemma selected_words f p root addr cs ins out reads i acc :
  word_rules f p root addr cs ins out ->
  build_einsts_rev reads i (map PInst ins) acc = rev (select_words i ins) ++ acc.
Proof.
  revert i acc cs. induction ins as [|fi rest IH]; intros i acc cs Rules; [reflexivity|].
  destruct Rules as [Head Tail]. destruct rest as [|next rest]; [reflexivity|].
  cbn [map build_einsts_rev].
  assert (No : try_fuse_flight reads i (PInst fi) (i+1) (PInst next) = None)
    by now destruct Head.
  rewrite No. cbn [select_words rev]. rewrite <- app_assoc.
  exact (IH (i+1) (EPlain i (PInst fi) :: acc) _ Tail).
Qed.

Lemma last_word f p root addr cs ins out i ei tail :
  word_rules f p root addr cs ins out ->
  rev (select_words i ins) = ei :: tail ->
  exists k fi before, ei = EPlain k (PInst fi) /\ word_rule f p root addr before fi.
Proof.
  revert i cs ei tail. induction ins as [|fi rest IH]; intros i cs ei tail Rules Eq;
    [discriminate|].
  destruct Rules as [Rule Rules]. cbn [select_words rev] in Eq.
  destruct (rev (select_words _ _)) as [|e es] eqn:Back.
  - injection Eq as <- <-. exists i,fi,cs. now split.
  - injection Eq as <- <-. exact (IH _ _ _ _ Rules Back).
Qed.

Lemma word_block_selected f p root addr cs ins out reads pb :
  word_rules f p root addr cs ins out -> pb_insts pb = map PInst ins ->
  build_eblock reads pb =
    mkEBlock (pb_label pb) (pb_phis pb) (select_words 0 ins) (EJumpPlain (pb_jump pb)).
Proof.
  intros Rules Plan. unfold build_eblock. rewrite Plan, (selected_words _ _ _ _ _ _ _ _ _ _ Rules).
  rewrite app_nil_r.
  assert (Forward : rev' (rev (select_words 0 ins)) = select_words 0 ins).
  { unfold rev'. now rewrite <- rev_alt, rev_involutive. }
  destruct (rev (select_words 0 ins)) as [|ei tail] eqn:Back.
  - rewrite <- Forward. now destruct (pb_jump pb) as [[|[]| | | |]| | | | | |].
  - destruct (last_word _ _ _ _ _ _ _ _ _ _ Rules Back) as (k & fi & before & -> & Rule).
    rewrite <- Forward.
    destruct (pb_jump pb) as [j| | | | | |]; try reflexivity.
    destruct j as [|v| | | |]; try reflexivity. destruct v; try reflexivity.
    now destruct Rule.
Qed.


(** ## Blocks and jumps

    Each lowered block keeps the original label and the
    jump targets. The facts at that label come from the IR
    validator. The postcondition describes what the block
    must supply on each of its outgoing edges. *)

Definition word_block md f p b pb :=
  let table := entries md f in
  pb_label pb = b_label b /\ pb_phis pb = [] /\
  pb_jump pb = lower_jump RVoid Registers (b_jump b) /\
  exists ins, pb_insts pb = map PInst ins /\
    forall root addr, exists out, carries table b out /\ word_rules f p root addr
      (word_spans root addr (facts_at table (b_label b)))
      ins (word_spans root addr out).

Lemma word_lowered md f p sy payload reads b pb :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  In b (fn_blocks f) -> block_lowered sy f Registers payload reads b pb ->
  word_block md f p b pb.
Proof.
  intros Valid Fn Sub Block (Label & Phis & Jump & ins & Fused & Lower).
  destruct (fused_word_rules _ _ _ _ _ RCX RDX Valid Fn Sub Block Fused)
    as (out & Edges & Rules).
  destruct Sub as [Args [Ret Blocks]]. rewrite Ret in Jump.
  pose proof Blocks as All. apply Forall_forall with (x := b) in All; [|exact Block].
  destruct All as [Empty _].
  split; [exact Label|]. split; [now rewrite Phis|]. split; [exact Jump|].
  exists ins. split; [exact (plan_words _ _ _ _ _ _ _ _ _ _ _ Rules Lower)|].
  intros root addr.
  exact (fused_word_rules _ _ _ _ _ root addr Valid Fn (conj Args (conj Ret Blocks))
    Block Fused).
Qed.


Lemma word_plan md f p sy pl :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl ->
  pl_return pl = Registers /\ Forall2 (word_block md f p) (fn_blocks f) (pl_blocks pl).
Proof.
  intros Valid Fn Sub Lower.
  destruct (lowered_blocks _ _ _ Lower) as (payload & reads & Protocol & Pairs).
  rewrite (proj1 (proj2 Sub)) in Protocol.
  assert (Ret : pl_return pl = Registers) by now injection Protocol.
  split; [exact Ret|]. rewrite Ret in Pairs.
  enough (forall bs pbs,
    Forall2 (block_lowered sy f Registers payload reads) bs pbs ->
    incl bs (fn_blocks f) -> Forall2 (word_block md f p) bs pbs)
    as All by (apply All; [exact Pairs|apply incl_refl]).
  intros bs pbs Walk.
  induction Walk as [|b pb bs pbs Head Tail IH]; intro Included.
  - constructor.
  - constructor.
    + exact (word_lowered _ _ _ _ _ _ _ _ Valid Fn Sub (Included _ (or_introl eq_refl)) Head).
    + apply IH. intros x X. apply Included. now right.
Qed.

Definition selected_block md f p pl b eb :=
  let table := entries md f in
  eb_label eb = b_label b /\ eb_phis eb = [] /\
  eb_jump eb = EJumpPlain (lower_jump RVoid Registers (b_jump b)) /\
  exists ins,
    eb_insts eb = select_words 0 ins /\
    (exists pb, In pb (pl_blocks pl) /\ pb_label pb = b_label b /\ pb_insts pb = map PInst ins) /\
    forall root addr, exists out, carries table b out /\ word_rules f p root addr
      (word_spans root addr (facts_at table (b_label b)))
      ins (word_spans root addr out).

Lemma selected_from_plan md f p pl b pb reads :
  In pb (pl_blocks pl) -> word_block md f p b pb ->
  selected_block md f p pl b (build_eblock reads pb).
Proof.
  intros Part (Label & Phis & Jump & ins & Body & Rules).
  destruct (Rules RCX RDX) as (out & _ & Legal).
  rewrite (word_block_selected _ _ _ _ _ _ _ _ _ Legal Body).
  split; [exact Label|]. split; [exact Phis|]. split; [now rewrite Jump|].
  exists ins. split; [reflexivity|]. split; [|exact Rules].
  exists pb. auto.
Qed.

Theorem word_selection md f p sy pl :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl ->
  Forall2 (selected_block md f p pl) (fn_blocks f) (allocated_blocks pl).
Proof.
  intros Valid Fn Sub Lower. rewrite allocated_blocks_map.
  destruct (word_plan _ _ _ _ _ Valid Fn Sub Lower) as [_ Pairs].
  set (reads := plan_read_counts_acc _ _).
  enough (forall bs pbs, Forall2 (word_block md f p) bs pbs -> incl pbs (pl_blocks pl) ->
    Forall2 (selected_block md f p pl) bs (map (build_eblock reads) pbs))
    as All by (apply All; [exact Pairs|apply incl_refl]).
  intros bs pbs Walk. induction Walk as [|b pb bs pbs Head Tail IH]; intro Included; [constructor|].
  constructor.
  - apply selected_from_plan; [apply Included; now left|exact Head].
  - apply IH. intros x X. apply Included. now right.
Qed.


(** ## Failure handlers

    The emitter makes a shared failure handler for every
    kind of check. Each test in a selected block has a
    matching handler even when the same kind occurs in
    another block. *)

Definition record_kind ks pi :=
  match inst_check_kind pi with Some k => kind_insert k ks | None => ks end.

Lemma instruction_kinds k pis acc :
  In k (fold_left record_kind pis acc) <->
  In k acc \/ exists pi, In pi pis /\ inst_check_kind pi = Some k.
Proof.
  revert acc. induction pis as [|pi rest IH]; intro acc.
  - cbn [fold_left In]. split; [now left|intros [H|[x [[] _]]]; exact H].
  - cbn [fold_left]. rewrite IH.
    assert (Step : In k (record_kind acc pi) <-> In k acc \/ inst_check_kind pi = Some k).
    { unfold record_kind. destruct (inst_check_kind pi); [rewrite kinds_inserted|]; intuition congruence. }
    rewrite Step. split.
    + intros [[Old|Hit]|[x [More Hit]]]; [now left| |].
      * right. exists pi. split; [now left|exact Hit].
      * right. exists x. split; [now right|exact Hit].
    + intros [Old|[x [[<-|More] Hit]]]; [left; now left|left; now right|].
      right. exists x. now split.
Qed.

Lemma plan_handler bs b pi k :
  In b bs -> In pi (pb_insts b) -> inst_check_kind pi = Some k ->
  In k (access_check_kinds bs).
Proof.
  intros Member Site Kind. unfold access_check_kinds.
  change (In k (fold_left (fun ks b => fold_left record_kind (pb_insts b) ks) bs [])).
  enough (forall acc, In k acc \/ In b bs ->
    In k (fold_left (fun ks b => fold_left record_kind (pb_insts b) ks) bs acc)) by auto.
  clear Member. induction bs as [|head rest IH]; intros acc Here.
  - destruct Here as [Old|[]]. exact Old.
  - cbn [fold_left]. apply IH. destruct Here as [Old|[<-|Later]]; [| |now right].
    + left. apply instruction_kinds. now left.
    + left. apply instruction_kinds. right. exists pi. now split.
Qed.

Lemma selected_handler md f p pl b eb i q k :
  selected_block md f p pl b eb ->
  In (EPlain i (PInst q)) (eb_insts eb) ->
  inst_check_kind (PInst q) = Some k ->
  In k (access_check_kinds (pl_blocks pl)).
Proof.
  intros (_ & _ & _ & ins & Body & (pb & Member & _ & Plan) & _) Site Kind.
  eapply plan_handler; [exact Member| |exact Kind]. rewrite Plan. apply in_map.
  rewrite Body in Site.
  assert (Kept : forall ins j, In (EPlain i (PInst q)) (select_words j ins) -> In q ins).
  { induction ins0 as [|fi rest IH]; intros j At; [contradiction|].
    destruct At as [Eq|Later].
    - left. now injection Eq.
    - right. exact (IH _ Later). }
  exact (Kept _ _ Site).
Qed.


Lemma paired_labels {A B} (a : A -> name) (b : B -> name) R xs ys :
  Forall2 R xs ys -> (forall x y, R x y -> b y = a x) -> map b ys = map a xs.
Proof.
  intros Pairs Labels. induction Pairs as [|x y xs ys Here Rest IH]; [reflexivity|].
  cbn [map]. now rewrite IH, (Labels x y Here).
Qed.

Lemma paired_source {A B} (R : A -> B -> Prop) xs ys y :
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intros Pairs. induction Pairs as [|x a xs ys Here Rest IH]; [contradiction|].
  intros [<-|Later].
  - exists x. split; [now left|exact Here].
  - destruct (IH Later) as (z & At & Relation). exists z. split; [now right|exact Relation].
Qed.

Theorem word_labels md f p sy pl :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl ->
  map eb_label (allocated_blocks pl) = map b_label (fn_blocks f) /\
  map pb_label (pl_blocks pl) = map b_label (fn_blocks f) /\
  no_dups (map eb_label (allocated_blocks pl)) = true /\
  Forall (fun pb => pb_phis pb = []) (pl_blocks pl).
Proof.
  intros Valid Fn Sub Lower.
  destruct (word_plan _ _ _ _ _ Valid Fn Sub Lower) as [_ Plan].
  pose proof (word_selection _ _ _ _ _ Valid Fn Sub Lower) as Selected.
  assert (Names : map eb_label (allocated_blocks pl) = map b_label (fn_blocks f)).
  { eapply paired_labels; [exact Selected|]. intros b eb [Same _]. exact Same. }
  split; [exact Names|]. split.
  - eapply paired_labels; [exact Plan|]. intros b pb [Same _]. exact Same.
  - split.
    + rewrite Names. exact (proj1 (validated_blocks _ _ Valid Fn)).
    + rewrite Forall_forall. intros pb Member.
      destruct (paired_source _ _ _ _ Plan Member) as (b & _ & _ & Empty & _).
      exact Empty.
Qed.

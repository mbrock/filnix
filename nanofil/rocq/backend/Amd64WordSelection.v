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
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence Amd64EmitKinds.
From Backend Require Import Amd64EmitLimitUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Instruction selection

    The backend can combine a pointer [[flight]] with an
    access or a comparison with a branch. The word subset
    contains neither producer. Each access survives as an
    individual instruction in the selected block.
    A span test survives only when some use remains
    after fusion. No limit can survive. The plan retains
    the index of each omitted operation. *)

Definition planned_word (aux : nmap unit) fi :=
  match fi with
  | FPlain (Let d W (SpanTest _ _) [_])
  | FPlain (Let d L (Limit _) [_]) =>
      if nm_mem d aux then PInst fi else PAbi []
  | _ => PInst fi
  end.

Inductive plan_rule f p root addr cs : pinst -> Prop :=
| Present fi : word_rule f p root addr cs fi -> plan_rule f p root addr cs (PInst fi)
| Omitted : plan_rule f p root addr cs (PAbi []).

Definition after_plan root addr cs pi :=
  match pi with PInst fi => after_word root addr cs fi | _ => cs end.

Fixpoint plan_rules f p root addr cs ins out : Prop :=
  match ins with
  | [] => incl out cs
  | pi :: tail => plan_rule f p root addr cs pi /\
      plan_rules f p root addr (after_plan root addr cs pi) tail out
  end.

Fixpoint select_words i ins :=
  match ins with
  | [] => []
  | pi :: tail => EPlain i pi :: select_words (i + 1) tail
  end.

Lemma planned_action f p root addr cs fi sy payload reads :
  limits_absent f reads -> fused_rule f p root addr cs fi ->
  lower_inst sy payload reads fi = Some (planned_word reads fi) /\
  plan_rule f p root addr cs (planned_word reads fi) /\
  after_plan root addr cs (planned_word reads fi) = after_word root addr cs fi.
Proof.
  intros Absent Head. destruct Head as [fi Rule|d size Here].
  - assert (Choice : (planned_word reads fi = PInst fi) \/
      (planned_word reads fi = PAbi [] /\ after_word root addr cs fi = cs)).
    { destruct Rule; try solve [now left]. cbn [planned_word].
      destruct (nm_mem _ _); [now left|right; now split]. }
    split.
    { destruct Rule; try reflexivity.
      cbn [lower_inst planned_word]. now destruct (nm_mem _ _). }
    destruct Choice as [->|[-> Same]].
    + split; [now apply Present|reflexivity].
    + split; [constructor|now rewrite Same].
  - cbn [lower_inst planned_word]. rewrite (Absent d Here). repeat constructor.
Qed.

Lemma plan_words f p root addr cs ins out sy payload reads pis :
  limits_absent f reads -> word_rules f p root addr cs ins out ->
  all_some (lower_inst sy payload reads) ins = Some pis ->
  pis = map (planned_word reads) ins /\ plan_rules f p root addr cs pis out.
Proof.
  intro Absent. revert cs pis. induction ins as [|fi rest IH]; intros cs pis Rules Plan.
  - injection Plan as <-. now split.
  - destruct Rules as [Head Tail]. cbn [all_some] in Plan.
    destruct (planned_action _ _ _ _ _ _ sy payload _ Absent Head) as (Plain & Chosen & Same).
    rewrite Plain in Plan.
    destruct (all_some _ _) as [after|] eqn:Step in Plan; [|discriminate].
    injection Plan as <-.
    destruct (IH _ _ Tail Step) as [Eq Next]. split; [now rewrite Eq|].
    split; [exact Chosen|]. now rewrite Same.
Qed.

Lemma selected_words f p root addr cs ins out reads i acc :
  plan_rules f p root addr cs ins out ->
  build_einsts_rev reads i ins acc = rev (select_words i ins) ++ acc.
Proof.
  revert i acc cs. induction ins as [|fi rest IH]; intros i acc cs Rules; [reflexivity|].
  destruct Rules as [Head Tail]. destruct rest as [|next rest]; [reflexivity|].
  cbn [map build_einsts_rev].
  assert (No : try_fuse_flight reads i fi (i+1) next = None)
    by (destruct Head as [x H|]; [now destruct H|reflexivity]).
  rewrite No. cbn [select_words rev]. rewrite <- app_assoc.
  exact (IH (i+1) (EPlain i fi :: acc) _ Tail).
Qed.

Lemma last_word f p root addr cs ins out i ei tail :
  plan_rules f p root addr cs ins out ->
  rev (select_words i ins) = ei :: tail ->
  exists k fi before, ei = EPlain k fi /\ plan_rule f p root addr before fi.
Proof.
  revert i cs ei tail. induction ins as [|fi rest IH]; intros i cs ei tail Rules Eq;
    [discriminate|].
  destruct Rules as [Rule Rules]. cbn [select_words rev] in Eq.
  destruct (rev (select_words _ _)) as [|e es] eqn:Back.
  - injection Eq as <- <-. exists i,fi,cs. now split.
  - injection Eq as <- <-. exact (IH _ _ _ _ Rules Back).
Qed.

Lemma word_block_selected f p root addr cs ins out reads pb :
  plan_rules f p root addr cs ins out -> pb_insts pb = ins ->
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
    destruct Rule as [x H|]; [now destruct H|reflexivity].
Qed.


(** ## Blocks and jumps

    Each lowered block keeps the original label and the
    jump targets. The facts at that label come from the IR
    validator and the checks that dominate it. The postcondition describes what the block
    must supply on each of its outgoing edges. *)

Definition word_block md f p b pb :=
  let table := native_facts md f in
  pb_label pb = b_label b /\ pb_phis pb = [] /\
  pb_jump pb = lower_jump (fn_ret f) Registers (b_jump b) /\
  forall root addr, exists out, passes_claims table b out /\ plan_rules f p root addr
      (word_spans root addr (table (b_label b)))
      (pb_insts pb) (word_spans root addr out).

Lemma word_lowered md f p sy payload reads b pb :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  limits_absent f reads -> In b (fn_blocks f) -> block_lowered sy f Registers payload reads b pb ->
  word_block md f p b pb.
Proof.
  intros Valid Fn Sub Absent Block (Label & Phis & Jump & ins & Fused & Lower).
  destruct Sub as [Args [Ret Blocks]].
  pose proof Blocks as All. apply Forall_forall with (x := b) in All; [|exact Block].
  destruct All as [Empty _].
  split; [exact Label|]. split; [now rewrite Phis|]. split; [exact Jump|].
  intros root addr.
  destruct (fused_word_rules _ _ _ _ _ root addr Valid Fn (conj Args (conj Ret Blocks))
    Block Fused) as (after & Passed & Steps).
  exists after. split; [exact Passed|]. exact (proj2 (plan_words _ _ _ _ _ _ _ _ _ _ _ Absent Steps Lower)).
Qed.


Lemma word_plan md f p sy pl :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl ->
  pl_return pl = Registers /\ Forall2 (word_block md f p) (fn_blocks f) (pl_blocks pl).
Proof.
  intros Valid Fn Sub Lower.
  destruct (lowering_source _ _ _ Lower) as (payload & fs & Built & Protocol & Pairs).
  pose proof (fused_limits _ _ _ Valid Fn Built) as Absent.
  set (reads := auxiliary_reads fs) in *.
  rewrite (word_protocol _ _ Sub) in Protocol.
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
    + exact (word_lowered _ _ _ _ _ _ _ _ Valid Fn Sub Absent (Included _ (or_introl eq_refl)) Head).
    + apply IH. intros x X. apply Included. now right.
Qed.

Definition selected_block md f p pl b eb :=
  let table := native_facts md f in
  eb_label eb = b_label b /\ eb_phis eb = [] /\
  eb_jump eb = EJumpPlain (lower_jump (fn_ret f) Registers (b_jump b)) /\
  exists ins,
    eb_insts eb = select_words 0 ins /\
    (exists pb, In pb (pl_blocks pl) /\ pb_label pb = b_label b /\ pb_insts pb = ins) /\
    forall root addr, exists out, passes_claims table b out /\ plan_rules f p root addr
      (word_spans root addr (table (b_label b)))
      ins (word_spans root addr out).

Lemma selected_from_plan md f p pl b pb reads :
  In pb (pl_blocks pl) -> word_block md f p b pb ->
  selected_block md f p pl b (build_eblock reads pb).
Proof.
  intros Part (Label & Phis & Jump & Rules).
  destruct (Rules RCX RDX) as (out & _ & Legal).
  rewrite (word_block_selected _ _ _ _ _ _ _ _ _ Legal eq_refl).
  split; [exact Label|]. split; [exact Phis|]. split; [now rewrite Jump|].
  exists (pb_insts pb). split; [reflexivity|]. split; [|exact Rules].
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

Lemma selected_handler md f p pl b eb i q k :
  selected_block md f p pl b eb ->
  In (EPlain i (PInst q)) (eb_insts eb) ->
  inst_check_kind (PInst q) = Some k ->
  In k (access_check_kinds (pl_blocks pl)).
Proof.
  intros (_ & _ & _ & ins & Body & (pb & Member & _ & Plan) & _) Site Kind.
  eapply plan_handler; [exact Member| |exact Kind]. rewrite Plan.
  rewrite Body in Site.
  assert (Kept : forall ins j, In (EPlain i (PInst q)) (select_words j ins) -> In (PInst q) ins).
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

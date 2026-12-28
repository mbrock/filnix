(** A raw access consumes a [[proof]] in the IR. The backend reads
    the checked pointer instead. We show that the operand it drops
    has no register home, then recover the separate checks for the
    original instructions from the check for one fused instruction. *)

From Stdlib Require Import List Bool ZArith Lia Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Fuse Abi Layout EmitInst Regs Located LocatedAllocation LocatedLive
  LocatedGraph LocatedScan LocatedBranch LocatedFlight LocatedStages.
Import ListNotations.
Local Open Scope list_scope.

Definition proof_operand i :=
  match i with
  | Let _ _ (RawLoad _ _ | RawLoadPointer _ _ | RawCas _ _ | HalfCheck _ _ _ _ _) (Tmp q :: _)
  | RawStore _ _ _ (Tmp q) | RawStorePointer _ _ (Tmp q) _ | Touch q
  | RawCall _ (Tmp q) _ => Some q
  | _ => None
  end.

Lemma proof_input md types i q : valid_inst md types i = true -> proof_operand i = Some q ->
  valid_use types A (Tmp q) = true \/ valid_use types F (Tmp q) = true.
Proof.
  intros V H. destruct i; try discriminate.
  - destruct o; try discriminate; destruct args as [|[x| |] rest]; try discriminate;
      injection H as ->; destruct k; cbn [valid_inst op_arg_classes combine forallb fst snd] in V;
      repeat rewrite andb_true_iff in V; tauto.
  - left. destruct a; try discriminate. injection H as ->. cbn [valid_inst] in V.
    destruct (width_value_ok _) in V; [now apply andb_true_iff in V as [_ V]|discriminate].
  - left. destruct a; try discriminate. injection H as ->. now apply andb_true_iff in V as [_ V].
  - right. destruct callee; try discriminate. injection H as ->. now apply andb_true_iff in V as [V _].
  - injection H as ->. now left.
Qed.

Lemma prepared_operand i : proof_operand (prepared_check i) = proof_operand i /\
  (plain_inst i = true -> plain_inst (prepared_check i) = true).
Proof.
  destruct i; try solve [split; auto]. destruct k; try solve [split; auto].
  destruct o; try solve [split; auto]; cbn [prepared_check];
    repeat match goal with
    | |- proof_operand (match ?v with _ => _ end) = _ /\ _ => destruct v
    end; split; try reflexivity; cbn [plain_inst forallb]; repeat rewrite andb_true_iff; tauto.
Qed.

Definition suitable pm i := plain_inst i = true /\ forall q, proof_operand i = Some q -> unplaced pm [q].

Lemma prepared_suitable md f pl rc b : valid md = Some true -> plain_module md ->
  In (IFunc f) md -> In b (fn_blocks f) ->
  Forall (suitable (allocated_placement f pl rc)) (prepared_insts (b_insts b)).
Proof.
  intros V Plain M B. specialize (Plain f M).
  apply andb_true_iff in Plain as [Va Blocks]. apply negb_true_iff in Va.
  apply forallb_forall with (x:=b) in Blocks; [|exact B].
  apply andb_true_iff in Blocks as [Blocks _]. apply andb_true_iff in Blocks as [_ Body].
  destruct (facts _ _ V M) as (first & bs & _ & _ & _ & _ & Valid).
  apply forallb_forall with (x:=b) in Valid; [|exact B]. unfold valid_block in Valid.
  repeat rewrite andb_true_iff in Valid. destruct Valid as [[[_ Insts] _] _].
  apply Forall_forall. intros i I. apply in_flat_map in I as (j & J & E).
  assert (Same : prepared_check j = i) by (destruct j; try contradiction; now destruct E as [E|[]]).
  subst i. destruct (prepared_operand j) as [Eq P]. split.
  - apply P. now apply forallb_forall with (x:=j) in Body.
  - intros q Q n r R [<-|[]]. rewrite Eq in Q.
    apply forallb_forall with (x:=j) in Insts; [|exact J].
    pose proof (proof_input _ _ _ _ Insts Q) as T. cbn [valid_use] in T.
    cbn [allocated_placement pm_home] in R. unfold temp_home, has_home, function_temps, body_params in R.
    rewrite Va in R. fold (temp_defs f) in R.
    destruct (lookup q (temp_defs f)) as [[]|]; destruct T; try discriminate;
      rewrite andb_false_r in R; discriminate.
Qed.

(** An access has the same destination and calls the same helper
    with or without its check. The access can also read a pointer
    that the original instruction obtained from its proof. *)
Record reflects_event pm i e : Prop := {
  same_results : outputs_of i = results e;
  same_helper : inst_call i = helper e;
  enough_reads : forall n r, pm_home pm n = HReg r -> uses i n -> reads_name e n
}.

Definition access_event a := Event (fun n => In n (access_uses a)) (map fst (access_defs a)) (access_call a).

Lemma access_event_ok pm st i q p a : suitable pm i -> proven_access st i q p = Some a ->
  reflects_event pm i (access_event a).
Proof.
  intros [_ Proof] E. unfold proven_access in E.
  repeat match type of E with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <-;
    constructor; try reflexivity; intros z hr R [Read|Bad]; try contradiction.
  all: cbn [proof_operand] in Proof; specialize (Proof _ eq_refl _ _ R);
    cbn [inst_uses value_temps flat_map app reads_name access_event access_uses] in Read |- *;
    rewrite ?in_app_iff; cbn [In] in Read, Proof; try tauto.
  all: rewrite ?in_app_iff in Read; cbn [In] in Read; tauto.
Qed.

Lemma plain_event_ok pm i : suitable pm i -> not_emitted i = false ->
  reflects_event pm i (fused_event (FPlain i)).
Proof.
  intros [Plain _] Emit. constructor; [reflexivity| |].
  - destruct i; try discriminate; try reflexivity. destruct o; try reflexivity; destruct k; discriminate.
  - intros n r R [Read|Extra]; [exact Read|]. destruct i; try contradiction.
    destruct k; try contradiction. destruct o; try contradiction.
    cbn [plain_inst] in Plain. rewrite andb_false_r in Plain. discriminate.
Qed.

Lemma place_read p a n : access_place a = AtValue p -> In n (value_temps [p]) -> In n (access_uses a).
Proof.
  destruct a; cbn [access_place access_uses]; intros -> I; cbn [place_uses]; rewrite ?in_app_iff; auto.
Qed.

Lemma proven_place i q p a : proven_access Heap i q p = Some a -> access_place a = p.
Proof.
  unfold proven_access. intro E.
  repeat match type of E with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <-; reflexivity.
Qed.

(** A check that fuses with an access never calls a helper itself.
    Its result vanishes. We record it separately so the scan can
    recover both instructions once we know that result has no home. *)
Inductive group pm i rest fi : bool -> Prop :=
| alone : reflects_event pm i (fused_event fi) -> group pm i rest fi false
| together j tail d k : rest = j :: tail -> inst_temp_defs i = [(d,k)] -> (k = A \/ k = F) ->
    inst_call i = RCallNone ->
    (forall n r, pm_home pm n = HReg r -> uses i n -> reads_name (fused_event fi) n) ->
    reflects_event pm j (fused_event fi) -> group pm i rest fi true.

(** Dispatch reads the function pointer from the check and all the
    arguments from the raw call. It drops only the check's proof. *)
Lemma dispatch_group pm d p r n args rest : suitable pm (RawCall r (Tmp n) args) ->
  group pm (Let d F CheckFunction [p]) (RawCall r (Tmp n) args :: rest) (FCall r p args) true.
Proof.
  intros [_ Drop]. eapply together; [reflexivity|reflexivity|auto|reflexivity| |].
  - intros z hr R [Read|Bad]; [|contradiction].
    cbn [inst_uses fused_event reads_name finst_uses value_temps flat_map] in Read |- *.
    rewrite app_nil_r in Read. apply in_or_app. now left.
  - constructor; [reflexivity|reflexivity|]. intros z hr R [[Same|Args]|Bad].
    + exfalso. apply (Drop _ eq_refl _ _ R). now left.
    + cbn [fused_event reads_name finst_uses value_temps flat_map]. apply in_or_app. now right.
    + contradiction.
Qed.

Lemma direct_group pm i rest fi take : suitable pm i -> Forall (suitable pm) rest ->
  fused_inst i rest = Some (fi,take) -> group pm i rest fi take.
Proof.
  intros Good Tail E. pose proof Good as [Plain Proof]. unfold fused_inst in E.
  repeat match type of E with
  | (if not_emitted ?v then _ else _) = _ => destruct (not_emitted v) eqn:Emit
  | (match proven_access ?s ?j ?q ?p with _ => _ end) = _ => destruct (proven_access s j q p) eqn:Access
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <- <-; try solve [apply alone; now apply plain_event_ok].
  all: inversion Tail as [|j tail First _]; subst; try solve [destruct First as [Bad _]; discriminate].
  all: try solve [now apply dispatch_group].
  all: eapply together; [reflexivity|reflexivity|auto|reflexivity| |exact (access_event_ok _ _ _ _ _ _ First Access)].
  all: intros z hr R [Read|Bad]; try contradiction;
    apply (place_read _ _ _ (proven_place _ _ _ _ Access)); try exact Read.
  all: destruct Read as [Same|Read]; [exfalso; apply (Proof _ eq_refl _ _ R); now left|exact Read].
Qed.

Lemma step_group pm single pr i rest fi take : suitable pm i -> Forall (suitable pm) rest ->
  fused_step single pr i rest = Some (fi,take) -> group pm i rest fi take.
Proof.
  intros Good Tail. unfold fused_step. intro E.
  match type of E with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] p]|]
  end.
  - destruct (_ && _) in E; [|discriminate].
    destruct (proven_access Heap i q (AtValue p)) as [a|] eqn:Access; [|discriminate].
    injection E as <- <-. apply alone. exact (access_event_ok _ _ _ _ _ _ Good Access).
  - now apply direct_group.
Qed.

Lemma reflect_crossing pm tm rm bs ins outs before after i e : reflects_event pm i e ->
  crosses pm tm rm bs ins outs e before after -> crosses pm tm rm bs ins outs (source_event i) before after.
Proof.
  intros [D C Uses] [Carry Save Pair]. constructor; cbn [source_event reads_name helper results]; rewrite D.
  - intros n t N [Read|Next]; apply (Carry _ _ N); [|now right].
    destruct N as [_ [r R]]. left. exact (Uses _ _ R Read).
  - rewrite C. intros n t N [[Call Read]|Next]; apply (Save _ _ N); [|now right].
    destruct N as [_ [r R]]. left. exact (conj Call (Uses _ _ R Read)).
  - exact Pair.
Qed.

Lemma prepend_event pm i e xs ys : reflects_event pm i e -> stage pm xs ys ->
  stage pm (source_event i :: xs) (e :: ys).
Proof.
  intros Reflect (gone & Defs & Expand). exists gone. split.
  - cbn [flat_map results source_event]. rewrite (same_results _ _ _ Reflect), <- app_assoc.
    now apply Permutation_app_head.
  - intros Gone tm rm bs ins outs before after (mid & Step & Tail). exists mid. split.
    + exact (reflect_crossing _ _ _ _ _ _ _ _ _ _ Reflect Step).
    + now apply Expand.
Qed.

Lemma prepend_check pm i j d e xs ys : outputs_of i = [d] -> inst_call i = RCallNone ->
  (forall n r, pm_home pm n = HReg r -> uses i n -> reads_name e n) ->
  reflects_event pm j e -> stage pm xs ys -> stage pm (source_event i :: source_event j :: xs) (e :: ys).
Proof.
  intros D Silent Read Reflect (gone & Defs & Expand). exists (d::gone). split.
  - cbn [flat_map results source_event]. rewrite D, (same_results _ _ _ Reflect). cbn [app].
    apply Permutation_trans with (d :: (results e ++ flat_map results ys) ++ gone).
    + rewrite <- app_assoc. apply perm_skip, Permutation_app_head. exact Defs.
    + apply Permutation_middle.
  - intros Gone tm rm bs ins outs before after (mid & Step & Tail). exists before. split.
    + constructor; cbn [source_event reads_name helper results]; rewrite D.
      * intros n t N [I|[Next _]]; [|exact Next]. apply (carries _ _ _ _ _ _ _ _ _ Step _ _ N).
        destruct N as [_ [r R]]. left. exact (Read _ _ R I).
      * rewrite Silent. intros n t N [[Bad _]|[Bad _]]; congruence.
      * intros n t x u N [_ [r R]] _ _ [Eq|[]]. exfalso. apply (Gone _ _ R). now left.
    + exists mid. split; [exact (reflect_crossing _ _ _ _ _ _ _ _ _ _ Reflect Step)|].
      apply Expand; [|exact Tail]. intros n r R I. apply (Gone _ _ R). now right.
Qed.

(** Fusion accumulates its output in reverse order. The induction
    separates the old accumulator from the instructions emitted for
    the suffix, whether the first check takes its access or not. *)
Lemma fuse_body pm single xs pr acc fis : Forall (suitable pm) xs ->
  fused_insts single xs pr acc = Some fis ->
  exists code, fis = rev acc ++ code /\ stage pm (map source_event xs) (map fused_event code).
Proof.
  remember (length xs) as fuel. assert (Bound : (length xs <= fuel)%nat) by lia. clear Heqfuel.
  revert xs pr acc Bound. induction fuel as [|fuel IH]; intros [|i rest] pr acc Bound Good Done;
    cbn [length] in Bound; try lia.
  1,2: injection Done as <-; exists []; unfold rev'; rewrite <- rev_alt, app_nil_r; split; [reflexivity|].
  1,2: exists []; split; [reflexivity|auto].
  inversion Good as [|first tail I T]; subst. cbn [fused_insts] in Done.
  destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step in Done; [|discriminate].
  destruct (step_group _ _ _ _ _ _ _ I T Step) as [Reflect|j tail d k Eq Def _ Silent Read Reflect].
  - destruct (IH rest _ (fi::acc) ltac:(lia) T Done) as (code & E & S).
    exists (fi::code). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
    exact (prepend_event _ _ _ _ _ Reflect S).
  - subst rest. inversion T as [|first rest J Tail]; subst. cbn [length] in Bound.
    destruct (IH tail _ (fi::acc) ltac:(lia) Tail Done) as (code & E & S).
    exists (fi::code). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
    assert (D : outputs_of i = [d]) by (unfold outputs_of; now rewrite Def).
    exact (prepend_check _ _ _ _ _ _ _ D Silent Read Reflect S).
Qed.

Theorem fusion_preserves_scan md : valid md = Some true -> plain_module md -> fuse_statement md.
Proof.
  intros V Plain f pl rc fs b fis (M & _ & _ & _ & B) Fuse.
  destruct (fuse_body _ _ _ _ _ _ (prepared_suitable _ _ pl rc _ V Plain M B) Fuse) as (code & -> & S).
  exact S.
Qed.

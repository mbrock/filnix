(** The frame allocator sees fused instructions before the ABI pass.
    We follow a live name to this point whether its address ends up
    in a register or in a spill slot. At a write, we also locate
    the fused instruction that defines the destination. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate Walk.
From Backend Require Import Asm Plan Fuse Abi Layout Regs Amd64Survives Located LocatedAllocation
  LocatedGraph LocatedScan LocatedStages LocatedFuse LocatedPrepare.
From Backend Require Amd64Lowering Amd64ProofPrefix Amd64EmitExpand.
Import ListNotations.
Local Open Scope list_scope.

Definition keep f pl n := has_home (function_temps f) (materialized f (allocated_blocks pl)) n = true.

Fixpoint FD (xs : list finst) (last : Prop) (n : name) : Prop :=
  match xs with
  | [] => last
  | i :: rest => In n (finst_uses i) \/ (FD rest last n /\ ~ In n (map fst (finst_defs i)))
  end.

(** The operand lemmas hold for every register map. To ask them
    about one name, we put just that name in the map. This is a
    test of [has_home], not an assignment used by the compiler. *)
Definition probe rc n := mkRCtx (rc_cx rc) (nm_add n HRbx nm_empty) (rc_class rc)
  (rc_saves rc) (rc_framed rc) (rc_sy rc).

Lemma probe_home f pl rc n : keep f pl n -> pm_home (allocated_placement f pl (probe rc n)) n = HReg HRbx.
Proof.
  unfold keep. intro K. cbn [allocated_placement pm_home]. unfold temp_home. rewrite K.
  cbn [key_pm_loc probe rc_reg]. now rewrite nm_find_add, name_eqb_refl.
Qed.

Lemma proof_absent f pl n kind : NoDup (map fst (function_temps f)) -> keep f pl n ->
  (kind = A \/ kind = F) -> ~ In (n,kind) (function_temps f).
Proof.
  unfold keep, has_home. generalize (function_temps f). intros xs U Home Proof I.
  assert (K : lookup n xs = Some kind).
  { clear Home. induction xs as [|[x k] xs IH]; [contradiction|].
    inversion U as [|? ? Fresh Tail]. cbn [lookup]. destruct I as [E|I].
    - injection E as -> ->. now rewrite name_eqb_refl.
    - destruct (name_eqb n x) eqn:Eq; [|now apply IH]. apply term_eqb_eq in Eq. subst x.
      exfalso. apply Fresh. rewrite <- Eq. exact (in_map fst _ _ I). }
  destruct Proof as [->| ->]; rewrite K, andb_false_r in Home; discriminate.
Qed.

Definition survives_write fis last n d := exists left fi right,
  fis = left ++ fi :: right /\ In d (map fst (finst_defs fi)) /\ FD right last n.

Record follows_body xs fis last n : Prop := {
  entry_demand : demand xs last n -> FD fis last n;
  written_demand : forall d pre i rest, (forall k, k = A \/ k = F -> ~ In (d,k) (inst_temp_defs i)) ->
    xs = pre ++ i :: rest -> demand rest last n -> ~ In n (outputs_of i) ->
    In d (outputs_of i) -> survives_write fis last n d
}.

Lemma one_more pm xs fis last n i fi : pm_home pm n = HReg HRbx ->
  reflects_event pm i (fused_event fi) -> follows_body xs fis last n ->
  follows_body (i :: xs) (fi :: fis) last n.
Proof.
  intros Home [Defs _ Read] [Entry Write]. constructor.
  - intros [Use|[Next Old]].
    + left. exact (Read _ _ Home Use).
    + right. rewrite Defs in Old. split; [now apply Entry|exact Old].
  - intros d [|x pre] j rest Value Eq Next Old Def.
    + injection Eq as <- <-. exists [], fi, fis. rewrite Defs in Def. split; [reflexivity|].
      split; [exact Def|now apply Entry].
    + injection Eq as _ Eq. destruct (Write _ _ _ _ Value Eq Next Old Def) as (l & a & r & -> & W).
      exists (fi::l), a, r. now split.
Qed.

Lemma fuse_demand pm single n last xs pr acc fis : pm_home pm n = HReg HRbx ->
  Forall (suitable pm) xs -> fused_insts single xs pr acc = Some fis ->
  exists code, fis = rev acc ++ code /\ follows_body xs code last n.
Proof.
  intro Home. remember (length xs) as fuel. assert (Bound : (length xs <= fuel)%nat) by lia. clear Heqfuel.
  revert xs pr acc Bound. induction fuel as [|fuel IH]; intros [|i rest] pr acc Bound Good Done;
    cbn [length] in Bound; try lia.
  1,2: injection Done as <-; exists []; unfold rev'; rewrite <- rev_alt, app_nil_r; split; [reflexivity|].
  1,2: constructor; [auto|intros d [|x pre] j rest Value Eq; discriminate].
  inversion Good as [|first tail I T]; subst. cbn [fused_insts] in Done.
  destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step in Done; [|discriminate].
  destruct (step_group _ _ _ _ _ _ _ I T Step) as [Reflect|j tail d k Eq Def Proof Silent Read Reflect].
  - destruct (IH rest _ (fi::acc) ltac:(lia) T Done) as (code & E & S).
    exists (fi::code). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
    exact (one_more _ _ _ _ _ _ _ Home Reflect S).
  - subst rest. inversion T as [|first rest J Tail]; subst. cbn [length] in Bound.
    destruct (IH tail _ (fi::acc) ltac:(lia) Tail Done) as (code & E & S).
    exists (fi::code). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
    destruct (one_more _ _ _ _ _ _ _ Home Reflect S) as [Entry Write]. constructor.
    + intros [Use|[Next _]]; [left; exact (Read _ _ Home Use)|now apply Entry].
    + intros x [|y pre] a rest Value Eq Next Old D.
      * injection Eq as <- <-. unfold outputs_of in D. rewrite Def in D, Value.
        destruct D as [<-|[]]. exfalso. apply (Value _ Proof). now left.
      * injection Eq as _ Eq. exact (Write _ _ _ _ Value Eq Next Old D).
Qed.

(** Preparation skips source locations and rewrites checks. The
    retained-read guard ensures that a rewritten check still reads
    each operand that has a home. *)
Lemma prepare_demand md f pl rc fs b xs last n : valid md = Some true -> no_dropped_reads md ->
  source_block md f pl rc fs b -> keep f pl n -> incl xs (b_insts b) ->
  demand xs last n -> demand (prepared_insts xs) last n.
Proof.
  intros V Reads (M & L & C & F & B) K. induction xs as [|i xs IH]; [auto|].
  intros Sub Next. assert (Here : In i (b_insts b)) by (apply Sub; now left).
  specialize (IH ltac:(intros x X; apply Sub; now right)).
  rewrite Amd64ProofPrefix.prepared_cons. destruct (Amd64ProofPrefix.location i) eqn:Loc.
  - destruct i; try discriminate. destruct Next as [[[]|[]]|[Next _]]. now apply IH.
  - destruct Next as [Use|[Next Old]].
    + left. exact (prepared_reads _ _ _ _ _ _ _ _ V M (Amd64Lowering.validated_inst _ _ _ _ V M B Here)
        (Reads _ _ _ _ _ _ M L C F B Here) (probe_home _ _ rc _ K) Use).
    + right. split; [now apply IH|]. change (~ In n (outputs_of (prepared_check i))).
      unfold outputs_of. now rewrite Amd64EmitExpand.prepared_definitions.
Qed.

Lemma prepared_body md f pl rc fs b fis last n : valid md = Some true -> plain_module md ->
  source_block md f pl rc fs b -> fuses f b fis -> keep f pl n ->
  follows_body (prepared_insts (b_insts b)) fis last n.
Proof.
  intros V Plain (M & _ & _ & _ & B) Fuse K.
  destruct (fuse_demand _ _ _ last _ _ _ _ (probe_home _ _ rc _ K)
    (prepared_suitable _ _ _ _ _ V Plain M B) Fuse) as (code & -> & S). exact S.
Qed.

Theorem fused_demand md f pl rc fs b fis last n : valid md = Some true -> plain_module md ->
  no_dropped_reads md -> source_block md f pl rc fs b -> fuses f b fis -> keep f pl n ->
  demand (b_insts b) last n -> FD fis last n.
Proof.
  intros V Plain Reads Src Fuse K Next.
  apply (entry_demand _ _ _ _ (prepared_body _ _ _ _ _ _ _ last _ V Plain Src Fuse K)).
  exact (prepare_demand _ _ _ _ _ _ _ _ _ V Reads Src K (incl_refl _) Next).
Qed.

(** Fusion can absorb a check into its access. The only definition
    that disappears there is a proof, which never has a home. *)
Theorem fused_write md f pl rc fs b fis last n d pre i rest : valid md = Some true -> plain_module md ->
  no_dropped_reads md -> source_block md f pl rc fs b -> fuses f b fis -> keep f pl n -> keep f pl d ->
  b_insts b = pre ++ i :: rest -> demand rest last n -> ~ In n (outputs_of i) ->
  In d (outputs_of i) -> survives_write fis last n d.
Proof.
  intros V Plain Reads Src Fuse K D Eq Next Old Def.
  destruct (prepared_body _ _ _ _ _ _ _ last _ V Plain Src Fuse K) as [_ W].
  assert (Sub : incl rest (b_insts b)) by (rewrite Eq; intros x X; apply in_or_app; right; now right).
  specialize (W d (prepared_insts pre) (prepared_check i) (prepared_insts rest)).
  apply W.
  - rewrite Amd64EmitExpand.prepared_definitions. intros k Proof H. destruct Src as (M & _ & _ & _ & B).
    apply (proof_absent _ _ _ _ (valid_function_temps _ _ V M) D Proof). unfold function_temps.
    apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. right. apply in_flat_map. exists i. split; [rewrite Eq; apply in_or_app; right; now left|exact H].
  - rewrite Eq. unfold prepared_insts at 1. rewrite flat_map_app. fold (prepared_insts (i :: rest)).
    rewrite Amd64ProofPrefix.prepared_cons. destruct (Amd64ProofPrefix.location i) eqn:Loc; [|reflexivity].
    destruct i; try discriminate. contradiction.
  - exact (prepare_demand _ _ _ _ _ _ _ _ _ V Reads Src K Sub Next).
  - unfold outputs_of. now rewrite Amd64EmitExpand.prepared_definitions.
  - unfold outputs_of. now rewrite Amd64EmitExpand.prepared_definitions.
Qed.

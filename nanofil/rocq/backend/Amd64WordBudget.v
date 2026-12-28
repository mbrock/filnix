(** We bound the stack space for any graph of word
    instructions. A function that satisfies this bound
    has room for every stack displacement in the AMD64
    instruction encoding. We count the original IR
    definitions, so the bound does not depend on the
    allocator's choice of registers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Asm Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence
  Order Fuse FrameSlots Amd64AllocatedDefs Amd64AllocatedFrame Amd64EmitBudget Amd64WordSelection Amd64EmitPools Amd64EmitFrame Amd64EmitEdges Amd64AllocatedState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## What fusion can introduce

    A block in this fragment contains only checks and
    accesses and span tests after fusion. It cannot reserve a local
    object or a setjmp buffer. Its results are ordinary
    words, so they occur in the list of values that
    fusion preserves. *)

Definition word_result f fi :=
  (exists p root addr cs, fused_rule f p root addr cs fi) /\
  Forall (fun d => proof_class (snd d) = false) (finst_defs fi).

Definition word_frame_block f b := fb_phis b = [] /\ Forall (word_result f) (fb_insts b).

Lemma word_result_list f p root addr cs ins out :
  word_rules f p root addr cs ins out -> Forall (word_result f) ins.
Proof.
  revert cs. induction ins as [|fi ins IH]; intros cs Rules; [constructor|].
  destruct Rules as [Rule Tail]. constructor; [|exact (IH _ Tail)].
  split; [now exists p,root,addr,cs|].
  destruct Rule as [fi Rule|]; [|repeat constructor].
  destruct Rule as [side n r al a Size Zero [Touch|Data] Prior|a Data Range|d lo hi Def].
  4: repeat constructor.
  1: { subst. constructor. }
  all: destruct Data as [d k t off Int _ _|w v off Int _ _];
    try solve [repeat constructor].
  all: destruct (integer_class _ _ Int) as [->| ->]; repeat constructor.
Qed.

Lemma word_frame_blocks md f p bs :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  Forall (word_frame_block f) bs.
Proof.
  intros Valid Fn Sub. unfold fused_blocks. fold (single_table f).
  generalize (incl_refl (fn_blocks f)).
  generalize (fn_blocks f) at 1 3.
  intros original. revert bs. induction original as [|b tail IH]; intros bs All Done.
  - injection Done as <-. constructor.
  - cbn [map all_some prepared_block b_insts] in Done.
    destruct (fused_insts _ _ _ _) as [ins|] eqn:Block; [|discriminate].
    destruct (all_some _ _) as [rest|] eqn:Next; [|discriminate]. injection Done as <-.
    constructor.
    + pose proof (All _ (or_introl eq_refl)) as Here.
      destruct (fused_word_rules _ _ _ _ _ RCX RDX Valid Fn Sub Here Block)
        as (out & _ & Rules).
      pose proof (proj2 (proj2 Sub)) as Blocks.
      apply Forall_forall with (x := b) in Blocks; [|exact Here].
      split; [exact (proj1 Blocks)|]. exact (word_result_list _ _ _ _ _ _ _ Rules).
    + apply IH; [|reflexivity]. intros x X. apply All. now right.
Qed.


Lemma frame_blocks_empty {A} f (collect : finst -> list A) (bs : list fblock) :
  (forall p root addr cs fi, fused_rule f p root addr cs fi -> collect fi = []) ->
  Forall (word_frame_block f) bs ->
  flat_map (fun b => flat_map collect (fb_insts b)) bs = [].
Proof.
  intros Empty Blocks. induction Blocks as [|b tail [_ Small] More IH]; [reflexivity|].
  cbn [flat_map]. rewrite IH, app_nil_r.
  induction Small as [|fi ins Result Rest Next]; [reflexivity|].
  cbn [flat_map]. rewrite Next, app_nil_r.
  destruct Result as [(p & root & addr & cs & Rule) _]. exact (Empty _ _ _ _ _ Rule).
Qed.

Lemma no_sites f bs : Forall (word_frame_block f) bs -> setjmp_sites bs = [].
Proof.
  unfold setjmp_sites. apply frame_blocks_empty. intros p root addr cs fi Rule.
  destruct Rule as [fi Rule|]; [now destruct Rule|reflexivity].
Qed.

Lemma no_shadows f bs :
  Forall (word_frame_block f) bs -> flat_map (fun b => map phi_dest (fb_phis b)) bs = [].
Proof.
  intro Blocks. induction Blocks as [|b bs [Empty _] More IH]; [reflexivity|].
  cbn [flat_map]. now rewrite Empty, IH.
Qed.

Lemma frame_values f p ps bs :
  word_parameters p ps -> Forall (word_frame_block f) bs ->
  values_of (frame_temps ps bs) = frame_temps ps bs.
Proof.
  intros Params Blocks. unfold values_of. apply forallb_filter_id.
  rewrite forallb_forall, <- Forall_forall.
  unfold frame_temps. rewrite Forall_app. split.
  - destruct Params as (tail & -> & Args & _).
    constructor; [reflexivity|]. induction Args as [|[k x] tail Kind _ IH]; [constructor|].
    constructor; [|exact IH]. destruct Kind as [Kind|Kind]; cbn [fst] in Kind; now subst k.
  - induction Blocks as [|b tail [Empty Results] Rest IH]; [constructor|].
    cbn [flat_map]. rewrite Empty. cbn [map app]. apply Forall_app. split; [|exact IH].
    induction Results as [|fi ins Value More Next]; [constructor|].
    cbn [flat_map]. apply Forall_app. split; [|exact Next].
    assert (Ordinary : Forall (fun d => proof_class (snd d) = false) (finst_defs fi)).
    { exact (proj2 Value). }
    rewrite Forall_forall in *. intros d Here. now rewrite (Ordinary d Here).
Qed.

Definition source_values f :=
  values_of (original_temps (fn_params f) (fn_blocks f)).

Lemma preserved_count f p bs :
  supported_function p f -> Forall (word_frame_block f) bs ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  Zlength (sort temp_compare (frame_temps (fn_params f) bs)) <= Zlength (source_values f).
Proof.
  intros Sub Blocks Fused.
  unfold source_values.
  rewrite (fused_results_preserved _ _ _ _ Fused), (frame_values _ _ _ _ (proj1 Sub) Blocks).
  rewrite !Zlength_correct. apply Nat2Z.inj_le. apply sort_limit.
Qed.


(** ## The source bound

    The budget includes a plain slot and a possible root
    for each value. We add the two fixed words for the
    thread and auxiliary data, the saved registers, the
    frame header and the maximum rounding allowance. *)

Definition word_budget f := 24 * Zlength (source_values f) + 103.

Definition fits_budget f := word_budget f <= 2147483647.

Lemma frame_allowance f p bs fr payload count :
  supported_function p f ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  Forall (word_frame_block f) bs ->
  frame_of (setjmp_sites bs) (body_params f) bs Registers = Some (fr,payload,count) ->
  Forall ordinary_key (fr_plain fr) /\ frame_cost fr <= word_budget f.
Proof.
  intros Sub Fused Blocks.
  rewrite (no_sites _ _ Blocks), (proj2 (proj2 (supported_convention _ _ Sub))).
  unfold frame_of. rewrite (no_shadows _ _ Blocks). fold (frame_temps (fn_params f) bs).
  destruct (temp_storage [] _ _ _) as [[[keys roots] aliases]|] eqn:Storage; [|discriminate].
  pose proof (storage_limit _ _ _ _ _ _ Storage) as [Keys [Plain Lower]].
  intro Done. injection Done as <- _ _.
  match goal with
  | |- context[flat_map (fun b => flat_map ?collect (fb_insts b)) bs] =>
      assert (Empty : forall x root addr cs fi, fused_rule f x root addr cs fi -> collect fi = [])
        by (intros x root addr cs fi Rule; destruct Rule as [fi Rule|]; [now destruct Rule|reflexivity]);
      rewrite (frame_blocks_empty f collect bs Empty Blocks)
  end.
  - cbn [fr_plain fr_roots map app sort msort merge_runs fold_left dedup flat_map].
    split.
    + apply Forall_app. split; [exact Keys|]. repeat constructor.
    + unfold frame_cost, word_budget. cbn [fr_plain fr_roots].
      rewrite app_nil_r, size_append.
      change (Zlength [KThread; KAux]) with 2.
      pose proof (preserved_count _ _ _ Sub Blocks Fused). lia.
Qed.

Lemma lowered_allowance md f p sy pl :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl ->
  Forall ordinary_key (fr_plain (pl_frame (entry_plan f pl))) /\
  frame_cost (pl_frame (entry_plan f pl)) <= word_budget f.
Proof.
  intros Valid Fn Sub. unfold lower_function.
  destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _) as [sig|]; [|discriminate].
  rewrite (word_protocol _ _ Sub). cbn.
  destruct (frame_of _ _ bs _) as [[[fr payload] count]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _) as [blocks|]; [|discriminate].
  destruct (public_object _) as [obj|]; [|discriminate].
  intro Done. injection Done as <-.
  pose proof (word_frame_blocks _ _ _ _ Valid Fn Sub Fused) as Blocks.
  pose proof (frame_allowance _ _ _ _ _ _ Sub Fused Blocks Frame) as Limit.
  unfold entry_plan, share_param_lowers. destruct (shared_flights f); exact Limit.
Qed.

Theorem word_frame_limit md f p sy pl names cm rm framed :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl -> fits_budget f ->
  short_frame (assigned_context sy f pl names cm rm framed).
Proof.
  intros Valid Fn Sub Lower Fits.
  destruct (lowered_allowance _ _ _ _ _ Valid Fn Sub Lower) as [Ordinary Bound].
  exact (Z.le_trans _ _ _ (layout_budget _ names cm rm Ordinary)
    (Z.le_trans _ _ _ Bound Fits)).
Qed.

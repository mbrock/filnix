(** A raw call survives lowering even when the compiler fuses it with
    the preceding check. We locate the dispatch in the resulting plan
    so the image checker can rule out that source instruction. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Survives Amd64Lowering Amd64ProofPrefix Amd64ReusedPlan SelectDriver.
From Backend Require Fuse SelectScope.
Import ListNotations.
Lemma pair single pr i r n args tail fi :
  Fuse.fused_step single pr i (RawCall r (Tmp n) args :: tail) = Some (fi,true) ->
  exists p, fi = FCall r p args.
Proof.
  unfold Fuse.fused_step. intro E.
  match type of E with (match ?found with _ => _ end) = _ => destruct found as [[[q off] p]|] end.
  - destruct (_ && _) in E; [|discriminate]. destruct (Fuse.proven_access _ _ _ _) in E; discriminate.
  - unfold Fuse.fused_inst in E. cbn [Fuse.proven_access] in E.
    repeat match type of E with
    | (match ?v with _ => _ end) = _ => destruct v
    | (if ?v then _ else _) = _ => destruct v
    end; try discriminate; injection E as <-; eauto.
Qed.
Lemma fused single xs pr acc code r n args : Fuse.fused_insts single xs pr acc = Some code ->
  In (RawCall r (Tmp n) args) xs -> exists p, In (FCall r p args) code.
Proof.
  revert xs pr acc. fix IH 1. intros [|i rest] pr acc Run Member; [contradiction|].
  rewrite fused_cons in Run. destruct (Fuse.fused_step _ _ _ _) as [[head take]|] eqn:Step; [|discriminate].
  destruct Member as [->|Member]; [discriminate Step|].
  destruct take; [|exact (IH rest _ _ Run Member)].
  destruct rest as [|j tail]; [contradiction|]. destruct Member as [->|Member]; [|exact (IH tail _ _ Run Member)].
  destruct (pair _ _ _ _ _ _ _ _ Step) as [p ->]. exists p. eapply fused_member; [exact Run|now left].
Qed.
Definition dispatch p sig rt ws ch size cells need out := PAbi [AOrigin; AReserveResult rt;
  ADispatch p sig rt ws ch size cells need out; AReleaseResult rt].
Lemma lowered sy f pl b r n args : lower_function sy f = Some pl -> In b (fn_blocks f) ->
  In (RawCall r (Tmp n) args) (b_insts b) -> exists pb p sig rt ch size cells need out,
  call_signature r args = Some sig /\ In pb (pl_blocks pl) /\ In (dispatch p sig rt (fast_args args) ch size cells need out) (pb_insts pb).
Proof.
  unfold lower_function. intros Done Block Raw.
  destruct (Fuse.fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _) as [sig|]; [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [fr|]; [|discriminate].
  destruct (all_some _ _) as [blocks|] eqn:Lower; [|discriminate].
  destruct (public_object _) as [obj|]; [|discriminate]. injection Done as <-.
  unfold Fuse.fused_blocks in Fused.
  destruct (all_some_in _ _ _ (Fuse.prepared_block b) Fused (in_map _ _ _ Block)) as [fb [Step Here]].
  cbn [Fuse.prepared_block b_insts] in Step.
  destruct (Fuse.fused_insts _ _ _ _) as [code|] eqn:Emit in Step; [|discriminate]. injection Step as <-.
  destruct (all_some_in _ _ _ _ Lower Here) as [pb [Body InPlan]].
  unfold lower_block in Body. cbn [Fuse.fb_insts] in Body.
  destruct (all_some _ _) as [ins|] eqn:Acts in Body; [|discriminate]. injection Body as <-.
  assert (Prep : In (RawCall r (Tmp n) args) (Fuse.prepared_insts (b_insts b))).
  { apply in_flat_map. exists (RawCall r (Tmp n) args). split; [exact Raw|now left]. }
  destruct (fused _ _ _ _ _ _ _ _ Emit Prep) as [p Use].
  destruct (all_some_in _ _ _ _ Acts Use) as [pi [Result At]]. cbn [lower_inst] in Result.
  destruct (call_signature _ _) eqn:Sig; [|discriminate]. destruct (fast_result _); [|discriminate]. injection Result as <-.
  do 9 eexists. split; [reflexivity|]. split; [exact InPlan|exact At].
Qed.

(** An [[alloc|allocation]] calls a helper even when the size is a
    literal. Both helpers make the compiler link the caller's frame,
    so the collector can find the roots while the helper runs. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs
  Amd64StaticUsesLines Amd64Survives Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Located LocatedAllocation SelectDriver SelectSpill SelectFlightInputs SelectAllocForm
  SelectFamilies Amd64Frame.
From Backend Require LocatedBindings SelectOrigin SelectObligations SelectCopyItems
  SelectGetterItems SelectJumpInput SelectAddressItems SelectExtendItems SelectPollLayout Amd64EmitFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition allocation idx d al v := EPlain idx (PInst (FPlain (Let d P (Alloc al) [v]))).

Lemma reaches rc bs eb idx d al v : In eb bs -> In (allocation idx d al v) (eb_insts eb) ->
  lines_reach_safepoint (reblocks_lines_acc rc bs []) = true.
Proof.
  intros B I. destruct (emitted_instruction rc _ [] _ _ B I) as (pre & post & ->).
  unfold lines_reach_safepoint. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
  cbn [allocation reinst_lines rpinst_lines rlet_lines EmitOps.x87_op EmitOps.float_compute].
  rewrite !existsb_app. destruct (al >=? sixteen); repeat rewrite orb_true_r; reflexivity.
Qed.

Lemma linked sy f pl rc eb idx d al v : allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> In (allocation idx d al v) (eb_insts eb) -> rc_framed rc = true.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. intros C B I. injection C as <-.
  exact (reaches _ _ _ _ _ _ _ B I).
Qed.

Lemma complete md x eb idx d k al args :
  valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) ->
  allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Let d k (Alloc al) args)))) (eb_insts eb) ->
  frame_encodable (rc_cx (context x)) ->
  exists v p, k = P /\ args = [v] /\ (al <=? 4096) = true /\ arg_ok x (FValue v) = true /\
    call_result_ok x d = true /\ locate (context x) v = Some p.
Proof.
  intros V M Low C B I Fits.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k (Alloc al) args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Kind : k = P).
  { destruct k; try reflexivity; cbn [valid_inst] in U; repeat rewrite andb_true_iff in U;
      destruct U as [[[_ Bad] _] _]; discriminate. }
  subst k. cbn [valid_inst op_arg_classes] in U. unfold valid_op,alloc_align in U. repeat rewrite andb_true_iff in U.
  destruct U as [[[[[_ Bound] _] _] _] [Len Uses]]. destruct args as [|v [|]]; try discriminate.
  apply andb_true_iff in Uses as [Use _]. cbn [fst snd] in Use.
  assert (Def : In (d,P) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d P (Alloc al) [v]). split; [exact Src|now left]. }
  assert (Result : call_result_ok x d = true).
  { unfold call_result_ok. rewrite (SelectGetterItems.result md x eb _ d V M Low C B I (or_introl eq_refl) Def).
    apply (SelectPollLayout.structural _ _ _ _ _ V M Low C). split.
    - exact (linked _ _ _ _ _ _ _ _ _ C B I).
    - pose proof (Amd64EmitFrame.base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V M Low C)).
      unfold frame_encodable in Fits. lia. }
  destruct v as [n|z|g]; [|exists (Const z),(Literal z); now repeat split|discriminate].
  unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  assert (Long : h = L) by (destruct h; discriminate || reflexivity). subst h.
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Size). apply name_eqb_true in Name. subst q.
  pose proof (SelectCopyItems.material _ _ _ _ _ _ n L Low B I (or_introl eq_refl)
    (LocatedBindings.inventory_in _ _ Size) eq_refl) as Live.
  pose proof (proj1 (SelectJumpInput.home md _ x V M Low C _ _ Size eq_refl Live)) as Word.
  destruct (SelectAddressItems.home _ _ _ Word) as (Kept & Temp & _).
  destruct (SelectExtendItems.location _ _ _ Word) as [_ [p Input]].
  exists (Tmp n),p. repeat split; try assumption. apply andb_true_iff. now split.
Qed.

Theorem enumerated borrowed enabled md os x n eb off idx d k al args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k (Alloc al) args)))) ->
  frame_encodable (rc_cx (context x)) -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Fits.
  assert (Covered : fam_alloc x = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d k (Alloc al) args)))))).
    destruct (complete md x eb idx d k al args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Inst) Fits) as (v & p & Kind & Args & Bound & Arg & Result & Input).
    subst k args. unfold fam_alloc. cbn [x action]. now rewrite Bound,Arg,Result,Input. }
  unfold family_with. rewrite Covered. repeat rewrite orb_true_r. reflexivity.
Qed.

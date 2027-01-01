(** An integer extension reads the low bits of a word or a long.
    The register rule handles two registers. The widening rule covers
    the same operation for literals and for spilled [[temporary|temporaries]]. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Emit EmitOps Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Located LocatedAllocation SelectDriver SelectLet SelectCompare SelectSpill
  SelectExtend SelectWiden SelectFamilies.
From Backend Require LocatedBindings SelectOrigin SelectJumpInput SelectCopyItems SelectObligations.
Import ListNotations.

Lemma location x k n : word_input x k (Tmp n) = true ->
  has_location (context x) n = true /\ exists p, locate (context x) (Tmp n) = Some p.
Proof.
  unfold word_input,register_input,spilled,has_location,locate.
  destruct (pm_home _ _) as [r|off|] eqn:H; [| |discriminate].
  - rewrite (reg_at _ _ _ H). intro. split; [reflexivity|now exists (FromReg r)].
  - destruct (spill_at _ _ _ H) as [R S]. rewrite R,S. intro. split; [reflexivity|now exists (FromSlot off)].
Qed.

(** Validation fixes both the number of operands and the legal result
    widths. In particular, a word extension always produces a long. *)
Lemma complete md sy x eb idx d k t args :
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) -> In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Let d k (Ext t) args)))) (eb_insts eb) ->
  extend_ok (context x) d k (Ext t) args = true \/ widen_ok (context x) d k (Ext t) args = true.
Proof.
  intros V M Low C B I.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k (Ext t) args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Checked : op_result_ok (Ext t) k = true /\
    (Nat.eqb 1 (length args) && forallb (fun ca => valid_use (temp_defs (fn x)) (fst ca) (snd ca)) (combine [W] args)) = true).
  { destruct k; cbn [valid_inst op_arg_classes] in U;
      apply andb_true_iff in U as [A B0]; repeat rewrite andb_true_iff in A; exact (conj (proj2 (proj1 A)) B0). }
  destruct Checked as [Kind Use]. apply andb_true_iff in Use as [Len Use].
  destruct args as [|v [|w vs]]; try discriminate. apply andb_true_iff in Use as [Use _].
  assert (Result : In (d,k) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d k (Ext t) [v]). split; [exact Src|now left]. }
  assert (Live : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact I|now left]. }
  assert (Width : (k = W \/ k = L) /\ exists form, ext_op t k = Some form).
  { destruct t,k; try discriminate; split; auto; eexists; reflexivity. }
  destruct Width as [Width (form & Form)].
  assert (Ord : proof_class k = false) by (destruct Width as [->| ->]; reflexivity).
  pose proof (proj1 (location _ _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Result Ord Live)))) as Output.
  assert (Input : exists p, locate (context x) v = Some p).
  { cbn [fst snd] in Use. destruct v as [n|z|g]; [|now exists (Literal z)|discriminate].
    unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
    assert (Class : proof_class h = false) by (destruct h; discriminate || reflexivity).
    pose proof (SelectCopyItems.material _ _ _ _ _ _ n h Low B I (or_introl eq_refl)
      (LocatedBindings.inventory_in _ _ Def) Class) as Kept.
    exact (proj2 (location _ _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Kept)))). }
  destruct Input as [p Input].
  destruct (extend_ok _ _ _ _ _) eqn:Reg; [now left|]. right.
  destruct Width as [->| ->]; unfold widen_ok; now rewrite Form,Input,Output,Reg.
Qed.

Theorem enumerated borrowed enabled md os x n eb off idx d k t args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k (Ext t) args)))) ->
  family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act.
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d k (Ext t) args)))))).
  destruct (complete md _ x eb idx d k t args V (nth_error_In _ _ At) Low C
    (nth_error_In _ _ Block) (nth_error_In _ _ Op)) as [Reg|Spill].
  - change (fam_extend x = true) in Reg. unfold family_with. rewrite Reg. repeat rewrite orb_true_r. reflexivity.
  - change (fam_widen x = true) in Spill. unfold family_with. rewrite Spill. repeat rewrite orb_true_r. reflexivity.
Qed.

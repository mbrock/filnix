(** Converting a single or double to an unsigned long needs a separate
    path to restore the high bit. The ordinary truncation rule covers
    signed results and unsigned words. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled SelectDriver SelectLet
  SelectCompare SelectSpill SelectTruncate SelectRestore SelectFamilies.
From Backend Require SelectOrigin SelectObligations SelectParityItems.
Import ListNotations.

Lemma complete md sy f pl rc eb idx d out k sg args :
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FPlain (Let d out (FloatToInt k sg) args)))) (eb_insts eb) ->
  (k = Single \/ k = Double) ->
  trunc_ok rc d out (FloatToInt k sg) args = true \/ restore_ok rc d out (FloatToInt k sg) args = true.
Proof.
  intros V M Low C B I Width.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d out (FloatToInt k sg) args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Out : out = W \/ out = L).
  { destruct out; try solve [auto]; cbn [valid_inst] in U;
      repeat rewrite andb_true_iff in U; destruct U as [[[_ Bad] _] _]; discriminate. }
  destruct args as [|v [|w vs]]; try solve [destruct Out as [->| ->]; discriminate].
  assert (Use : valid_use (temp_defs f) k v = true).
  { destruct Out as [->| ->]; cbn [valid_inst op_arg_classes combine forallb fst snd] in U;
      repeat rewrite andb_true_iff in U; tauto. }
  assert (Value : proof_class k = false) by (destruct Width as [->| ->]; reflexivity).
  destruct (SelectParityItems.operand _ _ _ _ _ _ V M Low C Value v Use) as [p Input].
  assert (Def : In (d,out) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d out (FloatToInt k sg) [v]). split; [exact Src|now left]. }
  assert (Data : proof_class out = false) by (destruct Out as [->| ->]; reflexivity).
  destruct (SelectParityItems.home _ _ _ _ _ _ _ V M Low C Def Data) as [Kind Dest].
  destruct Out as [->| ->], sg, Width as [->| ->];
    first [left; unfold trunc_ok,choose_output,temp_is_w; now rewrite Kind,Dest,Input
          |right; unfold restore_ok,temp_is_w; now rewrite Kind,Dest,Input].
Qed.

Theorem enumerated borrowed enabled md os x n eb off idx d out k sg args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d out (FloatToInt k sg) args)))) ->
  (k = Single \/ k = Double) -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Width.
  assert (Covered : fam_truncate x = true \/ fam_restore x = true).
  { unfold fam_truncate,fam_restore,let_family. rewrite Act. cbn iota.
    apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    exact (complete md _ f pl rc eb idx d out k sg args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Inst) Width). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

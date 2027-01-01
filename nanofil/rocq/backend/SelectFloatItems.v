(** Resizing a floating-point value and taking its square root both
    produce a floating-point result. A bit cast can also produce an
    integer, in which case the truncation rule handles the move. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled SelectDriver SelectLet
  SelectCompare SelectSpill SelectFloat SelectTruncate SelectFamilies.
From Backend Require SelectOrigin SelectObligations SelectParityItems SelectEntryStructure LocatedBindings.
Import ListNotations.

Definition ordinary k o := match o,k with
  | ExtF Single,Double | Truncd,Single | Sqrt,(Single|Double)
  | Cast,(W|L|Single|Double) => true
  | _,_ => false end.

Lemma complete md sy f pl rc eb idx d k o args :
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FPlain (Let d k o args)))) (eb_insts eb) -> ordinary k o = true ->
  float_ok rc d k o args = true \/ trunc_ok rc d k o args = true.
Proof.
  intros V M Low C B I Op.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k o args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try exact Eq; injection Eq as <- <- <- <-; discriminate. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Shape : exists h, op_arg_classes o k = Some [h] /\ proof_class h = false /\
    ((k = Single \/ k = Double) \/ ((k = W \/ k = L) /\ o = Cast))).
  { destruct o; try discriminate; try match type of Op with context [ExtF ?t] => destruct t end;
      destruct k; try discriminate; eexists; (split; [reflexivity|split; [reflexivity|auto 6]]). }
  destruct Shape as (h & Classes & Value & Result).
  assert (Uses : (Nat.eqb 1 (length args) && forallb (fun ca =>
    valid_use (temp_defs f) (fst ca) (snd ca)) (combine [h] args)) = true).
  { destruct Result as [[->| ->]|[[->| ->] _]]; cbn [valid_inst] in U; rewrite Classes in U;
      apply andb_true_iff in U as [_ Uses]; exact Uses. }
  apply andb_true_iff in Uses as [Len Uses]. destruct args as [|v [|]]; try discriminate.
  apply andb_true_iff in Uses as [Use _].
  destruct (SelectParityItems.operand _ _ _ _ _ _ V M Low C Value v Use) as [p Input].
  assert (Def : In (d,k) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d k o [v]). split; [exact Src|now left]. }
  destruct Result as [Width|[Width ->]].
  - left. destruct (SelectEntryStructure.floating _ _ _ _ _ V M Low C d k
      (LocatedBindings.inventory_in _ _ Def) ltac:(tauto)) as [Reg [a Store]].
    destruct o; try discriminate; try match type of Op with context [ExtF ?t] => destruct t end;
      destruct Width as [->| ->]; try discriminate; unfold float_ok,has_location; now rewrite Reg,Input,Store.
  - right. assert (Data : proof_class k = false) by (destruct Width as [->| ->]; reflexivity).
    destruct (SelectParityItems.home _ _ _ _ _ _ _ V M Low C Def Data) as [Kind Dest].
    destruct Width as [->| ->]; unfold trunc_ok,choose_output,temp_is_w; now rewrite Kind,Dest,Input.
Qed.

Theorem enumerated borrowed enabled md os x n eb off idx d k o args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  ordinary k o = true -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Op.
  assert (Covered : fam_float x = true \/ fam_truncate x = true).
  { unfold fam_float,fam_truncate,let_family. rewrite Act. cbn iota.
    apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    exact (complete md _ f pl rc eb idx d k o args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Inst) Op). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

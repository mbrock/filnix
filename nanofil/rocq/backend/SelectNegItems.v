(** Integer negation always ends with a neg instruction. The emitter
    loads the operand first unless the destination register already
    holds it at the required width. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled LocatedAllocation SelectDriver SelectCompare
  SelectSpill SelectALU SelectMemoryALU SelectFamilies.
From Backend Require SelectOrigin SelectJumpInput SelectObligations SelectShiftItems.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The arithmetic checker uses zero as a placeholder for the absent
    right operand. The decoder sees only the destination register. *)
Lemma negate rc half v dst : check_rhs rc half (Calc Opposite) v (Const 0) dst (Literal 0) = true.
Proof.
  destruct half; unfold check_rhs; cbn [integer_immediate]; unfold check_line;
    (destruct (same_lines _ _) as [E|N]; [destruct dst as [[]|]; reflexivity|exfalso; apply N; reflexivity]).
Qed.

Lemma complete md sy x n eb off idx d half args :
  let k := int_class half in let i := Let d k Neg args in
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) -> In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  action x = Instruction n eb off (EPlain idx (PInst (FPlain i))) -> fam_spill x = true.
Proof.
  intros k i V M Low C B I Act.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = i).
  { unfold i in *. unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U. unfold i,k in U.
  destruct args as [|v [|w vs]]; [destruct half; discriminate| |destruct half; discriminate].
  assert (Use : valid_use (temp_defs (fn x)) k v = true).
  { unfold k. destruct half; cbn [int_class valid_inst op_arg_classes combine forallb fst snd] in U;
      repeat rewrite andb_true_iff in U; tauto. }
  assert (Def : In (d,k) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists i. split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists (EPlain idx (PInst (FPlain i))). split; [exact I|now left]. }
  assert (Class : proof_class k = false) by (destruct half; reflexivity).
  destruct (SelectShiftItems.placed x _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Kept))) as (_ & Home & _).
  destruct (SelectShiftItems.operand md sy x V M Low C eb idx i half v B I
    ltac:(intros t E; unfold i; rewrite E; now left) Use) as ([p Read] & _).
  unfold fam_spill,let_family. rewrite Act. unfold i,k.
  assert (Ok : accepts direct (context x) d half (Calc Opposite) v (Const 0) = true).
  { unfold accepts. rewrite Home,Read. apply negate. }
  destruct half; exact Ok.
Qed.

(** Validation gives the operand its class and allocation gives both
    names a home. No bound on the literal or the frame is needed. *)
Theorem enumerated borrowed enabled md os x n eb off idx d k args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k Neg args)))) ->
  (k = W \/ k = L) -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Width. assert (Covered : fam_spill x = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    assert (Kind : exists half, k = int_class half).
    { destruct Width as [->| ->]; [exists true|exists false]; reflexivity. }
    destruct Kind as [half ->].
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d (int_class half) Neg args)))))).
    exact (complete md _ x n eb off idx d half args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Op) eq_refl). }
  unfold family_with. rewrite Covered. repeat rewrite orb_true_r. reflexivity.
Qed.

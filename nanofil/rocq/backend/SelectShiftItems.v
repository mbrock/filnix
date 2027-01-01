(** The processor masks a shift count to five or six bits. A literal
    multiple of the word width therefore leaves the value unchanged.
    The emitter omits the shift, but it may still need to move the
    value to the result's register or stack slot. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs
  Amd64Word Amd64Survives Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering
  Amd64Compiled Located LocatedAllocation SelectDriver SelectCompare SelectSpill
  SelectCount SelectFamilies.
From Backend Require Amd64EmitFrame Amd64WordCompiler LocatedSlots
  LocatedBindings SelectOrigin SelectJumpInput SelectObligations SelectLet
  SelectIdentity SelectCopyItems.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The result class sets the width of the first operand. The count
    always uses a word, even when the result is a long. *)
Lemma shape md defs d k kind args : valid_inst md defs (Let d k (shift_op kind) args) = true ->
  exists half v y, k = int_class half /\ args = [v;y] /\
    valid_use defs (int_class half) v = true /\ valid_use defs W y = true.
Proof.
  intro U. assert (Kind : exists half, k = int_class half).
  { destruct k; [now exists true|now exists false|..]; destruct kind; discriminate. }
  destruct Kind as [half ->]. destruct args as [|v [|y [|w vs]]]; try (destruct kind,half; discriminate).
  exists half,v,y. split; [reflexivity|]. split; [reflexivity|].
  destruct kind,half; cbn [int_class shift_op valid_inst op_arg_classes combine forallb fst snd] in U;
    repeat rewrite andb_true_iff in U; tauto.
Qed.

Section Shift.
Context (md : Syntax.module) (sy : symbols) (x : plan_item).
Let rc := context x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc (fn x)) md.
Hypothesis Low : lower_function sy (fn x) = Some (lowered x).
Hypothesis C : allocated_context sy (fn x) (lowered x) = Some rc.

(** A materialized name has a register or a slot. If the emitter uses
    a register, the placement gives that same register to the name. *)
Lemma placed n k : word_input x k (Tmp n) = true ->
  has_temp x n k = true /\ SelectLet.has_location rc n = true /\
  forall r, nm_find n (rc_reg rc) = Some r -> pm_home (placement_of x) n = HReg r.
Proof.
  unfold word_input,register_input,spilled,SelectLet.has_location.
  destruct (pm_home _ _) as [r|off|] eqn:H; [| |discriminate].
  - pose proof (reg_at _ _ _ H) as R. fold rc in R. rewrite R,orb_false_r. intuition congruence.
  - destruct (spill_at _ _ _ H) as [R S]. fold rc in R,S. rewrite R,S. intuition congruence.
Qed.

(** Reusing a register for a word result saves a move only when
    the source was already a word. We recover its declared class
    from the table the emitter used. *)
Lemma operand eb idx i half v : In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  (forall n, v = Tmp n -> In n (inst_uses i)) -> valid_use (temp_defs (fn x)) (int_class half) v = true ->
  (exists p, locate rc v = Some p) /\
  forall n r, v = Tmp n -> nm_find n (rc_reg rc) = Some r -> (negb half || temp_is_w rc n) = true ->
    pm_home (placement_of x) n = HReg r /\ has_temp x n (int_class half) = true.
Proof.
  intros B I Read Use. destruct v as [n|z|]; [|split; [now eexists|discriminate]|discriminate].
  unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
  assert (Class : proof_class h = false) by (destruct half,h; discriminate || reflexivity).
  pose proof (SelectCopyItems.material _ _ _ _ _ _ n h Low B I (Read n eq_refl)
    (LocatedBindings.inventory_in _ _ Def) Class) as Kept.
  destruct (placed _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Kept))) as (Temp & Has & Reg).
  split.
  - unfold locate. unfold SelectLet.has_location in Has. destruct (nm_find n _); [now eexists|].
    destruct (slot _ _); [now eexists|discriminate].
  - intros m r Eq R Width. injection Eq as <-. split; [now apply Reg|].
    destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
      as (tm & cm & ns & count & rm & Numbers & _ & Pass & Same).
    pose proof (proj1 (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) n h V M Low Numbers Pass Def Class)) as Kind.
    rewrite <- Same in Kind. unfold temp_is_w in Width. rewrite Kind in Width.
    destruct half,h; discriminate || exact Temp.
Qed.

(** Only one case leaves no instruction for the processor. The
    count must mask to zero and the two names must already share a
    register at the same width. *)
Lemma complete n eb off idx d k kind args :
  In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Let d k (shift_op kind) args)))) (eb_insts eb) ->
  action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k (shift_op kind) args)))) ->
  fam_shift x = true \/ fam_silent x = true.
Proof.
  intros B I Act.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k (shift_op kind) args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; exact Eq || (destruct kind; discriminate). }
  subst raw. destruct (shape _ _ _ _ _ _ (validated_inst _ _ _ _ V M Here Src)) as (half & v & y & -> & -> & A & Y).
  set (i := Let d (int_class half) (shift_op kind) [v;y]) in *.
  assert (Def : In (d,int_class half) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists i. split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists (EPlain idx (PInst (FPlain i))). split; [exact I|now left]. }
  assert (Class : proof_class (int_class half) = false) by (destruct half; reflexivity).
  destruct (placed _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Kept))) as (Temp & Home & Dest).
  destruct (operand eb idx i half v B I ltac:(intros t E; unfold i; rewrite E; now left) A) as ([p Left] & Read).
  destruct (operand eb idx i true y B I ltac:(intros t E; unfold i; rewrite E; destruct v; cbn; auto) Y) as ([q Right] & _).
  unfold i in Act. destruct (active_count half y || needs_load rc half v (nm_find d (rc_reg rc))) eqn:Runs.
  - left. unfold fam_shift,let_family. rewrite Act. fold rc. destruct half,kind;
      cbn [int_class shift_op shift_ok chosen_shift class_eqb] in *; now rewrite Home,Left,Right.
  - right. apply orb_false_iff in Runs as [Zero Skip].
    destruct y as [|z|]; try discriminate. apply negb_false_iff in Zero.
    unfold needs_load in Skip. destruct (nm_find d _) as [r|] eqn:R; [|discriminate].
    destruct v as [s| |]; try discriminate. destruct (nm_find s _) as [t|] eqn:T; [|discriminate].
    apply negb_false_iff in Skip. apply andb_true_iff in Skip as [Same Width].
    destruct (Read s t eq_refl T Width) as [Place Declared].
    assert (Share : shared_register x d s = true).
    { unfold shared_register. rewrite (Dest r eq_refl),Place. destruct r,t; discriminate || reflexivity. }
    assert (Empty : emitted x = []).
    { unfold emitted. rewrite Act,shift_lines. fold rc. rewrite R. unfold shift_core,rshift_into,rload_into.
      replace (z mod (if half then 32 else 64)) with (count half z) by (destruct half; reflexivity).
      cbn [target_full]. now rewrite Zero,T,Same,Width. }
    assert (Identity : SelectIdentity.same_input half (shift_op kind) [Tmp s;Const z] = Some s).
    { destruct kind; change ((if count half z =? 0 then Some s else None) = Some s); now rewrite Zero. }
    unfold fam_silent. rewrite Act. destruct half; cbn [int_class] in *; rewrite Identity;
      unfold silent_word; now rewrite Temp,Declared,Share,Empty.
Qed.
End Shift.

(** Validation supplies both widths and allocation supplies every
    home. The caller needs only to identify the shift opcode. *)
Theorem enumerated borrowed enabled md os x n eb off idx d k o args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  chosen_shift o <> None -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Shift.
  destruct (chosen_shift o) as [kind|] eqn:S; [|contradiction].
  assert (o = shift_op kind) as -> by (destruct o; try discriminate; injection S as <-; reflexivity).
  assert (Covered : fam_shift x = true \/ fam_silent x = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d k (shift_op kind) args)))))).
    exact (complete md _ x V (nth_error_In _ _ At) Low C n eb off idx d k kind args
      (nth_error_In _ _ Block) (nth_error_In _ _ Op) eq_refl). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

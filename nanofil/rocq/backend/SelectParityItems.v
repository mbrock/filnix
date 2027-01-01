(** A comparison of two singles or two doubles writes a word. The
    validator checks the condition and both operands. The allocator
    records the result width that the emitter uses to store the word. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Ops Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled SelectDriver SelectLet
  SelectCompare SelectSpill SelectParity SelectFamilies.
From Backend Require Amd64WordCompiler Amd64EmitFrame LocatedSlots SelectOrigin SelectObligations.
Import ListNotations.

(** The allocator gives every value a register or a stack slot. The
    same lookup supplies the class of the result and the locations
    of any temporary operands. *)
Lemma home md sy f pl rc n k : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In (n,k) (temp_defs f) -> proof_class k = false ->
  nm_find n (rc_class rc) = Some k /\ has_location rc n = true.
Proof.
  intros V M Low C Def Data.
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
  pose proof (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) n k V M Low Numbers Pass Def Data) as H.
  cbv zeta in H. rewrite <- Eq in H. destruct H as [Kind Place]. split; [exact Kind|].
  unfold Amd64EmitFrame.usable_home in Place. unfold has_location. destruct (nm_find n (rc_reg rc)); [reflexivity|].
  destruct Place as (off & At & _). now rewrite At.
Qed.

Lemma operand md sy f pl rc k : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  proof_class k = false -> forall v, valid_use (temp_defs f) k v = true -> exists p, locate rc v = Some p.
Proof.
  intros V M Low C Value [n|z|g] Use; [|now eexists|discriminate].
  unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
  assert (Data : proof_class h = false) by (destruct k,h; discriminate || reflexivity).
  pose proof (proj2 (home _ _ _ _ _ _ _ V M Low C Def Data)) as Place.
  unfold has_location in Place. unfold locate. destruct (nm_find n (rc_reg rc)); [now eexists|].
  destruct (slot _ _); [now eexists|discriminate].
Qed.

Lemma complete md sy f pl rc eb idx d out c k args :
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FPlain (Let d out (Cmp c k) args)))) (eb_insts eb) ->
  (k = Single \/ k = Double) -> parity_ok rc d out (Cmp c k) args = true.
Proof.
  intros V M Low C B I Width.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (block & raw & Here & Src & Eq).
  assert (Raw : raw = Let d out (Cmp c k) args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Out : out = W).
  { destruct Width as [->| ->]; destruct out; try reflexivity;
      cbn [valid_inst] in U; repeat rewrite andb_true_iff in U; destruct U as [[[_ Bad] _] _]; discriminate. }
  subst out. cbn [valid_inst valid_op op_arg_classes] in U. repeat rewrite andb_true_iff in U.
  destruct U as [[[Ok _] _] [Arity Uses]].
  assert (Code : exists fc, fcond_of c = Some fc).
  { destruct Width as [->| ->]; destruct c; discriminate || now eexists. }
  destruct Code as [fc Code]. destruct args as [|a [|b [|]]]; try discriminate.
  cbn [combine forallb fst snd] in Uses. rewrite !andb_true_iff in Uses. destruct Uses as [A [Y _]].
  assert (Value : proof_class k = false) by (destruct Width as [->| ->]; reflexivity).
  pose proof (operand _ _ _ _ _ _ V M Low C Value) as Arg.
  assert (Def : In (d,W) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists block. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d W (Cmp c k) [a;b]). split; [exact Src|now left]. }
  destruct (home _ _ _ _ _ _ _ V M Low C Def eq_refl) as [Kind Dest].
  destruct (Arg a A) as [p Left]. destruct (Arg b Y) as [q Right].
  destruct Width as [->| ->]; unfold parity_ok,temp_is_w; now rewrite Code,Left,Right,Kind,Dest.
Qed.

(** The plan identifies an ordinary comparison. Validation rules out
    every condition for which the emitter lacks a floating-point test. *)
Theorem enumerated borrowed enabled md os x n eb off idx d out c k args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d out (Cmp c k) args)))) ->
  (k = Single \/ k = Double) -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Width. assert (Covered : fam_parity x = true).
  { unfold fam_parity,let_family. rewrite Act. cbn iota.
    apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    exact (complete md _ f pl rc eb idx d out c k args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Inst) Width). }
  unfold family_with. rewrite Covered. repeat rewrite orb_true_r. reflexivity.
Qed.

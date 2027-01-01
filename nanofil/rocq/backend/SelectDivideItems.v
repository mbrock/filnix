(** Integer division reads both operands into scratch registers before
    it writes the quotient or remainder. The allocator can therefore
    put the result in either operand's register or stack slot. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Regs Amd64Survives Amd64StaticUsesLines
  Amd64Lowering Amd64Compiled LocatedAllocation SelectDriver SelectCompare
  SelectLet SelectDivide SelectFamilies.
From Backend Require Amd64EmitFusion SelectOrigin SelectJumpInput SelectShiftItems SelectObligations.
Import ListNotations.

(** Only [Div] also divides floating-point numbers. For the other three
    operations the validator already requires a word or a long. *)
Lemma shape md defs d k o args : chosen_division o <> None -> (o = Div -> k = W \/ k = L) ->
  valid_inst md defs (Let d k o args) = true ->
  exists half v y, k = int_class half /\ args = [v;y] /\
    valid_use defs (int_class half) v = true /\ valid_use defs (int_class half) y = true.
Proof.
  intros Op Integer U.
  assert (Width : k = W \/ k = L).
  { destruct o; try contradiction; [now apply Integer| ..]; destruct k; discriminate || auto. }
  assert (Inputs : (Nat.eqb 2 (length args) &&
    forallb (fun ca => valid_use defs (fst ca) (snd ca)) (combine [k;k] args)) = true).
  { destruct o; try contradiction; destruct Width as [->| ->]; exact U. }
  apply andb_true_iff in Inputs as [Arity Uses].
  destruct args as [|v [|y [|w vs]]]; try discriminate.
  cbn [combine forallb fst snd] in Uses. rewrite !andb_true_iff in Uses. destruct Uses as [A [Y _]].
  destruct Width as [->| ->]; [exists true,v,y|exists false,v,y]; repeat split; assumption.
Qed.

(** The result needs a writable home. Each input can also be a literal,
    in which case the emitter needs no slot for it. *)
Lemma complete md sy x n eb off idx d k o args :
  let i := Let d k o args in let op := EPlain idx (PInst (FPlain i)) in
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) -> In op (eb_insts eb) -> action x = Instruction n eb off op ->
  chosen_division o <> None -> (o = Div -> k = W \/ k = L) -> fam_divide x = true.
Proof.
  intros i op V M Low C B I Act Divides Integer.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = i).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; exact Eq || (unfold i in Eq; injection Eq as _ _ <- _; contradiction). }
  subst raw. destruct (shape _ _ _ _ _ _ Divides Integer (validated_inst _ _ _ _ V M Here Src))
    as (half & v & y & -> & -> & A & Y).
  assert (Def : In (d,int_class half) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists i. split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists op. split; [exact I|now left]. }
  assert (Class : proof_class (int_class half) = false) by (destruct half; reflexivity).
  destruct (SelectShiftItems.placed x _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Kept)))
    as (_ & Home & _).
  pose proof (SelectShiftItems.operand md sy x V M Low C eb idx i half) as Read.
  destruct (Read v B I ltac:(intros t E; apply Amd64EmitFusion.value_names; now left) A) as ([p Left] & _).
  destruct (Read y B I ltac:(intros t E; apply Amd64EmitFusion.value_names; right; now left) Y) as ([q Right] & _).
  unfold fam_divide,let_family. rewrite Act. unfold op,i. destruct (chosen_division o) eqn:Kind; [|contradiction].
  destruct half; cbn [int_class divide_ok]; now rewrite Kind,Home,Left,Right.
Qed.

(** Every ordinary integer division in the emitted plan passes the
    selection check, regardless of the divisor's value. *)
Theorem enumerated borrowed enabled md os x n eb off idx d k o args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  chosen_division o <> None -> (o = Div -> k = W \/ k = L) -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Divides Integer.
  assert (Covered : fam_divide x = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))))).
    exact (complete md _ x n eb off idx d k o args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Op) eq_refl Divides Integer). }
  unfold family_with. rewrite Covered. repeat rewrite orb_true_r. reflexivity.
Qed.

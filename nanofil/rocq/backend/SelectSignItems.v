(** Copies, negations and binary arithmetic on singles and doubles
    write their results to stack slots. The register validator reserves
    general registers for integers and pointers, so a floating-point
    input is either a literal or another value with a slot. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled LocatedAllocation
  SelectDriver SelectLet SelectCompare SelectSpill SelectSign SelectBinaryFloat SelectFamilies.
From Backend Require LocatedBindings SelectOrigin SelectObligations SelectEntryStructure.
Import ListNotations.

Lemma complete md sy x eb idx d k o args :
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) -> In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Let d k o args)))) (eb_insts eb) ->
  (k = Single \/ k = Double) -> ((o = Copy \/ o = Neg) \/ (o = Add \/ o = Sub \/ o = Mul \/ o = Div)) ->
  sign_ok (context x) d k o args = true \/ binary_ok (context x) d k o args = true.
Proof.
  intros V M Low C B I Width Op.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k o args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try exact Eq; destruct Width as [->| ->]; discriminate. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Slot : forall n, In (n,k) (temp_defs (fn x)) ->
    nm_find n (rc_reg (context x)) = None /\ exists p, slot (rc_cx (context x)) (KTmp n) = Some p).
  { intros n Def. exact (SelectEntryStructure.floating _ _ _ _ _ V M Low C n k
      (LocatedBindings.inventory_in _ _ Def) ltac:(tauto)). }
  assert (Dest : In (d,k) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d k o args). split; [exact Src|now left]. }
  destruct (Slot d Dest) as [Reg [p Store]].
  assert (Input : forall v, valid_use (temp_defs (fn x)) k v = true -> exists s, locate (context x) v = Some s).
  { intros [n|z|g] Use; [|now exists (Literal z)|discriminate].
    unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    assert (Same : h = k) by (destruct Width as [->| ->]; destruct h; discriminate || reflexivity).
    subst h. destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
    destruct (Slot n Def) as [R [a Load]]. unfold locate. rewrite R,Load. now exists (FromSlot a). }
  destruct Op as [Unary|Binary].
  - left. destruct args as [|v [|w vs]]; try solve [destruct Width as [->| ->], Unary as [->| ->]; discriminate].
    destruct (Input v) as [s Load].
    { destruct Width as [->| ->], Unary as [->| ->];
        cbn [valid_inst op_arg_classes combine forallb fst snd] in U;
        repeat rewrite andb_true_iff in U; tauto. }
    destruct Width as [->| ->], Unary as [->| ->]; unfold sign_ok,has_location; now rewrite Reg,Load,Store.
  - right. assert (Classes : op_arg_classes o k = Some [k;k]).
    { destruct Width as [->| ->], Binary as [->|[->|[->| ->]]]; reflexivity. }
    assert (Uses : (Nat.eqb 2 (length args) && forallb (fun ca =>
      valid_use (temp_defs (fn x)) (fst ca) (snd ca)) (combine [k;k] args)) = true).
    { destruct Width as [->| ->]; cbn [valid_inst] in U; rewrite Classes in U;
        apply andb_true_iff in U as [_ Uses]; exact Uses. }
    apply andb_true_iff in Uses as [Len Uses]. destruct args as [|v [|w [|]]]; try discriminate.
    cbn [combine forallb fst snd] in Uses. rewrite !andb_true_iff in Uses. destruct Uses as [V1 [V2 _]].
    destruct (Input v V1) as [s Left]. destruct (Input w V2) as [t Right].
    destruct Width as [->| ->], Binary as [->|[->|[->| ->]]];
      unfold binary_ok,has_location,choose_binary; now rewrite Reg,Left,Right,Store.
Qed.

Theorem enumerated borrowed enabled md os x n eb off idx d k o args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  (k = Single \/ k = Double) -> ((o = Copy \/ o = Neg) \/ (o = Add \/ o = Sub \/ o = Mul \/ o = Div)) ->
  family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Width Op.
  assert (Covered : fam_sign x = true \/ fam_binary_float x = true).
  { unfold fam_sign,fam_binary_float,let_family. rewrite Act. cbn iota.
    apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))))).
    exact (complete md _ x eb idx d k o args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Inst) Width Op). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

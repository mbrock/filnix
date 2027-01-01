(** A live [[span_test]] returns a word, but neither the pointer nor
    the result has to occupy a register. We separate what allocation
    guarantees from the two register tests in the current rule. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation SelectDriver
  SelectLet SelectCompare SelectLoadForm SelectSpill SelectFamilies SelectSpan.
From Backend Require SelectOrigin SelectParityItems SelectCopyItems SelectJumpInput
  SelectPointerCopyItems SelectObligations LocatedSharedCaps LocatedBindings.
Import ListNotations.

Definition registers rc d args := match args with
  | [Tmp p] => match nm_find p (rc_reg rc),nm_find d (rc_reg rc) with
    | Some _,Some _ => true | _,_ => false end
  | _ => false end.

(** A literal has no [[lower]] slot. A temporary has both a payload
    home and a lower slot, even when the payload is on the stack. *)
Definition homes x d k args := let rc := context x in
  k = W /\ nm_find d (rc_class rc) = Some W /\ has_location rc d = true /\
  match args with
  | [Const _] => True
  | [Tmp p] => temp x p P = true /\ kept x p = true /\ has_location rc p = true /\
      exists off, slot (rc_cx rc) (KLower (KTmp p)) = Some off
  | _ => False end.

Lemma complete md x eb idx d k low high args : let sy := module_symbols md in
  valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) -> allocated_context sy (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Let d k (SpanTest low high) args)))) (eb_insts eb) -> homes x d k args.
Proof.
  intros sy V M Low C B I.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (block & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k (SpanTest low high) args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Out : k = W).
  { destruct k; try reflexivity; cbn [valid_inst] in U; repeat rewrite andb_true_iff in U;
      destruct U as [[[_ Bad] _] _]; discriminate. }
  subst k. cbn [valid_inst op_arg_classes] in U. rewrite !andb_true_iff in U.
  destruct U as [_ [Arity Uses]]. destruct args as [|a [|b rest]]; try discriminate.
  assert (Def : In (d,W) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists block. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d W (SpanTest low high) [a]). split; [exact Src|now left]. }
  destruct (SelectParityItems.home _ _ _ _ _ _ _ V M Low C Def eq_refl) as [Kind Dest].
  split; [reflexivity|]. split; [exact Kind|]. split; [exact Dest|].
  cbn [combine forallb fst snd] in Uses. apply andb_true_iff in Uses as [Use _].
  destruct a as [p|z|g]; [|constructor|discriminate].
  unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & InT). apply name_eqb_true in Name. subst q.
  assert (Class : h = P) by (destruct h; discriminate || reflexivity). subst h.
  pose proof (LocatedBindings.inventory_in _ _ InT) as Inv.
  pose proof (SelectCopyItems.material _ _ _ _ _ _ p P Low B I (or_introl eq_refl) Inv eq_refl) as Mat.
  destruct (SelectJumpInput.home md sy x V M Low C _ _ InT eq_refl Mat) as [Word Root].
  specialize (Root eq_refl). unfold root_slot in Root. destruct (pm_lower _ _) as [|off|] eqn:H; try discriminate.
  destruct (SelectPointerCopyItems.payload md x V M Low C _ _ _ _ Inv H Word) as (K & T & _).
  split; [exact T|]. split; [exact K|]. split.
  - exact (proj2 (SelectParityItems.home _ _ _ _ _ _ _ V M Low C InT eq_refl)).
  - exists off. exact (proj2 (LocatedSharedCaps.lower_slot_home _ _ _ _ _ H)).
Qed.

Theorem enumerated md os x n eb pos idx d k low high args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb pos (EPlain idx (PInst (FPlain (Let d k (SpanTest low high) args)))) ->
  homes x d k args /\ fam_span x = registers (context x) d args.
Proof.
  intros V Built Member Act. assert (Facts : homes x d k args).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(off & op & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (item := Item i f pl rc (Instruction n eb pos (EPlain idx (PInst (FPlain (Let d k (SpanTest low high) args)))))).
    exact (complete md item eb idx d k low high args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Inst)). }
  split; [exact Facts|]. destruct Facts as (-> & _ & _ & Input).
  unfold fam_span,let_family. rewrite Act. destruct args as [|[p| |] [|]]; try contradiction; try reflexivity.
  destruct Input as (T & K & _ & off & S). cbn [span_ok registers]. rewrite T,K,S.
  now destruct (nm_find p (rc_reg (context x))), (nm_find d (rc_reg (context x))).
Qed.

Theorem selected borrowed enabled md os x n eb pos idx d k low high args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb pos (EPlain idx (PInst (FPlain (Let d k (SpanTest low high) args)))) ->
  registers (context x) d args = true -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Here Act Regs. unfold family_with.
  rewrite (proj2 (enumerated _ _ _ _ _ _ _ _ _ _ _ _ V Built Here Act)),Regs. repeat rewrite orb_true_r. reflexivity.
Qed.

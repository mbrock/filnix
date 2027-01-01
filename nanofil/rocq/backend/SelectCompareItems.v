(** A comparison inside a block saves its result instead of branching
    on the flags. The direct form needs registers for the left operand
    and the result. The general form also handles literals and spills. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout EmitOps Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled LocatedAllocation SelectDriver
  SelectCompare SelectSpill SelectLet SelectPredicate SelectFamilies.
From Backend Require SelectOrigin SelectObligations SelectPairChecks SelectPair
  SelectJumpInput SelectCopyItems LocatedBindings Amd64EmitFusion.
Import ListNotations.

(** The fused comparison proof relates each physical home to the
    allocator's lookup. Here we only need the lookup to succeed. *)
Lemma home x n h : word_input x h (Tmp n) = true -> has_location (context x) n = true.
Proof.
  intro Word. pose proof (proj1 (SelectPairChecks.physical _ _ _ Word)) as H.
  unfold SelectPair.physical,locate in H. unfold has_location.
  destruct (nm_find _ _); [reflexivity|]. destruct (slot _ _); [reflexivity|discriminate].
Qed.

Lemma complete md sy x n eb off idx d out c k args :
  let i := Let d out (Cmp c k) args in let op := EPlain idx (PInst (FPlain i)) in
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) -> In op (eb_insts eb) -> action x = Instruction n eb off op ->
  (k = W \/ k = L) -> fam_compare x = true \/ fam_predicate x = true.
Proof.
  intros i op V M Low C B I Act Width.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = i).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw.
  pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Out : out = W \/ out = L).
  { unfold i in U. destruct Width as [->| ->]; destruct out; try solve [auto];
      cbn [valid_inst] in U; repeat rewrite andb_true_iff in U; destruct U as [[[_ Bad] _] _]; discriminate. }
  assert (D : In (d,out) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists i. split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists op. split; [exact I|now left]. }
  assert (Data : proof_class out = false) by (destruct Out as [->| ->]; reflexivity).
  pose proof (home _ _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ D Data Kept))) as Dest.
  assert (Arg : forall v, In v args -> valid_use (temp_defs (fn x)) k v = true -> exists p, locate (context x) v = Some p).
  { intros [r|z|g] Read Use; [|now eexists|discriminate].
    unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
    assert (Class : proof_class h = false) by (destruct Width as [->| ->]; destruct h; discriminate || reflexivity).
    assert (Used : In r (inst_uses i)) by (apply Amd64EmitFusion.value_names; exact Read).
    pose proof (SelectCopyItems.material _ _ _ _ _ _ _ _ Low B I Used (LocatedBindings.inventory_in _ _ Def) Class) as Live.
    pose proof (home _ _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Live))) as Place.
    unfold has_location in Place. unfold locate. destruct (nm_find _ _); [now eexists|].
    destruct (slot _ _); [now eexists|discriminate]. }
  assert (Check : valid_inst md (temp_defs (fn x)) (Let d W (Cmp c k) args) = true).
  { unfold i in U. destruct Out as [->| ->]; destruct Width as [->| ->]; exact U. }
  cbn [valid_inst valid_op op_arg_classes] in Check. repeat rewrite andb_true_iff in Check.
  destruct Check as [[[Ok _] _] [Arity Uses]].
  destruct args as [|a [|b' [|]]]; try discriminate.
  cbn [combine forallb fst snd] in Uses. rewrite !andb_true_iff in Uses. destruct Uses as [A [B' _]].
  destruct (Arg a (or_introl eq_refl) A) as [p Left]. destruct (Arg b' (or_intror (or_introl eq_refl)) B') as [q Right].
  assert (Code : exists suffix, cond_code c = Some suffix) by (destruct Width as [->| ->]; destruct c; discriminate || now eexists).
  destruct Code as [suffix Code]. unfold fam_compare,fam_predicate,let_family. rewrite Act. unfold op,i. cbn iota.
  destruct (compare_ok _ _ _ _ _) eqn:Fast; [now left|]. right.
  destruct Out as [->| ->]; destruct Width as [->| ->]; unfold predicate_ok; now rewrite Code,Left,Right,Dest,Fast.
Qed.

Theorem enumerated borrowed enabled md os x n eb off idx d out c k args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d out (Cmp c k) args)))) ->
  (k = W \/ k = L) -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Width.
  assert (Covered : fam_compare x = true \/ fam_predicate x = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d out (Cmp c k) args)))))).
    exact (complete md _ x n eb off idx d out c k args V (nth_error_In _ _ At) Low C
      (nth_error_In _ _ Block) (nth_error_In _ _ Op) eq_refl Width). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

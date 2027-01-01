(** An integer copy either moves a word or leaves it in the register
    that already holds it. A copy from a long to a word still needs a
    move to clear the high bits, even when the two registers agree. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs
  Amd64Word Amd64Asm Amd64ByteFamily Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation
  SelectDriver SelectCompare SelectSpill SelectFamilies.
From Backend Require Amd64Frame Amd64EmitFrame Amd64WordCompiler LocatedSlots
  LocatedBindings SelectOrigin SelectOperands SelectFusedChecks SelectJumpInput
  SelectPollLayout SelectObligations SelectLet SelectIdentity.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A plain instruction still pays for its own reads. No fusion can
    use one of those reads to erase the operand's definition. *)
Lemma material sy f pl eb idx i n h : lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  In n (inst_uses i) -> In (n,h) (function_temps f) -> proof_class h = false ->
  In n (materialized f (allocated_blocks pl)).
Proof.
  intros Low B I Read. apply (SelectFusedChecks.material _ _ _ _ _ Low). split.
  - rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & Block).
    exists pb,i. split; [exact Block|]. split; [|exact Read].
    exact (proj1 (SelectOperands.block_bound n _ pb nm_empty) idx _ I).
  - exact (SelectOperands.retained_definition n pl eb idx _ B I Read).
Qed.

(** The emitter uses a short immediate when it can. Otherwise it
    loads all 64 bits of the signed representative with movabs. *)
Lemma literal n half dst :
  let ls := load_const_reg n half (target_full dst) (target_low dst) in
  ls <> [] /\ forallb plain_line ls = true.
Proof.
  assert (Small : forall v, 0 <= v < two32 ->
    plain_line (ins "mov" "l" [imm v;reg (target_low dst)]) = true).
  { intros v Bound. assert (Fits : immediate_fits S32 v = true).
    { change ((-2147483648 <=? v) && (v <? two32) = true).
      rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. lia. }
    destruct dst as [[]|]; lazy -[immediate_fits]; now rewrite Fits. }
  unfold load_const_reg. destruct half.
  - split; [discriminate|]. cbn [forallb]. rewrite andb_true_r. apply Small. apply Z.mod_pos_bound. reflexivity.
  - fold (signed_literal n). pose proof (signed_literal_range n) as Range.
    set (v := signed_literal n) in *. clearbody v.
    destruct ((0 <=? v) && (v <? two31)) eqn:Short.
    + split; [discriminate|]. cbn [forallb]. rewrite andb_true_r. apply Small. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Short.
      unfold two31,two32 in *. lia.
    + destruct ((-two31 <=? v) && (v <? 0)) eqn:Signed; split; try discriminate.
      * assert (Fits : immediate_fits S64 v = true).
        { change ((-two31 <=? v) && (v <? two31) = true).
          rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Signed |- *. unfold two31 in *. lia. }
        destruct dst as [[]|]; lazy -[immediate_fits]; now rewrite Fits.
      * assert (Fits : wide_immediate_fits v = true).
        { change ((-two63 <=? v) && (v <? two64) = true).
          rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. unfold two63,two64 in *. lia. }
        destruct dst as [[]|]; lazy -[wide_immediate_fits]; now rewrite Fits.
Qed.

Section Copy.
Context (md : Syntax.module) (sy : symbols) (x : plan_item).
Let rc := context x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc (fn x)) md.
Hypothesis Low : lower_function sy (fn x) = Some (lowered x).
Hypothesis C : allocated_context sy (fn x) (lowered x) = Some rc.
Hypothesis Frame : Amd64Frame.frame_encodable (rc_cx rc).

Lemma displacement n off : slot (rc_cx rc) (KTmp n) = Some off -> fits_signed S32 (-off) = true.
Proof.
  intro At. pose proof (SelectPollLayout.ready _ _ _ _ _ V M Low C) as Ready.
  pose proof (Amd64EmitFrame.base_bounds _ _ Ready) as Bounds.
  destruct (Amd64EmitFrame.word_bounds _ _ Ready _ _ At) as [Range _].
  apply fits_signed_iff. change (-2147483648 <= -off < 2147483648).
  unfold Amd64Frame.frame_encodable in Frame. lia.
Qed.

Lemma output d k : word_input x k (Tmp d) = true ->
  has_temp x d k = true /\ (writes_reg x d || spilled x d) = true /\
  forallb plain_line (write_back rc d (nm_find d (rc_reg rc))) = true.
Proof.
  unfold word_input,register_input,writes_reg,spilled. fold rc.
  destruct (pm_home _ _) as [r|off|] eqn:H; [| |discriminate].
  - pose proof (reg_at _ _ _ H) as R. fold rc in R. rewrite R,orb_false_r.
    intro Temp. split; [exact Temp|]. split; [|reflexivity].
    assert (Saved : In r callee_saved_hregs -> existsb (fun rd => hreg_eqb r (fst rd)) (rc_saves rc) = true).
    { intro S. destruct (SelectLet.saved_destination _ _ _ _ _ _ C R S) as (off & At).
      apply existsb_exists. exists (r,off). split; [exact At|destruct r; reflexivity]. }
    destruct r; try reflexivity; rewrite orb_false_r; apply Saved; cbn; auto 6.
  - destruct (spill_at _ _ _ H) as [R S]. fold rc in R,S. intro Temp.
    split; [exact Temp|]. split; [reflexivity|]. rewrite R. unfold write_back,slot_store,with_slot. rewrite S.
    pose proof (displacement _ _ S) as Fits. lazy -[fits_signed Z.opp]. now rewrite Fits.
Qed.

Lemma input eb idx d half v : let k := int_class half in
  let dst := nm_find d (rc_reg rc) in let ls := rload_into rc v half (target_full dst) (target_low dst) in
  In eb (allocated_blocks (lowered x)) -> In (EPlain idx (PInst (FPlain (Let d k Copy [v])))) (eb_insts eb) ->
  valid_use (temp_defs (fn x)) k v = true -> word_input x k (Tmp d) = true ->
  integer_source x k v = true /\ forallb plain_line ls = true /\
  (ls = [] -> exists n, v = Tmp n /\ has_temp x n k = true /\ shared_register x d n = true).
Proof.
  intros k dst ls B I Use Dest. destruct v as [n|z|g]; [| |discriminate].
  2: { destruct (literal z half dst) as [Nonempty Plain]. split; [reflexivity|]. split; [exact Plain|contradiction]. }
  unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
  assert (Class : proof_class h = false) by (unfold k in Use; destruct half,h; discriminate || reflexivity).
  pose proof (material _ _ _ _ _ _ n h Low B I (or_introl eq_refl) (LocatedBindings.inventory_in _ _ Def) Class) as Kept.
  pose proof (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Kept)) as Word.
  split.
  { unfold k in *. destruct half,h; try discriminate; unfold integer_source; cbn [int_class]; rewrite Word; try reflexivity.
    apply orb_true_iff. now right. }
  unfold word_input,register_input,spilled in Word,Dest. unfold ls,rload_into.
  destruct (pm_home _ n) as [r|off|] eqn:H; [| |discriminate].
  - pose proof (reg_at _ _ _ H) as R. fold rc in R. rewrite R.
    destruct (String.eqb (hreg64 r) (target_full dst) && (negb half || temp_is_w rc n)) eqn:Same.
    2: { split; [destruct half,r,dst as [[]|]; reflexivity|discriminate]. }
    split; [reflexivity|]. intros _. exists n. split; [reflexivity|]. apply andb_true_iff in Same as [Reg Width].
    split.
    + destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
        as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
      pose proof (proj1 (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) n h V M Low Numbers Pass Def Class)) as Kind.
      rewrite <- Eq in Kind. unfold temp_is_w in Width. rewrite Kind in Width. rewrite orb_false_r in Word.
      unfold k in *. destruct half,h; discriminate || exact Word.
    + unfold shared_register. unfold dst,rc in Reg. rewrite H. destruct (pm_home _ d) as [s|off|] eqn:D; [| |discriminate].
      * rewrite (reg_at _ _ _ D) in Reg. destruct r,s; discriminate || reflexivity.
      * rewrite (proj1 (spill_at _ _ _ D)) in Reg. destruct r; discriminate.
  - destruct (spill_at _ _ _ H) as [R S]. fold rc in R,S. unfold with_slot. rewrite R,S. split; [|discriminate].
    pose proof (displacement _ _ S) as Fits. destruct half,dst as [[]|]; lazy -[fits_signed Z.opp]; now rewrite Fits.
Qed.

(** A spill always emits a store. When the whole copy disappears,
    the source and destination have the same width and register. *)
Lemma complete n eb off idx d half args : let k := int_class half in
  let op := EPlain idx (PInst (FPlain (Let d k Copy args))) in
  In eb (allocated_blocks (lowered x)) -> In op (eb_insts eb) ->
  action x = Instruction n eb off op -> fam_copy x = true \/ fam_silent x = true.
Proof.
  intros k op B I Act.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k Copy args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  destruct args as [|v [|w vs]]; [destruct half; discriminate| |destruct half; discriminate].
  assert (Use : valid_use (temp_defs (fn x)) k v = true).
  { unfold k in *. destruct half; cbn [int_class valid_inst op_arg_classes combine forallb fst snd] in U;
      repeat rewrite andb_true_iff in U; tauto. }
  assert (Def : In (d,k) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d k Copy [v]). split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists op. split; [exact I|now left]. }
  assert (Class : proof_class k = false) by (destruct half; reflexivity).
  pose proof (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Kept)) as Dest.
  destruct (output _ _ Dest) as (Temp & Write & Store).
  destruct (input eb idx d half v B I Use Dest) as (Arg & Load & Silent).
  set (dst := nm_find d (rc_reg rc)) in *.
  assert (Lines : emitted x = rload_into rc v half (target_full dst) (target_low dst) ++ write_back rc d dst).
  { unfold emitted. rewrite Act. unfold op,reinst_lines,rpinst_lines,rlet_lines. fold rc dst.
    destruct dst as [r|]; [rewrite app_nil_r|]; destruct half; reflexivity. }
  destruct (emitted x) as [|l ls] eqn:Code.
  - right. symmetry in Lines. apply app_eq_nil in Lines as [Empty _].
    destruct (Silent Empty) as (s & -> & T & Share).
    unfold fam_silent. rewrite Act. unfold op,k in *. destruct half;
      cbn [int_class SelectIdentity.same_input] in *; unfold silent_word; now rewrite Temp,T,Share,Code.
  - left. assert (Plain : plain_lines x = true).
    { unfold plain_lines. rewrite Code,Lines,forallb_app,Load,Store. reflexivity. }
    fold k in Arg.
    assert (Ok : copy_ok x d k v = true) by (unfold copy_ok; now rewrite Temp,Write,Arg,Plain).
    unfold fam_copy. rewrite Act. unfold op,k in *. destruct half; exact Ok.
Qed.
End Copy.

(** The entry check bounds the frame. No additional test on an
    integer copy is necessary, even when the allocator spills both names. *)
Theorem enumerated borrowed enabled md os x n eb off idx d k args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k Copy args)))) ->
  Amd64Frame.frame_encodable (rc_cx (context x)) -> (k = W \/ k = L) ->
  family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Frame Width.
  assert (Covered : fam_copy x = true \/ fam_silent x = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    assert (Kind : exists half, k = int_class half).
    { destruct Width as [->| ->]; [exists true|exists false]; reflexivity. }
    destruct Kind as [half ->].
    set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d (int_class half) Copy args)))))).
    exact (complete md _ x V (nth_error_In _ _ At) Low C Frame n eb off idx d half args
      (nth_error_In _ _ Block) (nth_error_In _ _ Op) eq_refl). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

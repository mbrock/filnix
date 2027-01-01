(** A checked entry excludes extended [[temporary|temporaries]], but a literal
    needs no home. Two conversions can therefore still push a literal
    onto the x87 stack. An extended comparison would need an instruction
    that the encoder does not accept. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled Amd64AuditCompiler SelectDriver
  Located LocatedAllocation SelectFamilies.
From Backend Require Encode SelectOrigin SelectObligations SelectFrameEncoding SelectPlainItems
  SelectEntryStructure SelectBodyEntry SelectCopyItems LocatedBindings LocatedCuts LocatedFrameDemand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma comparison os pad obj i sy f pl rc code eb idx d c u v :
  Encode.encode_lines pad (output_lines os) = inl obj -> nth_error os i = Some [code] ->
  function_code_allocated sy f pl = Some code -> allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) ->
  ~ In (EPlain idx (PInst (FPlain (Let d W (Cmp c Extended) [u;v])))) (eb_insts eb).
Proof.
  intros Enc Piece Emit C B I.
  destruct (allocated_body_at _ _ _ _ Emit) as (ctx & tail & Eq & _ & Lines).
  rewrite C in Eq. injection Eq as <-.
  destruct (emitted_instruction rc _ [] _ _ B I) as (pre & post & E).
  assert (Here : In (ins0 "fucomip" [reg "st(1)"; reg "st"]) (output_lines os)).
  { unfold output_lines. apply in_concat. exists code. split.
    - apply in_concat. exists [code]. split; [now apply nth_error_In in Piece|now left].
    - rewrite Lines,E. apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. apply in_or_app. left.
      cbn [reinst_lines rpinst_lines rlet_lines x87_op rx87_inst]. apply in_or_app. right. apply in_or_app. right.
      apply in_or_app. left. now left. }
  destruct (SelectFrameEncoding.runs _ _ _ _ Enc Here) as (before & after & Step).
  assert (Missing : Encode.sm_find (Encode.mnemonic "fucomip" None) Encode.form_table = None) by (vm_compute; reflexivity).
  unfold ins0,Encode.step in Step. rewrite Missing in Step. discriminate Step.
Qed.

Lemma narrow md borrowed enabled i f pl rc :
  valid md = Some true -> In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> family_with borrowed enabled md (Item i f pl rc Entry) = true ->
  forall t, In (t,Extended) (function_temps f) -> ~ In t (materialized f (allocated_blocks pl)).
Proof.
  intros V M Low C EntryOK.
  assert (Facts : Amd64Frame.frame_encodable (rc_cx rc) /\ SelectHomes.free_homes rc (allocated_placement f pl rc) = true).
  { destruct (entry_forms md borrowed enabled i f pl rc Entry EntryOK (or_introl eq_refl)) as [Fixed|Body].
    - destruct (entry_spec _ _ _ Fixed) as (b & bs & im & _ & _ & _ & _ & _ & _ & _ & Fit & _ & Free & _).
      split; [|exact Free]. apply Amd64Word.fits_signed_iff in Fit. exact (Z.lt_le_incl _ _ (proj2 Fit)).
    - destruct (SelectBodyEntry.body_spec _ _ _ Body) as (b & bs & im & rs & _ & _ & _ & _ & _ & _ & _ & _ & Fit & _ & Free & _).
      split; [|exact Free]. apply Amd64Word.fits_signed_iff in Fit. exact (Z.lt_le_incl _ _ (proj2 Fit)). }
  destruct Facts as [Fits Free]. intros t T Live.
  apply (proj1 (SelectEntryStructure.homes _ _ _ _ _ V M Low C Fits) Free t T).
  unfold LocatedFrameDemand.keep,has_home. apply andb_true_iff. split.
  - apply existsb_exists. exists t. split; [exact Live|now apply name_eqb_true].
  - destruct (lookup _ _) as [h|] eqn:E; [|reflexivity].
    destruct (lookup_some_in _ _ _ _ E) as (a & Eq & I). apply name_eqb_true in Eq. subst a.
    rewrite (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) I T). reflexivity.
Qed.

Definition literal k o args := match k,o,args with
  | (Single|Double),Truncx,[Const _] | (W|L),FloatToInt Extended _,[Const _] => true
  | _,_,_ => false end.

Theorem remaining borrowed enabled md os pad obj x n eb off idx d k o args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> In x (items md) ->
  family_with borrowed enabled md (Item (index x) (fn x) (lowered x) (context x) Entry) = true ->
  action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  SelectPlainItems.simple k o = negb (literal k o args).
Proof.
  intros V Built Enc Member EntryOK Act.
  rewrite (SelectPlainItems.enumerated _ _ _ _ _ _ _ _ _ _ _ _ _ V Built Enc Member Act).
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Low & C & Emit & Piece & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-. apply nth_error_In in Block,Inst,At.
  pose proof (narrow md borrowed enabled i f pl rc V At Low C EntryOK) as NoWide.
  destruct (SelectPlainItems.source _ _ _ _ _ _ _ _ _ _ V At Low Block Inst) as [U _].
  destruct (SelectPlainItems.classes _ _ _ _ _ _ U) as (_ & Result & cs & Classes & Arity).
  assert (Out : k <> Extended).
  { intros ->. destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low Block Inst) as (b & raw & Here & Src & Eq).
    assert (Raw : raw = Let d Extended o args).
    { unfold prepared_check in Eq. repeat match type of Eq with
      | (match ?v with _ => _ end) = _ => destruct v end; discriminate || exact Eq. }
    subst raw. apply (NoWide d).
    - apply LocatedBindings.inventory_in. apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|].
      apply in_or_app. right. apply in_flat_map. exists (Let d Extended o args). split; [exact Src|now left].
    - apply in_or_app. right. apply in_flat_map. exists eb. split; [exact Block|]. apply in_or_app. right.
      apply in_flat_map. eexists. split; [exact Inst|now left]. }
  assert (Input : cs = [Extended] -> exists z, args = [Const z]).
  { intros ->. destruct args as [|[t|z|g] [|]]; try discriminate; [|now exists z|].
    all: destruct (LocatedBindings.let_checks _ _ _ _ _ _ _ U Classes) as [_ [[-> [-> _]]|Use]]; try discriminate.
    cbn [combine fst snd forallb] in Use. rewrite andb_true_r in Use. unfold valid_use in Use.
    destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    assert (H : h = Extended) by (destruct h; discriminate || reflexivity). subst h.
    destruct (lookup_some_in _ _ _ _ E) as (a & Eq & D). apply name_eqb_true in Eq. subst a.
    pose proof (LocatedBindings.inventory_in _ _ D) as T. exfalso. apply (NoWide t T).
    exact (SelectCopyItems.material _ _ _ _ _ _ _ _ Low Block Inst (or_introl eq_refl) T eq_refl). }
  destruct o; try solve [destruct k; reflexivity || contradiction].
  - destruct k0; try solve [destruct k; reflexivity || contradiction]. destruct k; try discriminate.
    inversion Classes; subst cs. destruct args as [|u [|v [|]]]; try discriminate.
    exfalso. exact (comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Enc Piece Emit C Block Inst).
  - inversion Classes; subst cs. destruct (Input eq_refl) as [z ->]. destruct k; reflexivity || discriminate.
  - destruct k0; try solve [destruct k; reflexivity || contradiction]. inversion Classes; subst cs.
    destruct (Input eq_refl) as [z ->]. destruct k; reflexivity || discriminate.
Qed.

(** Neither conversion belongs to another selection family. The policy
    for borrowed frames and runtime calls cannot change that result. *)
Lemma rejected borrowed enabled md x n eb off idx d k o args :
  action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  literal k o args = true -> family_with borrowed enabled md x = false.
Proof.
  destruct x as [i f pl rc a]. cbn [action]. intros ->.
  destruct k; try discriminate; destruct o; try discriminate;
    try match goal with h : class |- _ => destruct h end; try discriminate;
    destruct args as [|[t|z|g] [|]]; try discriminate; intros _; destruct n; reflexivity.
Qed.

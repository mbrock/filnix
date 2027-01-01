(** The validator checks an integer conversion's operand against the
    source class written in the instruction. It does not check that
    this class is an integer class. The emitter leaves a placeholder
    for any other class, so successful encoding supplies that check. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled Amd64AuditCompiler SelectDriver
  SelectLet SelectCompare SelectSpill SelectFloat SelectUnsigned SelectFamilies.
From Backend Require Encode LocatedBindings SelectOrigin SelectObligations SelectFrameEncoding
  SelectEntryStructure SelectParityItems.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The encoder visits the lines of the actual instruction, including
    the first line of a conversion whose source class it cannot handle. *)
Lemma finished os pad obj i sy f pl rc code eb op :
  Encode.encode_lines pad (output_lines os) = inl obj -> nth_error os i = Some [code] ->
  function_code_allocated sy f pl = Some code -> allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> In op (eb_insts eb) ->
  ~ In (ins0 todo_op [sym "int op"]) (reinst_lines rc (eb_label eb) op).
Proof.
  intros Enc Piece Emit C B I Bad.
  destruct (allocated_body_at _ _ _ _ Emit) as (ctx & tail & Eq & _ & Lines).
  rewrite C in Eq. injection Eq as <-.
  destruct (emitted_instruction rc _ [] _ _ B I) as (pre & post & E).
  assert (Here : In (ins0 todo_op [sym "int op"]) (output_lines os)).
  { unfold output_lines. apply in_concat. exists code. split.
    - apply in_concat. exists [code]. split; [now apply nth_error_In in Piece|now left].
    - rewrite Lines,E. apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. apply in_or_app. now left. }
  destruct (SelectFrameEncoding.runs _ _ _ _ Enc Here) as (before & after & Step).
  assert (Missing : Encode.sm_find (Encode.mnemonic todo_op None) Encode.form_table = None) by (vm_compute; reflexivity).
  unfold ins0,Encode.step in Step. rewrite Missing in Step. discriminate Step.
Qed.

(** Signed inputs and unsigned words use the ordinary conversion.
    An unsigned long needs a separate path when its high bit is set. *)
Lemma complete md sy f pl rc eb idx d k ik sg args :
  let o := IntToFloat ik sg in let op := EPlain idx (PInst (FPlain (Let d k o args))) in
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) -> In op (eb_insts eb) ->
  (k = Single \/ k = Double) -> ~ In (ins0 todo_op [sym "int op"]) (reinst_lines rc (eb_label eb) op) ->
  float_ok rc d k o args = true \/ unsigned_ok rc d k o args = true.
Proof.
  intros o op V M Low C B I Width Done.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k o args).
  { unfold o in *. unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  destruct args as [|v [|w vs]]; try solve [destruct Width as [->| ->]; discriminate].
  assert (Use : valid_use (temp_defs f) ik v = true).
  { unfold o in U. destruct Width as [->| ->]; cbn [valid_inst op_arg_classes combine forallb fst snd] in U;
      repeat rewrite andb_true_iff in U; tauto. }
  assert (Def : In (d,k) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d k o [v]). split; [exact Src|now left]. }
  destruct (SelectEntryStructure.floating _ _ _ _ _ V M Low C d k
    (LocatedBindings.inventory_in _ _ Def) ltac:(tauto)) as [Reg [off Slot]].
  assert (Integer : ik = W \/ ik = L).
  { unfold op,o,reinst_lines,rpinst_lines,rlet_lines in Done.
    destruct ik; try solve [auto]. all: exfalso; apply Done; destruct Width as [->| ->]; rewrite Reg; now left. }
  assert (Input : exists p, locate rc v = Some p).
  { destruct v as [n|z|g]; [|now eexists|discriminate].
    unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (q & Name & SrcDef). apply name_eqb_true in Name. subst q.
    assert (Data : proof_class h = false) by (destruct Integer as [->| ->]; destruct h; discriminate || reflexivity).
    pose proof (proj2 (SelectParityItems.home _ _ _ _ _ _ _ V M Low C SrcDef Data)) as Place.
    unfold has_location in Place. unfold locate. destruct (nm_find n (rc_reg rc)); [now eexists|].
    destruct (slot (rc_cx rc) (KTmp n)); [now eexists|discriminate Place]. }
  destruct Input as [p Read]. unfold o. destruct Width as [->| ->], Integer as [->| ->], sg;
    cbn [float_ok unsigned_ok choose_conversion]; unfold has_location; rewrite Reg,Read,Slot; auto.
Qed.

Theorem enumerated borrowed enabled md os pad obj x n eb off idx d k ik sg args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> In x (items md) ->
  action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k (IntToFloat ik sg) args)))) ->
  (k = Single \/ k = Double) -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Enc Member Act Width. assert (Covered : fam_float x = true \/ fam_unsigned x = true).
  { unfold fam_float,fam_unsigned,let_family. rewrite Act. cbn iota.
    apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & Emit & Piece & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-. apply nth_error_In in Block,Inst.
    exact (complete md _ f pl rc eb idx d k ik sg args V (nth_error_In _ _ At) Low C Block Inst Width
      (finished _ _ _ _ _ _ _ _ _ _ _ Enc Piece Emit C Block Inst)). }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

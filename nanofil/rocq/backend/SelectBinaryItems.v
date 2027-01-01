(** A validated integer binding has a home for every temporary it
    reads or writes. Encoding the function bounds the offsets of those
    homes and rules out an immediate multiply with too few operands. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs
  Amd64Word Amd64Asm Amd64ByteFamily Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation
  Amd64AuditCompiler SelectDriver SelectCompare SelectSpill SelectALU SelectArith
  SelectMemoryALU SelectStaged SelectThree SelectShortcut SelectFamilies.
From Backend Require Amd64Frame Amd64EmitFrame Amd64WordCompiler LocatedSlots
  LocatedBindings SelectOrigin SelectJumpInput SelectObligations SelectLet SelectIdentity
  SelectCopyItems SelectBinaryForms SelectFrameEncoding Encode SelectRep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma immediate_step st iv dst :
  let l := ins "imul" "q" [imm iv;reg dst] in
  Encode.step Encode.reg_table Encode.form_table st l = inr (Encode.line_text l).
Proof.
  assert (Form : Encode.sm_find (Encode.mnemonic "imul" (Some "q")) Encode.form_table =
    Some (Encode.FImul Encode.W64)) by (vm_compute; reflexivity).
  cbv zeta. unfold ins, Encode.step. rewrite Form. cbn [Encode.dec_all].
  destruct (Encode.dec Encode.reg_table (reg dst)); reflexivity.
Qed.

Lemma emitted rc eb idx d h t a b : t <> Calc Opposite ->
  let dst := nm_find d (rc_reg rc) in
  reinst_lines rc (eb_label eb) (EPlain idx (PInst (FPlain (Let d (int_class h) (operator t) [a;b])))) =
    core rc h t a b dst ++ write_back rc d dst.
Proof.
  intros Bin dst. unfold reinst_lines,rpinst_lines,rlet_lines. fold dst.
  destruct dst; [rewrite app_nil_r|]; destruct h,t as [|[]]; contradiction || reflexivity.
Qed.

Lemma literal_product md os pad obj i f pl rc eb idx d h n m :
  force_pieces (module_code_allocated md) = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  nth_error md i = Some (IFunc f) -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FPlain (Let d (int_class h) Mul [Const n;Const m])))) (eb_insts eb) ->
  integer_immediate h n = None -> integer_immediate h m = None.
Proof.
  intros Built Enc At Low C B I X. destruct h; [discriminate|].
  destruct (integer_immediate false m) as [iv|] eqn:Y; [|reflexivity]. exfalso.
  set (dst := nm_find d (rc_reg rc)).
  assert (Here : In (ins "imul" "q" [imm iv;reg (target_full dst)]) (output_lines os)).
  { destruct (emitted_function_piece _ _ _ _ Built At) as (p & code & L & Emit & Piece).
    rewrite Low in L. injection L as <-.
    destruct (allocated_body_at _ _ _ _ Emit) as (ctx & tail & Eq & _ & Lines).
    rewrite C in Eq. injection Eq as <-.
    unfold output_lines. apply in_concat. exists code. split.
    - apply in_concat. exists [code]. split; [now apply nth_error_In in Piece|now left].
    - destruct (emitted_instruction rc _ [] _ _ B I) as (pre & post & E).
      rewrite Lines,E. apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. apply in_or_app. left.
      change Mul with (operator (Calc Product)).
      rewrite (emitted rc eb idx d false (Calc Product) (Const n) (Const m) ltac:(discriminate)).
      apply in_or_app. left. fold dst. cbn [core operator operation arguments rint_op_into int_class class_half rmul_into].
      rewrite X. destruct dst; cbn [ralu_comm_into val_uses_hreg andb direct_src_operand]; rewrite Y;
        apply in_or_app; right; now left. }
  destruct (SelectFrameEncoding.runs _ _ _ _ Enc Here) as (before & after & Step).
  rewrite immediate_step in Step. discriminate Step.
Qed.

Section File.
Context (md : Syntax.module) (x : plan_item).
Let rc := context x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc (fn x)) md.
Hypothesis Low : lower_function (module_symbols md) (fn x) = Some (lowered x).
Hypothesis C : allocated_context (module_symbols md) (fn x) (lowered x) = Some rc.

Lemma home a k : word_input x k (Tmp a) = true ->
  has_temp x a k = true /\ SelectLet.has_location rc a = true /\ exists p, locate rc (Tmp a) = Some p.
Proof.
  unfold word_input,register_input,spilled,SelectLet.has_location,locate.
  destruct (pm_home _ _) as [r|off|] eqn:H; [| |discriminate].
  - pose proof (reg_at _ _ _ H) as R. fold rc in R. rewrite R,orb_false_r. intro T. split; auto. split; eauto.
  - destruct (spill_at _ _ _ H) as [R S]. fold rc in R,S. rewrite R,S. intro T. split; [exact T|]. split; [reflexivity|eexists; reflexivity].
Qed.

(** When the emitter omits an addition or subtraction of zero, the
    register must already contain the result at its declared width. *)
Lemma operand eb idx d h t a b v : let k := int_class h in
  let dst := nm_find d (rc_reg rc) in
  In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Let d k (operator t) [a;b])))) (eb_insts eb) ->
  In v [a;b] -> valid_use (temp_defs (fn x)) k v = true -> word_input x k (Tmp d) = true ->
  (exists p, locate rc v = Some p) /\ forall n, v = Tmp n ->
  rload_into rc v h (target_full dst) (target_low dst) = [] ->
  has_temp x n k = true /\ shared_register x d n = true /\ write_back rc d dst = [].
Proof.
  intros k dst B I Read Use Dest. destruct v as [n|z|g]; [|split; [eexists; reflexivity|discriminate]|discriminate].
  unfold valid_use in Use. destruct (lookup _ _) as [j|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
  assert (Class : proof_class j = false) by (unfold k in Use; destruct h,j; discriminate || reflexivity).
  assert (Uses : In n (value_temps [a;b])).
  { destruct Read as [->|[->|[]]]; [now left|destruct a; simpl; auto]. }
  pose proof (SelectCopyItems.material _ _ _ _ _ _ n j Low B I Uses (LocatedBindings.inventory_in _ _ Def) Class) as Kept.
  assert (Word : word_input x j (Tmp n) = true) by exact (proj1 (SelectJumpInput.home md _ x V M Low C _ _ Def Class Kept)).
  destruct (home _ _ Word) as [Temp [_ Found]]. split; [exact Found|]. intros m Eq. injection Eq as <-.
  unfold word_input,register_input,spilled in Word,Dest. unfold rload_into.
  destruct (pm_home _ n) as [r|off|] eqn:H; [| |discriminate].
  2: { destruct (spill_at _ _ _ H) as [R S]. fold rc in R,S. unfold with_slot. rewrite R,S. discriminate. }
  pose proof (reg_at _ _ _ H) as R. fold rc in R. rewrite R.
  destruct (String.eqb (hreg64 r) (target_full dst) && (negb h || temp_is_w rc n)) eqn:Same; [|discriminate].
  intros _. apply andb_true_iff in Same as [Reg Width]. split.
  - destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
      as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
    pose proof (proj1 (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) n j V M Low Numbers Pass Def Class)) as Kind.
    rewrite <- Eq in Kind. unfold temp_is_w in Width. rewrite Kind in Width.
    unfold k in *. destruct h,j; discriminate || exact Temp.
  - apply SelectBinaryForms.reused in Reg. rewrite Reg. split; [|reflexivity]. unfold shared_register. rewrite H.
    unfold dst,rc in Reg. destruct (pm_home _ d) as [s|off|] eqn:D; [| |discriminate].
    + rewrite (reg_at _ _ _ D) in Reg. injection Reg as <-. destruct s; reflexivity.
    + rewrite (proj1 (spill_at _ _ _ D)) in Reg. discriminate.
Qed.

Lemma complete borrowed enabled os pad obj i n eb off idx d h t args :
  let k := int_class h in let op := EPlain idx (PInst (FPlain (Let d k (operator t) args))) in
  force_pieces (module_code_allocated md) = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  nth_error md i = Some (IFunc (fn x)) -> In eb (allocated_blocks (lowered x)) -> In op (eb_insts eb) ->
  action x = Instruction n eb off op -> t <> Calc Opposite -> family_with borrowed enabled md x = true.
Proof.
  intros k op Built Enc At B I Act Bin.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (block & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k (operator t) args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; exact Eq || (destruct h; discriminate). }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Def : In (d,k) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists block. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d k (operator t) args). split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists op. split; [exact I|now left]. }
  assert (Class : proof_class k = false) by (destruct h; reflexivity).
  assert (Dest : word_input x k (Tmp d) = true) by exact (proj1 (SelectJumpInput.home md _ x V M Low C _ _ Def Class Kept)).
  destruct (home _ _ Dest) as [Temp [Loc _]].
  destruct args as [|a [|b [|v rest]]]; try solve [destruct h,t as [|[]]; contradiction || discriminate].
  assert (Use : valid_use (temp_defs (fn x)) k a = true /\ valid_use (temp_defs (fn x)) k b = true).
  { unfold k in *. destruct h,t as [|[]]; try contradiction;
      cbn [int_class operator operation valid_inst op_arg_classes combine forallb fst snd] in U;
      repeat rewrite andb_true_iff in U; tauto. }
  destruct (operand eb idx d h t a b a B I (or_introl eq_refl) (proj1 Use) Dest) as [[p A] Left].
  destruct (operand eb idx d h t a b b B I (or_intror (or_introl eq_refl)) (proj2 Use) Dest) as [[q D] Right].
  assert (Frame : Amd64Frame.frame_encodable (rc_cx rc)).
  { pose proof (SelectFrameEncoding.module_bound _ _ _ _ _ _ _ Built Enc M Low C) as Fit.
    pose proof (proj1 (SelectFrameEncoding.frame_range _ _ _ _ _ V M Low C) Fit) as Range.
    unfold SelectRep.depth in Range. unfold Amd64Frame.frame_encodable. lia. }
  assert (Both : forall u v, t = Calc Product -> a = Const u -> b = Const v ->
    integer_immediate h u = None -> integer_immediate h v = None).
  { intros u v -> -> ->. exact (literal_product _ _ _ _ _ _ _ _ _ idx d _ _ _ Built Enc At Low C B I). }
  set (dst := nm_find d (rc_reg rc)).
  assert (Spill : forall check, check rc h t a b dst p q = true -> let_family (spill_ok check) x = true).
  { intros check H. unfold let_family. rewrite Act. unfold op,k. fold rc.
    assert (Ok : accepts check rc d h t a b = true) by (unfold accepts; rewrite Loc,A,D; exact H).
    destruct h,t as [|[]]; contradiction || exact Ok. }
  assert (Selected : fam_spill x = true \/ fam_three x = true \/ fam_staged x = true \/ fam_shortcut x = true \/
    fam_add x = true \/ fam_alu x = true \/ fam_silent x = true).
  { destruct (SelectBinaryForms.binary rc h t a b dst p q (SelectCopyItems.displacement md _ x V M Low C Frame) Bin Both A D)
      as [H|[H|[H|[H|[Regs|[Imm|Silent]]]]]].
    - left. exact (Spill direct H).
    - right. left. exact (Spill three H).
    - do 2 right. left. exact (Spill staged H).
    - do 3 right. left. exact (Spill binding H).
    - destruct Regs as (u & v & r & s & z & -> & -> & -> & -> & E).
      cbn [locate] in A,D. destruct (nm_find u (rc_reg rc)) eqn:R; [|destruct (slot _ (KTmp u)); discriminate].
      destruct (nm_find v (rc_reg rc)) eqn:S; [|destruct (slot _ (KTmp v)); discriminate]. unfold dst in E.
      do 4 right. unfold fam_add,fam_alu,let_family. rewrite Act. unfold op,k. fold rc.
      destruct h,t as [|[]]; try contradiction; cbn [add_ok alu_ok int_class operator operation select_calc rhs];
        rewrite R,S,E; auto.
    - destruct Imm as (u & v & r & iv & -> & -> & -> & E & F & NZ & Case).
      cbn [locate] in A. destruct (nm_find u (rc_reg rc)) as [hr|] eqn:R; [|destruct (slot _ (KTmp u)); discriminate]. injection A as <-.
      unfold dst in E. do 4 right. unfold fam_add,fam_alu,let_family. rewrite Act. unfold op,k. fold rc.
      destruct h,Case as [->| ->]; cbn [add_ok alu_ok int_class operator operation select_calc rhs];
        rewrite R,E,F; cbn [option_map direct_case]; rewrite NZ; destruct hr; auto.
    - destruct Silent as (u & Same & Read & Empty & Load).
      assert (Info : has_temp x u k = true /\ shared_register x d u = true /\ write_back rc d dst = []).
      { destruct Read as [E|[E|[]]]; [apply (Left u E)|apply (Right u E)]; now rewrite E. }
      destruct Info as (T & Share & Write).
      assert (Nil : SelectDriver.emitted x = []).
      { unfold SelectDriver.emitted. rewrite Act. unfold op,k. rewrite (emitted _ _ _ _ _ _ _ _ Bin).
        change (core rc h t a b dst ++ write_back rc d dst = []). now rewrite Empty,Write. }
      do 6 right. unfold fam_silent. rewrite Act. unfold op,k in *. destruct h;
        cbn [int_class] in Temp,T |- *; rewrite Same; unfold silent_word; now rewrite Temp,T,Share,Nil. }
  unfold family_with. destruct Selected as [H|[H|[H|[H|[H|[H|H]]]]]]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.
End File.

(** Validation supplies both operand classes. Successful encoding
    supplies all the numerical bounds, so the caller need only identify
    the ordinary binary instruction in the plan. *)
Theorem enumerated borrowed enabled md os pad obj x n eb off idx d k o args t :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  (k = W \/ k = L) -> math_op o = Some t -> t <> Calc Opposite -> family_with borrowed enabled md x = true.
Proof.
  intros V Built Enc Member Act Width Op Bin.
  assert (O : o = operator t) by (destruct o; try discriminate; injection Op as <-; reflexivity).
  subst o. assert (Kind : exists h, k = int_class h).
  { destruct Width as [->| ->]; [exists true|exists false]; reflexivity. }
  destruct Kind as [h ->]. apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  set (x := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Let d (int_class h) (operator t) args)))))).
  exact (complete md x V (nth_error_In _ _ At) Low C borrowed enabled os pad obj i n eb off idx d h t args
    Built Enc At (nth_error_In _ _ Block) (nth_error_In _ _ Inst) eq_refl Bin).
Qed.

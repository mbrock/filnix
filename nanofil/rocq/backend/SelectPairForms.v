(** A comparison can consume an arithmetic result directly in RAX.
    We follow the emitter's choice between an ordinary instruction,
    a scratch register and a single instruction with three operands. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps Regs Amd64Word Amd64Machine
  Amd64Asm Amd64AuditDecode Amd64AuditEffect Amd64File Amd64EmitEffective Amd64Survives
  Amd64Compiled Amd64StaticUsesLines Amd64AuditCompiler SelectCompare SelectALU SelectSpill
  SelectMemoryALU SelectPair SelectStaged SelectThree SelectMoves.
From Backend Require SelectPairChecks SelectPairEncoding SelectFrameEncoding SelectPollLayout
  Amd64EmitFrame Amd64EmitAllocation SelectRep SelectFusedChecks LocatedBindings RegsProof Encode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma line_ok rc h t x y args i :
  core rc h t x y None = rload_into rc x h "rax" "eax" ++ [ending t h None args] ->
  extra_decode (ending t h None args) = None ->
  audit_decode (ending t h None args) = Some (Ordinary i) ->
  check_line rc h t x y None args i = true.
Proof.
  intros Eq Extra Decode. unfold check_line. destruct (same_lines _ _); [|contradiction].
  rewrite Extra,Decode. destruct (same_instr _ _); easy.
Qed.

Definition plain rc (h : bool) t x y :=
  let d := reg (if h then "eax" else "rax") in
  rload_into rc x h "rax" "eax" ++
  match direct_src_operand rc h y with
  | Some arg => [ending t h None [arg;d]]
  | None => rload rc y (int_class h) "c" ++ [ending t h None [reg (reg_name "c" h);d]]
  end.

Definition bounded rc := forall n d, slot (rc_cx rc) (KTmp n) = Some d -> fits_signed S32 (-d) = true.

Lemma temp rc h t x n q : bounded rc -> t <> Calc Opposite ->
  locate rc (Tmp n) = Some q -> core rc h t x (Tmp n) None = plain rc h t x (Tmp n) ->
  check_rhs rc h t x (Tmp n) None q = true.
Proof.
  intros Bounds Bin. unfold plain. cbn [locate direct_src_operand].
  destruct (nm_find _ _) as [r|].
  - intros Eq Lines. injection Eq as <-. unfold check_rhs. apply andb_true_iff. split; [destruct r; reflexivity|].
    apply line_ok; destruct t as [|[]]; try contradiction; try exact Lines; destruct h,r; reflexivity.
  - destruct (slot _ _) as [d|] eqn:S; [|discriminate]. intros Eq Lines. injection Eq as <-.
    pose proof (Bounds n d S) as Fit. apply line_ok; [exact Lines| |];
      destruct t as [|[]]; try contradiction; destruct h; lazy -[fits_signed Z.opp]; now rewrite ?Fit.
Qed.

Lemma immediate rc h t x n iv : t <> Calc Opposite -> t <> Calc Product ->
  integer_immediate h n = Some iv -> core rc h t x (Const n) None = plain rc h t x (Const n) ->
  check_rhs rc h t x (Const n) None (Literal n) = true.
Proof.
  intros Bin NotMul Imm Lines. unfold plain in Lines. cbn [direct_src_operand] in Lines.
  rewrite Imm in Lines. pose proof (displacement_fits h _ (selected_displacement _ _ _ Imm)) as Fit.
  unfold check_rhs. rewrite Imm. apply line_ok; destruct t as [|[]]; try contradiction; try exact Lines;
    destruct h; unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite ?Fit.
Qed.

(** A constant that does not fit goes through RCX. When the emitter
    reverses the operands, we need the same instruction list in both
    directions before the reversed trace applies. *)
Lemma constant rc h t x n p : t <> Calc Opposite ->
  (t = Calc Product -> integer_immediate h n = None) ->
  core rc h t x (Const n) None = plain rc h t x (Const n) ->
  check_rhs rc h t x (Const n) None (Literal n) = true \/
  staged rc h t x (Const n) None p (Literal n) = true.
Proof.
  intros Bin Mul Lines. destruct (integer_immediate h n) as [iv|] eqn:I.
  - left. eapply immediate; [exact Bin|intro E; discriminate (Mul E)|exact I|exact Lines].
  - right. unfold staged. apply orb_true_iff. right.
    assert (Eq : core rc h t x (Const n) None = via_count rc h t x (Const n) None false).
    { rewrite Lines. unfold plain,via_count. cbn [direct_src_operand]. rewrite I. now rewrite <- app_assoc. }
    destruct t as [|[]]; try contradiction; destruct (same_lines _ _); try reflexivity;
      destruct (same_lines _ _); easy.
Qed.

Lemma literal_right rc h t x n p : t <> Calc Opposite ->
  (t = Calc Product -> integer_immediate h n = None) ->
  core rc h t x (Const n) None = plain rc h t x (Const n) ->
  arithmetic_ok rc h t x (Const n) p (Literal n) = true.
Proof.
  intros Bin Mul Lines. unfold arithmetic_ok. rewrite !orb_true_iff.
  destruct (constant _ _ _ _ _ p Bin Mul Lines); tauto.
Qed.

Lemma literal_left rc h t x n p : commutative t = true ->
  (t = Calc Product -> integer_immediate h n = None) ->
  core rc h t x (Const n) None = plain rc h t x (Const n) ->
  core rc h t (Const n) x None = plain rc h t x (Const n) ->
  arithmetic_ok rc h t (Const n) x (Literal n) p = true.
Proof.
  intros Comm Mul Lines Rev. rewrite <- Lines in Rev. unfold arithmetic_ok. rewrite !orb_true_iff.
  destruct (constant rc h t x n p ltac:(intros ->; discriminate) Mul Lines) as [Direct|Stage].
  - left. left. right. unfold staged,swapped. rewrite Comm,Direct. destruct (same_lines _ _); easy.
  - left. right. unfold reversed_stage. rewrite Comm,Stage. destruct (same_lines _ _); easy.
Qed.

Lemma third rc h t x y p q l : triple h t None p q = Some l -> core rc h t x y None = [l] ->
  arithmetic_ok rc h t x y p q = true.
Proof.
  intros Form Lines. unfold arithmetic_ok. rewrite !orb_true_iff. left. left. left. right.
  unfold three. rewrite Form. destruct (same_lines _ _); easy.
Qed.

Local Ltac emit := match goal with h : bool |- _ => destruct h end; cbn [core operator arguments operation rint_op_into int_class
  class_half radd_into rsub_into rmul_into ralu_comm_into andb target_full target_low].

Lemma temporaries rc h t a b p q : bounded rc -> t <> Calc Opposite ->
  locate rc (Tmp a) = Some p -> locate rc (Tmp b) = Some q ->
  arithmetic_ok rc h t (Tmp a) (Tmp b) p q = true.
Proof.
  intros Bounds Bin A B.
  assert (Direct : core rc h t (Tmp a) (Tmp b) None = plain rc h t (Tmp a) (Tmp b) ->
      arithmetic_ok rc h t (Tmp a) (Tmp b) p q = true).
  { intro E. unfold arithmetic_ok. rewrite (temp _ _ _ _ _ _ Bounds Bin B E). reflexivity. }
  destruct t as [|[]]; try contradiction; try solve [apply Direct; emit; reflexivity].
  destruct (nm_find a (rc_reg rc)) as [r|] eqn:R; [|apply Direct; emit; now rewrite R].
  destruct (nm_find b (rc_reg rc)) as [s|] eqn:S; [|apply Direct; emit; now rewrite R,S].
  cbn [locate] in A,B. rewrite R in A. rewrite S in B. injection A as <-. injection B as <-.
  eapply third; [reflexivity|].
  assert (U : String.eqb (hreg64 r) "rax" = false) by (destruct r; reflexivity).
  assert (V : String.eqb (hreg64 s) "rax" = false) by (destruct s; reflexivity).
  emit; now rewrite R,S,U,V.
Qed.

(** An immediate displacement of zero makes an addition or subtraction
    disappear. For subtraction we test the negated literal, since that
    is the displacement the emitter puts in the address. *)
Lemma zero h n : integer_immediate h n = Some 0 -> wrap (width h) n = 0.
Proof.
  intro I. pose proof (RegsProof.imm32_congruent _ _ _ I) as Eq. destruct h; symmetry; exact Eq.
Qed.

Lemma addition rc h a n p : locate rc (Tmp a) = Some p ->
  arithmetic_ok rc h Plus (Tmp a) (Const n) p (Literal n) = true /\
  arithmetic_ok rc h Plus (Const n) (Tmp a) (Literal n) p = true.
Proof.
  intro A. assert (Normal :
    core rc h Plus (Tmp a) (Const n) None = plain rc h Plus (Tmp a) (Const n) ->
    core rc h Plus (Const n) (Tmp a) None = plain rc h Plus (Tmp a) (Const n) ->
    arithmetic_ok rc h Plus (Tmp a) (Const n) p (Literal n) = true /\
    arithmetic_ok rc h Plus (Const n) (Tmp a) (Literal n) p = true).
  { intros X Y. split; [apply literal_right|apply literal_left]; auto; discriminate. }
  destruct (nm_find a (rc_reg rc)) as [r|] eqn:R; [|apply Normal; emit; now rewrite R].
  destruct (integer_immediate h n) as [iv|] eqn:I; [|apply Normal; emit; now rewrite R,I].
  destruct (iv =? 0) eqn:Z.
  - apply Z.eqb_eq in Z. subst iv.
    destruct (SelectPairChecks.zero_register _ _ _ _ _ R (zero _ _ I)) as [X [Y _]].
    destruct h; (split; [exact (X _ _ A eq_refl)|exact (Y _ _ eq_refl A)]).
  - cbn [locate] in A. rewrite R in A. injection A as <-.
    assert (U : String.eqb (hreg64 r) "rax" = false) by (destruct r; reflexivity).
    split; (eapply third; [cbn [triple]; rewrite I; reflexivity|emit; now rewrite R,I,Z,U]).
Qed.

Lemma subtraction rc h a n p : locate rc (Tmp a) = Some p ->
  arithmetic_ok rc h (Calc Minus) (Tmp a) (Const n) p (Literal n) = true.
Proof.
  intro A. destruct (nm_find a (rc_reg rc)) as [r|] eqn:R.
  2: { apply literal_right; [discriminate|discriminate|emit; now rewrite R]. }
  assert (U : String.eqb (hreg64 r) "rax" = false) by (destruct r; reflexivity).
  destruct (integer_immediate h (-n)) as [iv|] eqn:I.
  2: { apply literal_right; [discriminate|discriminate|]. emit; rewrite R,U,I; unfold plain;
       cbn [direct_src_operand int_class]; destruct (integer_immediate _ n); reflexivity. }
  destruct (iv =? 0) eqn:Z.
  - apply Z.eqb_eq in Z. subst iv.
    assert (Zero : wrap (width h) n = 0).
    { replace n with (- -n) by ring. rewrite <- wrap_opp,(zero _ _ I). destruct h; reflexivity. }
    destruct (SelectPairChecks.zero_register _ _ _ _ _ R Zero) as [_ [_ Sub]].
    destruct h; exact (Sub _ _ A eq_refl).
  - cbn [locate] in A. rewrite R in A. injection A as <-.
    eapply third; [cbn [triple]; rewrite I; reflexivity|emit; now rewrite R,U,I,Z].
Qed.

Lemma product rc h a n p : bounded rc -> locate rc (Tmp a) = Some p ->
  arithmetic_ok rc h (Calc Product) (Tmp a) (Const n) p (Literal n) = true /\
  arithmetic_ok rc h (Calc Product) (Const n) (Tmp a) (Literal n) p = true.
Proof.
  intros Bounds A. destruct (integer_immediate h n) as [iv|] eqn:I.
  2: { split; [apply literal_right|apply literal_left]; try discriminate; try reflexivity;
       try solve [intros; exact I]; emit; now rewrite I. }
  cbn [locate] in A. destruct (nm_find a (rc_reg rc)) as [r|] eqn:R.
  - injection A as <-. split; (eapply third; [cbn [triple]; rewrite I; reflexivity|emit; now rewrite I,R]).
  - destruct (slot _ _) as [d|] eqn:S; [|discriminate]. injection A as <-.
    pose proof (Bounds a d S) as Fit. split; (eapply third;
      [cbn [triple]; rewrite Fit,I; reflexivity|emit; rewrite I,R; unfold with_slot; now rewrite S]).
Qed.

(** The two-literal product is the only binary form that needs the
    encoder to rule out an instruction. All other forms need only a
    signed displacement for every spill. *)
Lemma binary rc h t x y p q : bounded rc -> t <> Calc Opposite ->
  (forall n m, t = Calc Product -> x = Const n -> y = Const m ->
    SelectPairChecks.remaining rc (int_class h) Mul [Const n;Const m]) ->
  locate rc x = Some p -> locate rc y = Some q -> arithmetic_ok rc h t x y p q = true.
Proof.
  intros Bounds Bin Both A B. destruct x as [a|n|],y as [b|m|]; try discriminate.
  - now apply temporaries.
  - injection B as <-. destruct t as [|[]]; try contradiction;
      try solve [apply literal_right; [discriminate|discriminate|emit; reflexivity]].
    + exact (proj1 (addition _ h _ m _ A)).
    + now apply subtraction.
    + exact (proj1 (product _ h _ m _ Bounds A)).
  - injection A as <-. destruct t as [|[]]; try contradiction;
      try solve [apply literal_left; [reflexivity|discriminate|emit; reflexivity|emit; reflexivity]].
    + exact (proj2 (addition _ h _ n _ B)).
    + unfold arithmetic_ok. repeat (apply orb_true_iff; left).
      apply temp; [exact Bounds|discriminate|exact B|emit; reflexivity].
    + exact (proj2 (product _ h _ n _ Bounds B)).
  - injection B as <-. destruct t as [|[]]; try contradiction;
      try solve [apply literal_right; [discriminate|discriminate|emit; reflexivity]].
    specialize (Both n m eq_refl eq_refl eq_refl). destruct h; exact (Both _ _ A eq_refl).
Qed.

(** Validation rules out a negation with two arguments. We recover the
    original binding from the fused suffix, since neither intermediate
    result needs a location in the allocated block. *)
Theorem remaining md os pad obj i f pl rc b eb q k o args cc ck y t u :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  nth_error md i = Some (IFunc f) -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  nth_error (allocated_blocks pl) b = Some eb ->
  eb_jump eb = EJumpLetCmp q k o args cc ck y t u ->
  SelectPairChecks.remaining rc k o args.
Proof.
  intros V Built Enc At Low C B Jump. pose proof (nth_error_In _ _ At) as M.
  assert (Width : k = W \/ k = L).
  { pose proof (nth_error_In _ _ B) as Block. rewrite Amd64EmitAllocation.allocated_blocks_map in Block.
    apply in_map_iff in Block as (pb & Eq & _). rewrite <- Eq in Jump.
    destruct (SelectPairChecks.selection _ _ _ _ _ _ _ _ _ _ _ Jump) as [Widths _].
    destruct k,ck; discriminate || auto. }
  destruct args as [|x [|z [|w rest]]]; try exact I.
  assert (Unary : o <> Neg).
  { intro Eq. subst o. destruct (SelectFusedChecks.missing _ _ _ _ _ _ V M Low B) as (src & gs & Pos & Al & Lost).
    destruct (pair_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ Al Jump) as (d & _ & End).
    rewrite End in Lost. destruct (Lost q k Neg [x;z] Width ltac:(now left)) as [First _].
    pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V M
      (nth_error_In _ _ Pos)))) _ First) as Check.
    destruct Width as [->| ->]; discriminate Check. }
  assert (Bounds : bounded rc).
  { intros n off S. pose proof (SelectPollLayout.ready _ _ _ _ _ V M Low C) as Ready.
    pose proof (Amd64EmitFrame.base_bounds _ _ Ready) as Base.
    destruct (Amd64EmitFrame.word_bounds _ _ Ready _ _ S) as [Word _].
    pose proof (SelectFrameEncoding.module_bound _ _ _ _ _ _ _ Built Enc M Low C) as Fit.
    unfold SelectRep.depth in Fit. rewrite fits_signed_iff in Fit |- *.
    change (size_modulus S32 / 2) with 2147483648 in *. lia. }
  unfold SelectPairChecks.remaining. destruct (math_op o) as [op|] eqn:Op; [|exact I].
  intros p r X Z. apply binary; try assumption.
  - intro Eq. subst op. destruct o; discriminate || contradiction.
  - intros n m E F G. subst op x z. assert (O : o = Mul) by (destruct o; discriminate || reflexivity).
    subst o. destruct Width as [->| ->]; (eapply SelectPairEncoding.literal_product;
      [exact Built|exact Enc|exact At|exact Low|exact C|exact B|exact Jump]).
Qed.

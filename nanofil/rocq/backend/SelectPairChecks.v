(** A branch can absorb the arithmetic that produces the left operand
    of a comparison. The right operand and every input to the arithmetic
    still need machine homes. Neither intermediate result does. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Located LocatedAllocation SelectDriver
  SelectFused SelectOperands SelectFamilies SelectFusedChecks SelectSpill SelectCompare Amd64Word SelectMoves.
From Backend Require SelectPair SelectCount SelectHomes SelectJumpInput LocatedBindings SelectMemoryALU SelectShortcut SelectStaged.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma selection reads pb q h o args c k y t u :
  eb_jump (build_eblock reads pb) = EJumpLetCmp q h o args c k y t u ->
  let_cmp_class_ok h k = true /\ simple_int_op o h = true /\ name_reads q reads = 1 /\
  exists d i j, name_reads d reads = 1 /\ pb_jump pb = PJump (JBranch (Tmp d) t u) /\
    build_einsts_rev reads 0 (pb_insts pb) [] =
      EPlain i (PInst (FPlain (Let d W (Cmp c k) [Tmp q;y]))) ::
      EPlain j (PInst (FPlain (Let q h o args))) :: rev (eb_insts (build_eblock reads pb)).
Proof.
  unfold build_eblock. generalize (build_einsts_rev reads 0 (pb_insts pb) []).
  generalize (pb_jump pb). intros jump back J.
  repeat match type of J with
  | eb_jump (if ?a && ?b then _ else _) = _ => destruct (a && b) eqn:?
  | eb_jump (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection J as <- <- <- <- <- <- <- <- <-.
  repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | H : name_eqb _ _ = true |- _ => apply term_eqb_eq in H; subst
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  end. cbn [eb_insts]. unfold rev'. rewrite <- rev_alt, rev_involutive. eauto 10.
Qed.

(** The usual read budget charges at most once per instruction. When
    the comparison mentions the same name twice, the actual counter
    increments twice. This excludes a hidden right operand. *)
Lemma twice n p ps m : In p ps -> pinst_uses p = [n;n] ->
  name_reads n m + 2 <= name_reads n (count_pinsts_reads ps m).
Proof.
  revert m. induction ps as [|a ps IH]; intros m I Uses; [contradiction|].
  cbn [count_pinsts_reads]. destruct I as [->|I].
  - rewrite Uses. eapply Z.le_trans; [|apply inst_count]. cbn [bump_names_count].
    rewrite !bump, cost_use by now left. pose proof (total_nonnegative n pinst_uses ps). lia.
  - specialize (IH (bump_names_count (pinst_uses a) m) I Uses).
    pose proof (bumps n (pinst_uses a) m). pose proof (cost_nonnegative n (pinst_uses a)). lia.
Qed.

Lemma inputs pl eb q h o args c k y t u n : In eb (allocated_blocks pl) ->
  eb_jump eb = EJumpLetCmp q h o args c k y t u -> In n (value_temps args) \/ y = Tmp n -> paid pl n.
Proof.
  rewrite allocated_blocks_map. set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  intros B J Use. apply in_map_iff in B as (pb & <- & P).
  destruct (selection _ _ _ _ _ _ _ _ _ _ _ J) as (_ & _ & Q & d & i & j & Once & Jump & Body).
  destruct (expanded n reads (pb_insts pb) 0 []) as (es & Run & Back & Size & Gone).
  rewrite app_nil_r,Body in Run. subst es.
  pose proof (Back i (PInst (FPlain (Let d W (Cmp c k) [Tmp q;y]))) ltac:(now left)) as CmpIn.
  split.
  - destruct Use as [I| ->].
    + exists pb,(Let q h o args). split; [exact P|]. split; [apply (Back j); right; now left|exact I].
    + exists pb,(Let d W (Cmp c k) [Tmp q;Tmp n]). split; [exact P|]. split; [exact CmpIn|right; now left].
  - apply (charge pl pb n P). fold reads. intro m. pose proof (phi_count n (pb_phis pb) m).
    pose proof (inst_count n (pb_insts pb) (count_phis_reads (pb_phis pb) m)).
    pose proof (bumps n (pjump_uses (pb_jump pb)) (count_pinsts_reads (pb_insts pb) (count_phis_reads (pb_phis pb) m))) as Pay.
    rewrite Jump in Pay. pose proof (cost_nonnegative n (pjump_uses (PJump (JBranch (Tmp d) t u)))).
    pose proof (total_nonnegative n plain_uses (rev (eb_insts (build_eblock reads pb)))).
    cbn [total plain_uses pinst_uses finst_uses inst_uses] in Size,Gone.
    pose proof (cost_nonnegative n (value_temps args)). pose proof (cost_nonnegative n (value_temps [Tmp q;y])).
    assert (One : 1 <= cost n (value_temps [Tmp q;y]) + cost n (value_temps args)).
    { destruct Use as [I| ->]; [rewrite (cost_use n _ I)|rewrite cost_use by (right; now left)]; lia. }
    cbn [plan_read_counts_acc]. rewrite Jump. split; [lia|].
    intro D. destruct (Gone D) as [[Eq|[Eq|I]]|Lost]; [| |left|right; lia].
    + cbn in Eq. subst d. right. rewrite cost_use in Pay by now left. split; lia.
    + cbn in Eq. subst q. right. split; [exact Q|]. destruct Use as [I| ->].
      * rewrite (cost_use n _ I),cost_use in Size by now left. lia.
      * pose proof (twice n _ _ (count_phis_reads (pb_phis pb) m) CmpIn eq_refl). lia.
    + apply in_flat_map in I as (e & I & R). apply in_flat_map. exists e. now rewrite in_rev.
Qed.

(** ## The arithmetic makes no calls

    The emitter may rearrange the operands or use an address calculation.
    None of these choices adds a call before the comparison. The branch
    itself uses the same poll paths as a comparison without arithmetic. *)
Local Definition quiet := uninterrupted SelectExternal.runtime_name.

Local Ltac lines := repeat first
  [ apply SelectFusedChecks.load
  | rewrite forallb_app; apply andb_true_iff; split
  | match goal with
    | |- forallb _ (match ?v with _ => _ end) = _ => destruct v
    | |- forallb _ (with_slot _ _ _) = _ => unfold with_slot
    | |- forallb _ (load_const_reg _ _ _ _) = _ => unfold load_const_reg
    | |- forallb _ (rload_into _ _ _ _ _) = _ => unfold rload_into
    end
  | reflexivity ].

Lemma comm rc m h x y : (m = "add" \/ m = "and" \/ m = "or" \/ m = "xor" \/ m = "imul") ->
  forallb quiet (ralu_comm_into rc m h x y None "rax" "eax") = true.
Proof.
  intro Op. unfold ralu_comm_into. cbn iota zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end;
    cbn iota zeta; lines; destruct Op as [->|[->|[->|[->| ->]]]]; reflexivity.
Qed.

Lemma arithmetic rc o h args : simple_int_op o h = true ->
  forallb quiet (rint_op_into rc o h args None "rax" "eax") = true.
Proof.
  assert (Add : forall half x y, forallb quiet (radd_into rc half x y None "rax" "eax") = true).
  { intros half [] []; unfold radd_into; cbn iota zeta; lines; apply comm; auto. }
  assert (Sub : forall half x y, forallb quiet (rsub_into rc half x y None "rax" "eax") = true).
  { intros half [] []; unfold rsub_into; cbn iota zeta; lines. }
  assert (Mul : forall half x y, forallb quiet (rmul_into rc half x y None "rax" "eax") = true).
  { intros half [] []; unfold rmul_into; cbn iota zeta; lines; apply comm; auto 6. }
  assert (Ext : forall n k x, forallb quiet (rext_into rc n k x "rax" "eax") = true).
  { intros [] [] x; unfold rext_into; cbn [ext_op]; lines. }
  unfold simple_int_op. destruct h; try discriminate; destruct (_ || _); try discriminate; destruct o; try discriminate; intro Simple;
    destruct args as [|x [|y [|z rest]]]; cbn [rint_op_into class_half];
    first [reflexivity|apply Add|apply Sub|apply Mul|apply Ext|apply comm; auto 6|unfold rshift_into; lines|lines].
Qed.

Lemma runtime i f pl rc n eb q h o args c k y t u : eb_jump eb = EJumpLetCmp q h o args c k y t u ->
  simple_int_op o h = true -> runtime_only (Item i f pl rc (Terminator n eb)) = true.
Proof.
  intros J Simple. unfold runtime_only,allowed_calls,emitted. cbn [action context lowered]. rewrite J.
  cbn [rejump_lines]. rewrite !forallb_app. apply andb_true_iff. split; [now apply arithmetic|].
  apply andb_true_iff. split; [apply SelectFusedChecks.compare|apply arms].
Qed.

(** ## Where the emitter finds each input

    The pair checker compares the actual register or slot with the
    placement. The allocator uses the same lookup for both, so a
    non-ghost word input suffices. *)
Lemma physical a r h : word_input a h (Tmp r) = true ->
  SelectPair.physical (placement_of a) (context a) r = true /\ has_temp a r h = true.
Proof.
  unfold word_input,register_input,spilled,SelectPair.physical,locate,placement_of.
  cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc.
  destruct (has_home _ _ _); [|discriminate]. destruct (nm_find _ _) as [hr|].
  - rewrite orb_false_r. intros H. split; [destruct hr; reflexivity|exact H].
  - destruct (slot _ _) as [off|]; [|discriminate]. cbn [option_map SelectHomes.same_home].
    intros H. split; [apply Z.eqb_refl|exact H].
Qed.

Lemma source a half v : integer_source a (SelectCompare.int_class half) v = true ->
  SelectPair.source_ok (placement_of a) (context a) half v = true.
Proof.
  destruct v as [r| |]; [|reflexivity|destruct half; discriminate]. unfold integer_source. rewrite orb_true_iff.
  cbn [SelectPair.source_ok]. intros [Wrd|Long].
  - destruct (physical _ _ _ Wrd) as [H D]. rewrite H,andb_true_l. apply orb_true_iff. now left.
  - destruct half; [|discriminate]. apply andb_true_iff in Long as [_ Wrd].
    destruct (physical _ _ _ Wrd) as [H D]. rewrite H,andb_true_l. apply orb_true_iff. now right.
Qed.

Lemma located pm rc half v : SelectPair.source_ok pm rc half v = true -> exists p, locate rc v = Some p.
Proof.
  destruct v as [r| |]; [|now eexists|discriminate]. cbn [SelectPair.source_ok].
  unfold SelectPair.physical. destruct (locate _ _) as [[]|]; try discriminate; now eexists.
Qed.

(** Only binary arithmetic still needs a check of the emitted sequence.
    A conversion can read a literal, and a shift can reduce to a move. *)
Definition remaining rc h o args : Prop :=
  let half := match h with W => true | _ => false end in
  match args with
  | [x;y] => match SelectMemoryALU.math_op o with
    | Some op => forall p q, locate rc x = Some p -> locate rc y = Some q ->
        SelectPair.arithmetic_ok rc half op x y p q = true
    | None => True end
  | _ => True end.

(** A literal can represent zero even when its high bits are set.
    Subtraction uses the displacement for its negation instead. *)
Lemma zero_immediate half i : wrap (width half) i = 0 -> integer_immediate half i = Some 0.
Proof.
  destruct half; intro Zero.
  - change (i mod two32 = 0) in Zero. unfold integer_immediate.
    rewrite <- Z.add_mod_idemp_l by discriminate. rewrite Zero. reflexivity.
  - change (i mod two64 = 0) in Zero. unfold integer_immediate. rewrite Zero. reflexivity.
Qed.

(** When a temporary occupies a register, the emitter selects a move
    for all three ways to add or subtract zero. A spilled input can
    still take the ordinary arithmetic path. *)
Lemma zero_register rc half n r i : nm_find n (rc_reg rc) = Some r -> wrap (width half) i = 0 ->
  let k := int_class half in
  remaining rc k Add [Tmp n;Const i] /\ remaining rc k Add [Const i;Tmp n] /\ remaining rc k Sub [Tmp n;Const i].
Proof.
  intros Reg Zero k. pose proof (zero_immediate _ _ Zero) as Pos.
  assert (Neg : integer_immediate half (-i) = Some 0).
  { apply zero_immediate. unfold wrap in *. rewrite Z.mod_opp_l_z;
      [reflexivity|pose proof (size_modulus_pos (width half)); lia|exact Zero]. }
  unfold k. destruct half; cbn [remaining int_class SelectMemoryALU.math_op locate]; rewrite Reg;
    repeat split; intros p q P Q; injection P as <-; injection Q as <-;
    unfold SelectPair.arithmetic_ok; apply orb_true_iff; right;
    unfold SelectShortcut.shortcut; rewrite Zero; destruct (SelectMemoryALU.same_lines _ _) as [E|N]; try reflexivity;
    exfalso; apply N; cbn [SelectMemoryALU.core SelectMemoryALU.operator SelectMemoryALU.arguments
      SelectALU.operation rint_op_into int_class class_half radd_into rsub_into]; rewrite Reg,?Pos,?Neg;
    cbn [Z.eqb rload_into]; rewrite Reg; destruct r; reflexivity.
Qed.

Section Products.
Import SelectALU SelectMemoryALU SelectPair.

(** When only the second literal fits, the emitter uses the two-operand
    immediate spelling of imul. The file decoder has no such form. *)
Lemma short_product rc n m iv : integer_immediate false n = None -> integer_immediate false m = Some iv ->
  core rc false (Calc Product) (Const n) (Const m) None =
  rload_into rc (Const n) false "rax" "eax" ++ [ins "imul" "q" [imm iv;reg "rax"]].
Proof.
  intros X Y. cbn [core operator arguments operation rint_op_into int_class class_half rmul_into].
  rewrite X. cbn [ralu_comm_into andb direct_src_operand]. now rewrite Y.
Qed.

(** A fitting first literal gives a three-operand multiply. If neither
    literal fits, the emitter loads both into registers instead. *)
Theorem literal_product rc half n m :
  remaining rc (int_class half) Mul [Const n;Const m] <->
  (integer_immediate half n = None -> integer_immediate half m = None).
Proof.
  transitivity (arithmetic_ok rc half (Calc Product) (Const n) (Const m) (Literal n) (Literal m) = true).
  { split.
    - destruct half; intro H; exact (H _ _ eq_refl eq_refl).
    - destruct half; intros H p q P Q; injection P as <-; injection Q as <-; exact H. }
  destruct (integer_immediate half n) as [iv|] eqn:X.
  - split; [discriminate|]. intros _. unfold arithmetic_ok. apply orb_true_iff. right.
    cbn [SelectShortcut.shortcut]. rewrite X. destruct (same_lines _ _) as [|N]; [reflexivity|].
    exfalso. apply N. destruct half; cbn [core operator arguments operation rint_op_into int_class class_half rmul_into]; now rewrite X.
  - destruct half; [discriminate|]. destruct (integer_immediate false m) as [j|] eqn:Y.
    + split; [|intro H; discriminate (H eq_refl)].
      unfold arithmetic_ok. rewrite !orb_true_iff. intros [[[[H|H]|H]|H]|H].
      * cbn [check_rhs] in H. rewrite Y in H. unfold check_line in H. destruct (same_lines _ _); discriminate.
      * discriminate.
      * destruct (SelectStaged.staged_cases _ _ _ _ _ _ _ _ H) as [(_ & D & _)|(_ & early & _ & E)].
        -- cbn [check_rhs] in D. rewrite X in D. discriminate.
        -- rewrite (short_product rc n m j X Y) in E. unfold SelectStaged.via_count in E.
           apply app_inj_tail in E. discriminate (proj2 E).
      * unfold reversed_stage in H. apply andb_true_iff in H as [_ H].
        destruct (same_lines _ _) as [E|]; [|discriminate]. rewrite (short_product rc n m j X Y) in E.
        cbn [core operator arguments operation rint_op_into int_class class_half rmul_into] in E.
        rewrite Y in E. apply app_inj_tail in E. discriminate (proj2 E).
      * cbn [SelectShortcut.shortcut] in H. rewrite X in H. discriminate.
    + split; [auto|]. intros _. unfold arithmetic_ok. rewrite !orb_true_iff. left. left. right.
      unfold SelectStaged.staged. apply orb_true_iff. right.
      destruct (same_lines _ _); [reflexivity|]. destruct (same_lines _ _) as [|N]; [reflexivity|].
      exfalso. apply N. cbn [core operator arguments operation rint_op_into int_class class_half rmul_into].
      rewrite X. cbn [ralu_comm_into andb direct_src_operand]. rewrite Y. unfold SelectStaged.via_count.
      now rewrite <- app_assoc.
Qed.
End Products.

Lemma negate rc half x p : SelectPair.arithmetic_ok rc half (SelectMemoryALU.Calc SelectALU.Opposite)
  x (Const 0) p (Literal 0) = true.
Proof.
  unfold SelectPair.arithmetic_ok. repeat (apply orb_true_iff; left).
  destruct half; unfold SelectMemoryALU.check_rhs; cbn [integer_immediate];
    unfold SelectMemoryALU.check_line; destruct (SelectMemoryALU.same_lines _ _) as [E|N]; try reflexivity; exfalso; apply N; reflexivity.
Qed.

Lemma operation md f pm rc q h o args : simple_int_op o h = true ->
  valid_inst md (temp_defs f) (Let q h o args) = true -> remaining rc h o args ->
  (forall half x, In x args -> valid_use (temp_defs f) (SelectCompare.int_class half) x = true ->
    SelectPair.source_ok pm rc half x = true) ->
  (forall r, In (Tmp r) args -> valid_use (temp_defs f) P (Tmp r) = true ->
    SelectPair.physical pm rc r = true /\ SelectPair.declares pm r P = true) ->
  SelectPair.prefix_ok pm rc h o args = true.
Proof.
  unfold simple_int_op. destruct h; try discriminate; destruct (_ || _); try discriminate;
    destruct o; try discriminate; destruct args as [|x [|y [|z rest]]]; try discriminate;
    intros _ Check Need Src Ptr; cbn [valid_inst op_arg_classes combine forallb fst snd] in Check;
    repeat rewrite andb_true_iff in Check; cbn [SelectPair.prefix_ok SelectPair.operation_ok SelectCount.chosen_shift SelectMemoryALU.math_op].
  all: try solve [destruct Check as [_ [_ [X [Y _]]]];
    match goal with
    | |- SelectPair.binary_ok _ _ ?half _ _ _ = _ =>
      pose proof (Src half x ltac:(now left) X) as A;
      pose proof (Src half y ltac:(right; now left) Y) as B;
      destruct (located _ _ _ _ A) as [p E]; destruct (located _ _ _ _ B) as [r F];
      unfold SelectPair.binary_ok; rewrite A,B,E,F; exact (Need p r E F)
    | |- SelectPair.source_ok _ _ ?half _ && _ = _ =>
      now rewrite (Src half x ltac:(now left) X),(Src true y ltac:(right; now left) Y)
    end].
  all: try solve [destruct Check as [_ [Len _]]; discriminate].
  all: destruct Check as [Good [_ [X _]]].
  all: try solve [apply Src; [now left|exact X]].
  all: try solve [match goal with |- SelectPair.binary_ok _ _ ?half _ _ _ = _ =>
    pose proof (Src half x ltac:(now left) X) as A; destruct (located _ _ _ _ A) as [p E];
    unfold SelectPair.binary_ok; rewrite A,E; apply negate end].
  all: try solve [match goal with |- context [ext_op ?n _] => destruct n; try solve [destruct Good as [[_ H] _]; discriminate];
    (apply (Src true); [now left|exact X]) end].
  all: destruct x as [r| |]; [|reflexivity|discriminate].
  all: destruct (Ptr r ltac:(now left) X) as [A B]; now rewrite A,B.
Qed.

(** The residual condition cannot reject a prefix that the existing
    checker accepts. In particular, it looks at the locations actually
    chosen for binary arithmetic, not every possible allocation. *)
Lemma necessary pm rc h o args : SelectPair.prefix_ok pm rc h o args = true -> remaining rc h o args.
Proof.
  destruct h; try discriminate; destruct args as [|x [|y [|z rest]]]; try discriminate.
  all: destruct o; cbn [remaining SelectPair.prefix_ok SelectPair.operation_ok SelectCount.chosen_shift
    SelectMemoryALU.math_op]; try discriminate; try solve [intros; exact I].
  all: unfold SelectPair.binary_ok; intros H p q P Q; rewrite P,Q in H; apply andb_true_iff in H; exact (proj2 H).
Qed.

(** The two bindings come from the same source suffix. We recover
    the declarations there and use the plan's read counts only for
    operands that the machine must still load. *)
Theorem checks md sy i f pl rc n eb q h o args c k y t u :
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> nth_error (allocated_blocks pl) n = Some eb ->
  eb_jump eb = EJumpLetCmp q h o args c k y t u ->
  let a := Item i f pl rc (Terminator n eb) in
  (k = W \/ k = L) /\ (exists code, cond_code c = Some code) /\
  hidden_result (placement_of a) (fn_blocks f) n = true /\ runtime_only a = true /\
  Validate.mem (edge_label t) (labels f) = true /\ Validate.mem (edge_label u) (labels f) = true /\
  (remaining rc h o args <-> SelectPair.pair_ok (placement_of a) rc q h o args
    (match k with W => true | _ => false end) y = true).
Proof.
  intros V M Low C B J a. pose proof (nth_error_In _ _ B) as Block.
  assert (Shape : let_cmp_class_ok h k = true /\ simple_int_op o h = true).
  { rewrite allocated_blocks_map in Block. apply in_map_iff in Block as (pb & Eq & _). rewrite <- Eq in J.
    destruct (selection _ _ _ _ _ _ _ _ _ _ _ J) as (Widths & Op & _). now split. }
  destruct Shape as [Widths Op].
  assert (K : k = W \/ k = L) by (destruct h,k; discriminate || auto).
  assert (H : h = W \/ h = L) by (destruct h,k; discriminate || auto).
  destruct (missing _ _ _ _ _ _ V M Low B) as (b & gs & At & Al & Lost).
  destruct (SelectPair.pair_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ Al J) as (d & Branch & End).
  rewrite End in Lost. destruct (Lost q h o args H ltac:(now left)) as [First Gone].
  destruct (Lost d W (Cmp c k) [Tmp q;y] (or_introl eq_refl) ltac:(right; now left)) as [Second Absent].
  destruct (comparison md i f pl rc n eb c k (Tmp q) y t u V M b d K At Branch Second Absent)
    as (Code & Hidden & _ & Y & Yes & No).
  split; [exact K|]. split; [exact Code|]. split; [exact Hidden|].
  split; [exact (runtime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J Op)|]. split; [exact Yes|]. split; [exact No|].
  split.
  2: { unfold SelectPair.pair_ok. rewrite !andb_true_iff. intros [[_ Prefix] _]. now apply (necessary _ _ _ _ _ Prefix). }
  intro Need. pose proof (nth_error_In _ _ At) as Here.
  destruct (ghost i f pl rc n eb _ _ _ _ _ Here First Gone) as [Home Decl]. fold a in Home,Decl.
  unfold SelectPair.pair_ok. rewrite Home. cbn [SelectHomes.same_home]. rewrite (proj2 (name_eqb_true _ _) eq_refl).
  change (has_temp a q h = true) in Decl. unfold has_temp in Decl. unfold SelectPair.declares. rewrite Decl.
  cbn [Bool.eqb andb]. apply andb_true_iff. split.
  - pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V M Here))) _ First) as Check.
    apply (operation md f _ _ _ _ _ _ Op Check Need).
    + intros half x I Test. apply (source a). apply (operand md sy i f pl rc n eb _ V M Low C x); [destruct half; auto| |exact Test].
      intros r Eq. subst x. apply (inputs _ _ _ _ _ _ _ _ _ _ _ r Block J). left.
      apply in_flat_map. exists (Tmp r). split; [exact I|now left].
    + intros r I Test. unfold valid_use in Test. destruct (lookup _ _) as [kind|] eqn:E; [|discriminate].
      destruct kind; try discriminate. destruct (lookup_some_in _ _ _ _ E) as (s & Name & Def).
      apply name_eqb_true in Name. subst s.
      assert (Paid : paid pl r).
      { apply (inputs _ _ _ _ _ _ _ _ _ _ _ r Block J). left. apply in_flat_map. exists (Tmp r). split; [exact I|now left]. }
      pose proof (material _ _ _ r P Low Paid (LocatedBindings.inventory_in _ _ Def) eq_refl) as Kept.
      exact (physical a r P (proj1 (SelectJumpInput.home md sy a V M Low C _ _ Def eq_refl Kept))).
  - apply (source a). pose proof (operand md sy i f pl rc n eb k V M Low C y K
      (fun r E => inputs _ _ _ _ _ _ _ _ _ _ _ r Block J (or_intror E)) Y) as Read.
    destruct K as [->| ->]; exact Read.
Qed.

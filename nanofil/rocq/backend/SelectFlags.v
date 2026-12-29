(** An integer comparison can read either operand from a spill slot.
    The compiler loads the left operand into RAX but can read the
    right operand directly from memory. We check both reads against
    the current frame and relate the processor flags to the IR test. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located LocatedAllocation
  LocatedTyped Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectInv
  SelectLet SelectCompare SelectALU SelectSpill SelectScratch Amd64EmitEffective Amd64AuditArithmetic.
From Backend Require RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition left_name half (left : option hreg) := match left with
  | Some r => hreg_at r half | None => reg_name "a" half end.

Definition comparison_result u half cc x y v := unchanged u v RAX /\
  cond_bit cc (int_class half) x y = Some (flag_bit cc v).

Lemma tested_flags u v half cc suffix x y h : cond_code cc = Some suffix -> unchanged u v RAX ->
  wrap (width half) x = x -> wrap (width half) y = y ->
  comparison_result u half cc x y (set_flags h (binary_flags BCmp (width half) x y) v).
Proof.
  intros Code Keep X Y. split; [exact Keep|]. apply (compare_bit half cc suffix x y h v Code).
  - rewrite <- X. apply wrap_range.
  - rewrite <- Y. apply wrap_range.
Qed.

Section Flags.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma compare_source u v half cc suffix left arg src :
  let z := width half in let r := target_reg left in
  let line := ins "cmp" (class_suffix half) [arg;reg (left_name half left)] in
  cond_code cc = Some suffix -> unchanged u v RAX ->
  audit_decode line = Some (Ordinary (IBinary BCmp z src r)) ->
  trace a c lo l [line] v (comparison_result u half cc (get_reg z r v) (source_value z src v)).
Proof.
  intros z r line Code Keep Decode. apply trace_register. split; [reflexivity|].
  exists (fun h w => set_flags h (binary_flags BCmp z (get_reg z r w) (source_value z src w)) w). split.
  - apply ordinary_register with (i:=IBinary BCmp z src r); try reflexivity; try exact Decode.
    destruct arg,half; reflexivity.
  - intro h. apply (tested_flags _ _ _ _ _ _ _ _ Code Keep); [apply wrap_wrap|destruct src; apply wrap_wrap].
Qed.

Lemma compare_slot u v rc entry half cc suffix left off :
  let z := width half in let r := target_reg left in
  let line := ins "cmp" (class_suffix half) [mem (-off) "rbp";reg (left_name half left)] in
  cond_code cc = Some suffix -> unchanged u v RAX -> slot_access rc c entry (lc_mem l) v off z Read ->
  trace a c lo l [line] v (comparison_result u half cc (get_reg z r v) (read_input z (FromSlot off) v)).
Proof.
  intros z r line Code Keep ([_ Slot] & _ & Addr & Access & Own).
  assert (Decode : audit_decode line = Some (CompareMemory (RegisterLeft z r) (mkAddress RBP (-off)))).
  { pose proof (slot_disp _ _ _ _ Slot) as Fit. unfold line,z,r. destruct half,left as [[]|];
      lazy -[fits_signed Z.opp]; now rewrite Fit. }
  assert (Extra : extra_decode line = None) by (destruct half; reflexivity).
  assert (Normal : helper_form line = line) by reflexivity.
  assert (Call : local_call code line = None) by reflexivity.
  assert (Ret : is_ret line = false) by reflexivity.
  split.
  - exists (Basic (CompareMemory (RegisterLeft z r) (mkAddress RBP (-off)))). split.
    + unfold file_decode. now rewrite Call,Extra,Normal,Decode.
    + intros p n need E. rewrite file_attempted_basic in E. cbn [attempted touches compare_size] in E.
      rewrite Addr in E. injection E as <- <- <-. now left.
  - intros h pc. eexists. split.
    + unfold file_step. rewrite Call,Extra,Normal,Ret.
      rewrite (comparison_step rt h _ _ _ _ _ Decode),Addr. cbn zeta. rewrite Access. reflexivity.
    + apply (tested_flags _ _ _ _ _ _ _ _ Code Keep); [apply wrap_wrap|apply input_range].
Qed.

Lemma right_trace rc half cc suffix left y q u v :
  let z := width half in cond_code cc = Some suffix -> unchanged u v RAX ->
  locate rc y = Some q -> allowed rc c (lc_mem l) v z q ->
  trace a c lo l (rcompare_with_reg rc half (left_name half left) y) v
    (comparison_result u half cc (get_reg z (target_reg left) v) (read_input z q v)).
Proof.
  intros z Code Keep Loc Access. unfold rcompare_with_reg,direct_src_operand. pose proof Loc as E. unfold locate in E.
  destruct y as [n|n|]; try discriminate.
  - destruct (nm_find n _) as [reg|].
    + injection E as <-. refine (compare_source u v half cc suffix left (Layout.reg (hreg_at reg half)) (SReg (home_register reg)) Code Keep _).
      destruct half,left as [[]|],reg; reflexivity.
    + destruct (slot _ _) as [off|]; try discriminate. injection E as <-. destruct Access as [entry Slot].
      exact (compare_slot u v rc entry half cc suffix left off Code Keep Slot).
  - injection E as <-. destruct (integer_immediate half n) as [iv|] eqn:Imm.
    + assert (Same : read_input z (Literal n) v = source_value z (SImm iv) v).
      { symmetry. pose proof (RegsProof.imm32_congruent half n iv Imm) as H. unfold z. destruct half; exact H. }
      rewrite Same. apply (compare_source u v half cc suffix left (imm iv) (SImm iv) Code Keep).
      pose proof (displacement_fits half iv (selected_displacement half n iv Imm)) as Fit.
      destruct half,left as [[]|]; unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite Fit.
    + set (w := set_reg S64 RCX (read_input z (Literal n) v) v).
      eapply trace_app with (mid:=eq w).
      { eapply trace_move; [exact (stage_operand a c lo l rc (Const n) _ half "c" RCX v Loc Access (or_intror (conj eq_refl eq_refl)))|reflexivity]. }
      intros w' <-. assert (Left : get_reg z (target_reg left) w = get_reg z (target_reg left) v).
      { apply get_set_reg_other. destruct left as [[]|]; discriminate. }
      assert (Right : source_value z (SReg RCX) w = read_input z (Literal n) v).
      { unfold w. cbn [source_value]. rewrite get_set_reg_same by (unfold z; destruct half; cbn; lia). apply input_range. }
      rewrite <- Left, <- Right. apply (compare_source u w half cc suffix left (reg (reg_name "c" half)) (SReg RCX) Code).
      * destruct Keep as (Bytes & Map & Other). split; [exact Bytes|]. split; [exact Map|].
        intros r Obs Ne. rewrite <- (Other r Obs Ne). apply get_set_reg_other.
        destruct Obs as [->|[->|[hr ->]]]; [discriminate|discriminate|destruct hr; discriminate].
      * destruct half,left as [[]|]; reflexivity.
Qed.

(** A branch tests the flags directly. A comparison that produces a
    word uses the same flags to write zero or one to the low byte. *)
Lemma flags_trace rc half cc suffix x y p q u :
  let z := width half in cond_code cc = Some suffix -> locate rc x = Some p -> locate rc y = Some q ->
  allowed rc c (lc_mem l) u z p -> allowed rc c (lc_mem l) u z q ->
  trace a c lo l (rcompare_flags rc (int_class half) x y) u
    (comparison_result u half cc (read_input z p u) (read_input z q u)).
Proof.
  intros z Code X Y Left Right.
  assert (Staged : trace a c lo l (rload rc x (int_class half) "a" ++ rcompare_with_reg rc half (left_name half None) y) u
    (comparison_result u half cc (read_input z p u) (read_input z q u))).
  { set (v := set_reg S64 RAX (read_input z p u) u).
    eapply trace_app with (mid:=eq v).
    { eapply trace_move; [exact (stage_operand a c lo l rc x p half "a" RAX u X Left (or_introl (conj eq_refl eq_refl)))|reflexivity]. }
    intros w <-. destruct (after_stage rc c (lc_mem l) u z q RAX (read_input z p u) (or_introl eq_refl) Right) as [Access Same].
    assert (Value : get_reg z RAX v = read_input z p u).
    { unfold v. rewrite get_set_reg_same by (unfold z; destruct half; cbn; lia). apply input_range. }
    assert (Keep : unchanged u v RAX) by (split; [reflexivity|]; split; [reflexivity|]; intros; now apply get_set_reg_other).
    pose proof (right_trace rc half cc suffix None y q u v Code Keep Y Access) as Run.
    cbn [target_reg] in Run. fold z v in Run. fold v in Same. now rewrite Value,Same in Run. }
  unfold locate in X. destruct x as [n|n|]; try discriminate.
  - destruct (nm_find n _) as [r|] eqn:Reg.
    + injection X as <-. pose proof (right_trace rc half cc suffix (Some r) y q u u Code
        (conj eq_refl (conj eq_refl (fun _ _ _ => eq_refl))) Y Right) as Run.
      destruct half; cbn [int_class rcompare_flags]; rewrite Reg; exact Run.
    + destruct half; cbn [int_class rcompare_flags]; rewrite Reg; exact Staged.
  - destruct half; exact Staged.
Qed.
End Flags.

(** A long shift still reads a word count. We check each operand
    separately against its home in the private [[frame]], including
    the operands of comparisons, extensions and division. *)
From Backend Require BufferedFrame BufferedCut BufferedAdvance FixedPublic FixedSender.
From Backend Require BufferedOrigin.
From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditCompiler Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectDriver SelectInv SelectCompare Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet SelectALU
  SelectSpill SelectScratch.
From Backend Require Import SelectRouting.
From Backend Require Import Amd64Memory Amd64AuditDecodeProof Amd64AuditEffect Amd64Division
  Amd64DivisionCode Amd64DivisionStep Amd64Total SelectCount SelectFlags SelectExtend SelectPredicate SelectWiden SelectDivide.
From Backend Require Import RootLet.
From Backend Require Import BufferedLet.
From Backend Require Import BufferedSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem run_shift_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_shift.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & x & y & p & q & -> & -> & -> & _).
    destruct half,kind; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & x & y & p & q & -> & -> & -> & _).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,shift_lines. apply Forall_app. split.
    + apply shift_form.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & x & y & p & q & -> & -> & -> & Loc & X & Y & Active).
    specialize (Input [int_class half;W]).
    assert (Classes : op_arg_classes (shift_op kind) (int_class half) = Some [int_class half;W]) by (destruct kind; reflexivity).
    assert (K : int_class half = W \/ int_class half = L) by (destruct half; auto).
    destruct (operand_value rc x p ge pm st c entry m u half X) as [Left A].
    { intros n E. subst x. exact (Input n _ Classes (or_introl eq_refl) (or_introl K)). }
    destruct (operand_value rc y q ge pm st c entry m u true Y) as [Right B].
    { intros n E. subst y. exact (Input n W Classes (or_intror (or_introl eq_refl)) (or_introl (or_introl eq_refl))). }
    destruct (shift_trace a c lo (cursor f st locals cs b (Let d (int_class half) (shift_op kind) [x;y]::locs ++ rest) j m fuel)
      rc kind half x y p q (nm_find d (rc_reg rc)) u X Y Active Left Right) as [Nonempty Run].
    cbn zeta. rewrite shift_lines. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u _ _
      Skip Plan Context (or_introl K) Member Unique (Home Loc) _ _ Nonempty Run).
    + replace (integer_size (int_class half)) with (width half) by (destruct half; reflexivity).
      apply shift_range; [apply input_range|apply count_small].
    + unfold pm,lo in *. destruct kind,half;
        cbn -[value_x view lo_place read_input] in A,B |- *; rewrite A,B; reflexivity.
Qed.

Theorem run_predicate_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md os a ge result route fam_predicate.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md os a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (predicate_shape _ _ _ _ _ Ok) as (half & cc & suffix & x & y & p & q & -> & -> & -> & _).
    destruct half; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (predicate_shape _ _ _ _ _ Ok) as (half & cc & suffix & x & y & p & q & -> & -> & -> & Code & _).
    split; [left; now left|]. apply no_resumes. unfold emitted. rewrite Act,(predicate_code _ _ _ _ _ _ _ _ _ Code).
    rewrite !Forall_app. split.
    + split; [apply predicate_form|destruct cc; try discriminate; injection Code as <-; repeat constructor].
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Ctx Member Unique Home Input.
    destruct (predicate_shape _ _ _ _ _ Ok) as (half & cc & suffix & x & y & p & q & -> & -> & -> & Code & X & Y & Dest).
    pose (k := int_class half). set (z := width half).
    assert (K : scalar_class k) by (left; unfold k; destruct half; auto).
    assert (Classes : op_arg_classes (Cmp cc k) W = Some [k;k]) by reflexivity.
    destruct (operand_value rc x p ge pm st c entry m u half X) as [Left A].
    { intros n E. subst x. exact (Input _ n k Classes (or_introl eq_refl) K). }
    destruct (operand_value rc y q ge pm st c entry m u half Y) as [Right B].
    { intros n E. subst y. exact (Input _ n k Classes (or_intror (or_introl eq_refl)) K). }
    pose proof (compare_bit half cc suffix (read_input z p u) (read_input z q u) (fun _ => false) u Code
      ltac:(rewrite <- (input_range z p u); apply wrap_range) ltac:(rewrite <- (input_range z q u); apply wrap_range)) as Bit.
    cbn zeta in Bit.
    match type of Bit with context [if ?test then _ else _] => set (bit := if test then 1 else 0) in Bit end.
    cbn zeta. rewrite (predicate_code _ _ _ _ _ _ _ _ _ Code).
    assert (NE : rcompare_flags rc k x y ++ bit_lines suffix (nm_find d (rc_reg rc)) <> []).
    { intro Empty. apply app_eq_nil in Empty as [_ Bad]. discriminate. }
    split; [intro E; apply app_eq_nil in E; exact (NE (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d W _ _ u bit _
      Skip Plan Ctx (or_introl (or_introl eq_refl)) Member Unique (Home Dest) _ _ NE _).
    + unfold bit. destruct (condition_holds _ _); reflexivity.
    + unfold pm,lo in A,B. unfold z in Bit. destruct half;
        cbn -[value_x view lo_place read_input cond_bit] in A,B,Bit |- *; rewrite A,B;
        cbn -[cond_bit read_input]; rewrite Bit; reflexivity.
    + eapply trace_app; [eapply flags_trace; [exact Code|exact X|exact Y|exact Left|exact Right]|].
      intros v [Same Value]. unfold z in Bit. rewrite Bit in Value. injection Value as ->. apply trace_register.
      exact (bit_sequence a cc suffix _ u v Code Same).
Qed.

Theorem run_widen_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md os a ge result route fam_widen.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md os a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k o args Ok.
    destruct (widen_shape _ _ _ _ _ Ok) as (half & t & n & src & op & suf & to_a & -> & -> & -> & _).
    destruct half; reflexivity. }
  - intros x ord eb off idx d k o args Act Ok.
    destruct (widen_shape _ _ _ _ _ Ok) as (half & t & n & src & op & suf & to_a & -> & -> & -> & Form & _).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,widen_code,Forall_app. split.
    + unfold rext_into. rewrite Form. destruct (nm_find n _); [|apply Forall_app; split; [apply (stage_form _ _ _ true)|]];
        destruct t,half; try discriminate; injection Form as <- <- <-; repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Ctx Member Unique Home Input.
    destruct (widen_shape _ _ _ _ _ Ok) as (half & t & n & src & op & suf & to_a & -> & -> & -> & Form & Loc & Dest).
    destruct (operand_value rc (Tmp n) src ge pm st c entry m u true Loc) as [Access Value].
    { intros q E. injection E as <-. exact (Input [W] n W eq_refl (or_introl eq_refl) (or_introl (or_introl eq_refl))). }
    destruct (widen_trace a c lo (cursor f st locals cs b (Let d (int_class half) (Ext t) [Tmp n]::locs ++ rest) j m fuel)
      rc t half op suf to_a n src (nm_find d (rc_reg rc)) u Form Loc Access) as [NE Run].
    cbn zeta. rewrite widen_code. split; [intro E; apply app_eq_nil in E; exact (NE (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u _ _
      Skip Plan Ctx (or_introl _) Member Unique (Home Dest) _ _ NE Run).
    + destruct half; auto.
    + destruct half; apply wrap_wrap.
    + unfold pm,lo in Value. destruct half; cbn -[value_x view lo_place read_input] in Value |- *; rewrite Value; reflexivity.
Qed.

Theorem run_divide_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_divide.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (divide_shape _ _ _ _ _ Ok) as (half & sg & rem & x & y & p & q & -> & -> & -> & _).
    destruct half,sg,rem; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (divide_shape _ _ _ _ _ Ok) as (half & sg & rem & x & y & p & q & -> & -> & -> & _).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,divide_lines.
    unfold divide_core. repeat rewrite Forall_app. repeat split; try apply stage_form.
    + destruct sg,rem,half; repeat constructor.
    + destruct (nm_find d _); repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (divide_shape _ _ _ _ _ Ok) as (half & sg & rem & x & y & p & q & -> & -> & -> & Loc & X & Y).
    specialize (Input [int_class half;int_class half]).
    assert (Classes : op_arg_classes (division_op sg rem) (int_class half) = Some [int_class half;int_class half])
      by (destruct sg,rem,half; reflexivity).
    assert (K : int_class half = W \/ int_class half = L) by (destruct half; auto).
    destruct (operand_value rc x p ge pm st c entry m u half X) as [Left A].
    { intros n E. subst x. exact (Input n _ Classes (or_introl eq_refl) (or_introl K)). }
    destruct (operand_value rc y q ge pm st c entry m u half Y) as [Right B].
    { intros n E. subst y. exact (Input n _ Classes (or_intror (or_introl eq_refl)) (or_introl K)). }
    destruct (divide_trace a c lo (cursor f st locals cs b (Let d (int_class half) (division_op sg rem) [x;y]::locs ++ rest) j m fuel)
      rc sg rem half x y p q (nm_find d (rc_reg rc)) u X Y Left Right) as [Nonempty Run].
    cbn zeta. rewrite divide_lines. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    destruct (division_value sg rem half p q u) as [Eval Small].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u _ _
      Skip Plan Context (or_introl K) Member Unique (Home Loc) _ _ Nonempty Run).
    + replace (integer_size (int_class half)) with (width half) by (destruct half; reflexivity). exact Small.
    + unfold pm,lo in *. destruct sg,rem,half;
        cbn -[value_x view lo_place read_input Ops.alu] in A,B,Eval |- *; rewrite A,B,Eval; reflexivity.
Qed.

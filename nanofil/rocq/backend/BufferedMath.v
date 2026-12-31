(** The emitter can read a spilled operand directly or copy it into
    a scratch register. Both sequences must leave the same result in
    the private [[frame]] before the adapter advances. *)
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
From Backend Require Import Amd64Memory Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitEffective
  SelectArith SelectMemoryALU SelectThree SelectStaged SelectShortcut.
From Backend Require Import RootLet.
From Backend Require Import BufferedLet.
From Backend Require Import BufferedSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma run_arithmetic_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) check :
  (forall rc half t x y dst p q, check rc half t x y dst p q = true ->
    core rc half t x y dst <> [] /\ Forall (fun line => uninterrupted (outside_code (output_lines outputs)) line = true) (core rc half t x y dst)) ->
  (forall c lo l rc half t x y dst p q u, locate rc x = Some p -> locate rc y = Some q ->
    (t = Calc Opposite -> y = Const 0) -> allowed rc c (lc_mem l) u (width half) p ->
    allowed rc c (lc_mem l) u (width half) q -> check rc half t x y dst p q = true ->
    trace a c lo l (core rc half t x y dst) u (delivered u (target_reg dst)
      (result_of t (width half) (read_input (width half) p u) (read_input (width half) q u)))) ->
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route (let_family (spill_ok check)).
Proof.
  intros Form Run V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (spill_shape check _ _ _ _ _ Ok) as (half & t & x & y & p & q & -> & -> & -> & _).
    destruct half,t as [|[]]; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (spill_shape check _ _ _ _ _ Ok) as (half & t & x & y & p & q & -> & -> & -> & _ & _ & _ & _ & Check).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,spill_lines. apply Forall_app. split.
    + exact (proj2 (Form _ _ _ _ _ _ _ _ Check)).
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (spill_shape check _ _ _ _ _ Ok) as (half & t & x & y & p & q & -> & -> & -> & Unary & Loc & X & Y & Check).
    assert (K : int_class half = W \/ int_class half = L) by (destruct half; auto).
    destruct (operand_value rc x p ge pm st c entry m u half X) as [Left A].
    { intros n ->. destruct t as [|[]],half; (eapply Input; [reflexivity|now left|now left]). }
    destruct (operand_value rc y q ge pm st c entry m u half Y) as [Right B].
    { intros n ->. destruct t as [|[]],half; try (specialize (Unary eq_refl); discriminate);
        (eapply Input; [reflexivity|right; now left|now left]). }
    pose proof (proj1 (Form _ _ _ _ _ _ _ _ Check)) as Nonempty.
    cbn zeta. rewrite spill_lines. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u _ _
      Skip Plan Context (or_introl K) Member Unique (Home Loc) _ _ Nonempty
      (Run c lo (cursor f st locals cs b (Let d (int_class half) (operator t) (arguments t x y)::locs ++ rest) j m fuel)
        rc half t x y _ p q u X Y Unary Left Right Check)).
    + replace (integer_size (int_class half)) with (width half) by (destruct half; reflexivity).
      apply result_range; apply input_range.
    + unfold pm,lo in *. destruct t as [|[]],half;
        cbn -[value_x view lo_place read_input] in A,B |- *; rewrite A,?B; reflexivity.
Qed.

Theorem run_spill_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_spill.
Proof.
  apply (run_arithmetic_by w md outputs a ge route direct (fun rc half t x y dst _ q =>
    spill_form _ rc half t x y dst q) (spill_trace a)).
Qed.

Theorem run_three_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_three.
Proof.
  apply (run_arithmetic_by w md outputs a ge route three).
  - intros rc half t x y dst p q Check. destruct (matching_line _ _ _ _ _ _ _ _ Check) as (line & E & ->).
    split; [discriminate|]. destruct t as [|[]],p,q; cbn [triple] in E; try discriminate;
      repeat match type of E with
      | context [if ?b then _ else _] => destruct b; try discriminate
      | context [integer_immediate ?h ?n] => destruct (integer_immediate h n); try discriminate end;
      injection E as <-; repeat constructor.
  - intros c lo l rc half t x y dst p q u _ _ _. exact (three_trace a c lo l rc half t x y dst p q u).
Qed.

Theorem run_staged_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_staged.
Proof.
  apply (run_arithmetic_by w md outputs a ge route staged).
  - intros rc half t x y dst p q Check.
    destruct (staged_cases _ _ _ _ _ _ _ _ Check) as [(_ & Swap & ->)|(_ & early & _ & ->)].
    + exact (spill_form _ _ _ _ _ _ _ _ Swap).
    + unfold via_count. split; [intro E; apply app_eq_nil in E; discriminate (proj2 E)|].
      apply Forall_app. split; [|destruct t as [|[]]; repeat constructor].
      destruct early; apply Forall_app; split; try apply stage_form.
      all: unfold rload_into,load_const_reg,with_slot; destruct x; repeat match goal with
        | |- context [if ?b then _ else _] => destruct b
        | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
        | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
        end; repeat constructor.
  - intros c lo l rc half t x y dst p q u X Y _. exact (staged_trace a c lo l rc half t x y dst p q u X Y).
Qed.

Theorem run_shortcut_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_shortcut.
Proof.
  apply (run_arithmetic_by w md outputs a ge route shortcut).
  - intros rc half t x y dst p q Check. unfold shortcut in Check.
    destruct t as [|[]],p,q; try discriminate;
      try (apply andb_true_iff in Check as [_ Check]);
      try (destruct (integer_immediate _ _) in Check; try discriminate);
      destruct (same_lines _ _) as [Eq|]; try discriminate; rewrite Eq; try (split; [discriminate|repeat constructor]).
    split; [intro E; apply app_eq_nil in E; discriminate (proj2 E)|].
    apply Forall_app. split; [|repeat constructor].
    unfold rload_into,load_const_reg,with_slot; destruct y; repeat match goal with
      | |- context [if ?b then _ else _] => destruct b
      | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
      | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
      end; repeat constructor.
  - intros c lo l rc half t x y dst p q u X Y _ Left Right Check. unfold shortcut in Check.
    destruct t as [|[]],p as [r|off|n],q as [s|addr|m]; try discriminate.
    all: try (apply andb_true_iff in Check as [Zero Check]; apply Z.eqb_eq in Zero;
      destruct (same_lines _ _) as [Eq|]; try discriminate; rewrite Eq; cbn [result_of answer read_input];
      rewrite Zero,?Z.add_0_r,?Z.add_0_l,?Z.sub_0_r; unfold get_reg; rewrite wrap_wrap; apply copy_trace).
    destruct (integer_immediate half n) as [iv|] eqn:Imm; [|discriminate].
    destruct (same_lines _ _) as [Eq|]; [|discriminate]. rewrite Eq.
    eapply trace_app; [exact (load_first a c lo l rc y (Literal m) half dst u Y Right)|].
    intros v [Keep [Value _]]. set (z := width half) in *. set (d := target_reg dst) in *.
    eapply last_step with (i:=IMulImm z iv d d).
    + pose proof (displacement_fits half _ (selected_displacement _ _ _ Imm)) as Fit.
      split; [reflexivity|]. unfold z,d. destruct dst as [s|]; [destruct s|]; destruct half;
        unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite Fit.
    + intros; discriminate.
    + intro h. cbn [Amd64Step.step]. rewrite Value.
      set (prod := signed_at z (read_input z (Literal m) u) * signed_at z iv).
      exists (set_flags h (imul_flags z prod) (set_reg z d prod v)). split; [destruct half; reflexivity|].
      match goal with |- delivered _ _ _ (set_flags _ ?eff (set_reg _ _ ?x _)) =>
        pose proof (delivered_flags half d v u h eff x Keep) as Done end.
      assert (Same : wrap z iv = wrap z n) by (destruct half; exact (RegsProof.imm32_congruent _ _ _ Imm)).
      fold z in Done. unfold prod in Done. rewrite product_bits,Z.mul_comm in Done. cbn [result_of answer read_input].
      rewrite <- Same. unfold wrap at 1 2. rewrite Z.mul_mod_idemp_l by (pose proof (size_modulus_pos z); lia). exact Done.
Qed.

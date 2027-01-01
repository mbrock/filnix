(** Register comparisons, extensions and arithmetic leave the private
    [[frame]] in place. We read each source at its declared width
    before the destination can overwrite it. *)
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
From Backend Require Import Amd64AuditDecodeProof SelectFlight SelectExtend.
From Backend Require Import RootLet.
From Backend Require Import BufferedLet.
From Backend Require Import BufferedSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem run_compare_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_compare.
Proof.
  intros V Plain Keep Built. apply BufferedLet.ordinary, run_let_by; [|exact (integer_sites_by w md outputs a ge route _ V Plain Keep Built (compare_form md outputs))|].
  { apply let_stays. intros rc d k o args Ok. destruct k,o; try discriminate.
    destruct args as [|[n| |] [|y [|]]]; try discriminate.
    match goal with |- context [Cmp _ ?kind] => destruct kind end; discriminate || reflexivity. }
  intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
  unfold compare_ok in Ok. destruct k; try discriminate. destruct o; try discriminate.
  destruct args as [|[n| |] [|y [|]]]; try discriminate.
  match goal with |- context [Cmp ?cc ?ck] => rename cc into comparison; rename ck into kind end.
  destruct (cond_code comparison) as [suffix|] eqn:Code;
    destruct (nm_find n (rc_reg rc)) as [left|] eqn:Left;
    destruct (nm_find d (rc_reg rc)) as [dest|] eqn:Dest;
    destruct kind; try discriminate;
    match type of Ok with context [rhs _ ?half _] =>
      destruct (rhs rc half y) as [[op src]|] eqn:Right; [|discriminate];
      destruct (Home dest eq_refl) as [Place Saved];
      exact (compare_register md c entry a ge pl rc idx f st locals cs b locs rest j m fuel d half comparison suffix n y u
        left dest op src Plan Context Skip Code Left Right Dest Member Unique Place Saved Input) end.
Qed.

Theorem run_extend_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_extend.
Proof.
  intros V Plain Keep Built. apply BufferedLet.ordinary, run_let_by; [|exact (integer_sites_by w md outputs a ge route _ V Plain Keep Built (extend_form md outputs))|].
  { apply let_stays. intros rc d k op args Ok.
    destruct op; try discriminate. destruct args as [|[n| |] [|]]; try discriminate. destruct k; discriminate || reflexivity. }
  intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
  unfold extend_ok in Ok. destruct o; try discriminate. destruct args as [|[n| |] [|]]; try discriminate.
  match goal with |- context [Ext ?t] => rename t into narrow_type end.
  destruct k; try discriminate;
    match type of Ok with context [ext_op _ ?kind] =>
      destruct (ext_op narrow_type kind) as [[[op suf] to_a]|] eqn:Form; [|discriminate] end;
    destruct (nm_find n (rc_reg rc)) as [src|] eqn:Src; try discriminate;
    destruct (nm_find d (rc_reg rc)) as [dst|] eqn:Dst; try discriminate;
    destruct (Home dst eq_refl) as [Place Saved]; specialize (Input n (or_introl eq_refl) src Src).
  - exact (extend_register md c entry a ge pl rc idx f st locals cs b locs rest j m fuel d true narrow_type n u src dst op suf to_a
      Plan Context Skip Form Src Dst Member Unique Place Saved Input).
  - exact (extend_register md c entry a ge pl rc idx f st locals cs b locs rest j m fuel d false narrow_type n u src dst op suf to_a
      Plan Context Skip Form Src Dst Member Unique Place Saved Input).
Qed.

Theorem run_alu_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_alu.
Proof.
  intros V Plain Keep Built. apply BufferedLet.ordinary, run_let_by.
  { apply let_stays. intros rc d k op args Ok.
    destruct (alu_shape _ _ _ _ _ Ok) as (half & t & n & y & x & dst & arg & src & -> & -> & -> & _).
    destruct half,t; reflexivity. }
  - apply (integer_sites_by w md outputs a ge route _ V Plain Keep Built).
    intros item ord eb off idx d k o args Act Ok.
    destruct (alu_shape _ _ _ _ _ Ok) as (half & t & n & y & x & dst & arg & src & -> & -> & -> & _ & X & D & Y & Case).
    split; [destruct half; auto|]. split; [apply calc_args|]. apply no_resumes.
    unfold emitted. rewrite Act,(calc_emitted _ _ _ _ _ _ _ _ _ D).
    exact (sequence_no_calls a _ _ _ (proj2 (calc_sequence a _ _ _ _ _ _ _ _ _
      (mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => false)) X Y Case))).
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (alu_shape _ _ _ _ _ Ok) as (half & t & n & y & x & dst & arg & src & -> & -> & -> & Unary & X & D & Y & Case).
    destruct (Home dst D) as [Place Saved].
    replace (operand_class (operation t) (int_class half)) with (int_class half) in Input by (destruct t,half; reflexivity).
    replace (integer_size (int_class half)) with (width half) in Input by (destruct half; reflexivity).
    pose proof (Input n ltac:(destruct t; now left) x X) as Left.
    destruct (direct_rhs rc half y arg src ge (view pm st) u Y) as (_ & Right & _).
    { intros q Eq. apply Input. destruct t; try (right; now left). specialize (Unary eq_refl). congruence. }
    destruct (calc_sequence a _ _ _ _ _ _ _ _ _ u X Y Case) as [Nonempty Seq].
    cbn zeta. rewrite (calc_emitted _ _ _ _ _ _ _ _ _ D). split; [exact Nonempty|].
    refine (finish_sequence a md c entry ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u dst _ _
      Skip Plan Context ltac:(destruct half; auto) Member Unique Place Saved _ _ Nonempty Seq).
    + destruct half; apply answer_range; destruct src; apply wrap_wrap.
    + unfold pm,lo in *. destruct t,half;
        cbn -[value_x view lo_place get_reg source_value] in Left,Right |- *; rewrite Left,?Right; reflexivity.
Qed.

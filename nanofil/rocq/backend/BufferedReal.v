(** Floating-point operations move values between integer homes and
    vector registers. The [[fast-generic-convention|adapter]] must
    recover the result from the home that the next instruction reads. *)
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
From Nanofil Require Import Ieee.
From Backend Require Import Amd64Memory Amd64Xmm LocatedFloat SelectLanes SelectLanePair SelectMemoryALU
  SelectStaged SelectDivide SelectFloat SelectBinaryFloat SelectSign SelectParity SelectTruncate.
From Backend Require Import RootLet.
From Backend Require Import BufferedLet.
From Backend Require Import BufferedSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem run_float_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_float.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (float_shape _ _ _ _ _ Ok) as (p & kind & arg & src & -> & -> & -> & _).
    destruct p,kind as [[]| | | |]; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (float_shape _ _ _ _ _ Ok) as (p & kind & arg & src & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted.
    rewrite Act,float_lines by exact Dest. apply conversion_form.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (float_shape _ _ _ _ _ Ok) as (p & kind & arg & src & -> & -> & -> & Dest & Loc & X).
    assert (K : scalar_class (source_class kind p)) by
      (unfold scalar_class; destruct kind as [[]| | | |],p; auto 6).
    assert (Classes : op_arg_classes (conversion_op kind p) (floating p) = Some [source_class kind p])
      by (destruct kind as [[]| | | |],p; reflexivity).
    destruct (scalar_operand rc arg src ge pm st c entry m u _ K X) as [Access Value].
    { intros n E. subst arg. exact (Input _ n _ Classes (or_introl eq_refl) K). }
    replace (integer_size (source_class kind p)) with (width (source_half kind p)) in Access,Value
      by (destruct kind as [[]| | | |],p; reflexivity).
    destruct (conversion_trace a c lo (cursor f st locals cs b
      (Let d (floating p) (conversion_op kind p) [arg]::locs ++ rest) j m fuel) rc kind p arg src u X Access) as [Nonempty Run].
    cbn zeta. rewrite float_lines by exact Dest. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    rewrite <- Dest. refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d
      (floating p) _ _ u (converted kind p (read_input (width (source_half kind p)) src u)) _
      Skip Plan Context (or_intror (conj _ Dest)) Member Unique (Home Loc) _ _ Nonempty _).
    + destruct p; auto.
    + replace (integer_size (floating p)) with (lane p) by (destruct p; reflexivity). apply conversion_range,input_range.
    + exact (conversion_step ge f _ locals b (locs ++ rest) j m d kind p arg _ Value).
    + rewrite Dest. exact Run.
Qed.

Theorem run_binary_float_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_binary_float.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (binary_shape _ _ _ _ _ Ok) as (p & o & x & y & s & t & -> & -> & -> & _).
    destruct p,o; reflexivity. }
  - intros item ord eb off idx d k op args Act Ok.
    destruct (binary_shape _ _ _ _ _ Ok) as (p & o & x & y & s & t & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted.
    rewrite Act,binary_emit by exact Dest. rewrite !Forall_app. repeat split; try apply pair_form.
    + destruct p,o; repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (slot _ _); repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k op args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (binary_shape _ _ _ _ _ Ok) as (p & o & x & y & s & t & -> & -> & -> & Dest & Loc & X & Y).
    assert (K : scalar_class (floating p)) by (right; destruct p; auto).
    assert (Classes : op_arg_classes (binary_op o) (floating p) = Some [floating p;floating p]) by (destruct o,p; reflexivity).
    destruct (scalar_operand rc x s ge pm st c entry m u _ K X) as [Left A].
    { intros n E. subst x. exact (Input _ n _ Classes (or_introl eq_refl) K). }
    destruct (scalar_operand rc y t ge pm st c entry m u _ K Y) as [Right B].
    { intros n E. subst y. exact (Input _ n _ Classes (or_intror (or_introl eq_refl)) K). }
    replace (integer_size (floating p)) with (lane p) in Left,Right,A,B by (destruct p; reflexivity).
    assert (Nonempty : pair_load rc p x y ++ binary_lines p o <> []) by (intro E; apply app_eq_nil in E; discriminate (proj2 E)).
    cbn zeta. rewrite binary_emit by exact Dest. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    rewrite <- Dest. refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d
      (floating p) _ _ u _ _ Skip Plan Context (or_intror (conj _ Dest)) Member Unique (Home Loc) _
      (binary_step ge f _ locals b (locs ++ rest) j m d p o x y _ _ A B) Nonempty _).
    + destruct p; auto.
    + replace (integer_size (floating p)) with (lane p) by (destruct p; reflexivity). apply binary_range; apply input_range.
    + rewrite Dest. apply binary_trace; assumption.
Qed.

Theorem run_sign_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_sign.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (sign_shape _ _ _ _ _ Ok) as (p & flip & x & s & -> & -> & -> & _).
    destruct p,flip; reflexivity. }
  - intros item ord eb off idx d k op args Act Ok.
    destruct (sign_shape _ _ _ _ _ Ok) as (p & flip & x & s & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted.
    rewrite Act,sign_emit by exact Dest. unfold sign_lines. rewrite !Forall_app. repeat split; try apply stage_form.
    + destruct flip; [apply Forall_app; split; [apply stage_form|repeat constructor]|constructor].
    + unfold write_back,slot_store,with_slot. destruct (slot _ _); repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k op args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (sign_shape _ _ _ _ _ Ok) as (p & flip & x & s & -> & -> & -> & Dest & Loc & X).
    assert (K : scalar_class (floating p)) by (right; destruct p; auto).
    assert (Classes : op_arg_classes (sign_op flip) (floating p) = Some [floating p]) by (destruct flip; reflexivity).
    destruct (scalar_operand rc x s ge pm st c entry m u _ K X) as [Access A].
    { intros n E. subst x. exact (Input _ n _ Classes (or_introl eq_refl) K). }
    replace (integer_size (floating p)) with (width (short p)) in Access,A by (destruct p; reflexivity).
    destruct (sign_trace a c lo (cursor f st locals cs b (Let d (floating p) (sign_op flip) [x]::locs ++ rest) j m fuel)
      rc flip p x s u X Access) as [Nonempty Run].
    cbn zeta. rewrite sign_emit by exact Dest. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    rewrite <- Dest. refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d
      (floating p) _ _ u _ _ Skip Plan Context (or_intror (conj _ Dest)) Member Unique (Home Loc) _
      (sign_step ge f _ locals b (locs ++ rest) j m d flip p x _ A) Nonempty _).
    + destruct p; auto.
    + replace (integer_size (floating p)) with (width (short p)) by (destruct p; reflexivity). apply sign_range,input_range.
    + rewrite Dest. exact Run.
Qed.

Theorem run_parity_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_parity.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (parity_shape _ _ _ _ _ Ok) as (p & fc & x & y & s & t & -> & -> & -> & _).
    destruct p; reflexivity. }
  - intros item ord eb off idx d k op args Act Ok.
    destruct (parity_shape _ _ _ _ _ Ok) as (p & fc & x & y & s & t & -> & -> & -> & Width & _).
    split; [left; auto|]. apply no_resumes. unfold emitted. rewrite Act,parity_emit by exact Width.
    unfold parity_lines. rewrite !Forall_app. repeat split; try apply pair_form.
    + destruct p; repeat constructor.
    + destruct fc; repeat constructor.
    + repeat constructor.
    + destruct (nm_find d _); repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k op args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (parity_shape _ _ _ _ _ Ok) as (p & fc & x & y & s & t & -> & -> & -> & Width & Loc & X & Y).
    assert (K : scalar_class (floating p)) by (right; destruct p; auto).
    specialize (Input [floating p;floating p]).
    destruct (scalar_operand rc x s ge pm st c entry m u _ K X) as [Left A].
    { intros n E. subst x. exact (Input n _ eq_refl (or_introl eq_refl) K). }
    destruct (scalar_operand rc y t ge pm st c entry m u _ K Y) as [Right B].
    { intros n E. subst y. exact (Input n _ eq_refl (or_intror (or_introl eq_refl)) K). }
    replace (integer_size (floating p)) with (lane p) in Left,Right,A,B by (destruct p; reflexivity).
    assert (Nonempty : parity_lines rc p fc x y (nm_find d (rc_reg rc)) <> [])
      by (intro E; apply app_eq_nil in E; discriminate (proj2 E)).
    cbn zeta. rewrite parity_emit by exact Width. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d W (Cmp (predicate fc) (floating p)) [x;y] u
      (ieee_compare (format_of p) fc (read_input (lane p) s u) (read_input (lane p) t u)) _
      Skip Plan Context (or_introl (or_introl eq_refl)) Member Unique (Home Loc) _
      (parity_step ge f _ locals b (locs ++ rest) j m d p fc x y _ _ A B) Nonempty _).
    + apply predicate_range.
    + apply parity_trace; assumption.
Qed.

Theorem run_truncate_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_truncate.
Proof.
  intros V Plain Keep Built. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (trunc_shape _ _ _ _ _ Ok) as (kind & p & arg & src & -> & -> & -> & _).
    destruct p,kind as [[]| |]; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (trunc_shape _ _ _ _ _ Ok) as (kind & p & arg & src & -> & -> & -> & Width & _).
    split; [left; destruct (narrow kind p); auto|]. apply no_resumes. unfold emitted.
    rewrite Act,emitted_trunc by exact Width. unfold trunc_lines. repeat rewrite Forall_app.
    repeat split; try apply stage_form.
    + destruct kind as [[]| |],p; repeat constructor.
    + destruct kind; repeat constructor.
    + destruct (nm_find d _); repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (trunc_shape _ _ _ _ _ Ok) as (kind & p & arg & src & -> & -> & -> & Width & Loc & X).
    assert (K : scalar_class (floating p)) by (right; destruct p; auto).
    assert (Classes : op_arg_classes (out_op kind p) (int_class (narrow kind p)) = Some [floating p])
      by (destruct kind as [[]| |],p; reflexivity).
    destruct (scalar_operand rc arg src ge pm st c entry m u _ K X) as [Access Value].
    { intros n E. subst arg. exact (Input _ n _ Classes (or_introl eq_refl) K). }
    replace (integer_size (floating p)) with (lane p) in Access,Value by (destruct p; reflexivity).
    destruct (trunc_trace a c lo (cursor f st locals cs b
      (Let d (int_class (narrow kind p)) (out_op kind p) [arg]::locs ++ rest) j m fuel)
      rc kind p arg src (nm_find d (rc_reg rc)) u X Access) as [Nonempty Run].
    cbn zeta. rewrite emitted_trunc by exact Width. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d _ _ _ u _ _
      Skip Plan Context (or_introl _) Member Unique (Home Loc) _ _ Nonempty Run).
    + destruct (narrow kind p); auto.
    + replace (integer_size (int_class (narrow kind p))) with (width (narrow kind p)) by (destruct (narrow kind p); reflexivity).
      apply trunc_range.
    + exact (trunc_step ge f _ locals b (locs ++ rest) j m d kind p arg _ Value).
Qed.

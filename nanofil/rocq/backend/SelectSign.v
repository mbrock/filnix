(** Copying and negating a floating-point value preserve every bit
    of a NaN payload. The compiler uses integer moves for both and
    flips the sign with an exclusive OR for negation. Neither path
    uses a register that holds a live [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectScratch SelectMemoryALU SelectStaged SelectLanes Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition sign_op (flip : bool) := if flip then Neg else Copy.
Definition mask_of p := sign_bits (format_of p) 1.
Definition signed_bits (flip : bool) p x := if flip then ieee_neg (format_of p) x else x.
Definition sign_lines rc (flip : bool) p arg :=
  let half := short p in rload rc arg (int_class half) "a" ++
  if flip then rload rc (Const (mask_of p)) (int_class half) "c" ++
    [ending (Calc Toggle) half None [reg (reg_name "c" half);reg (reg_name "a" half)]] else [].

Lemma sign_emit rc b idx d flip p x : nm_find d (rc_reg rc) = None ->
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (floating p) (sign_op flip) [x])))) =
    sign_lines rc flip p x ++ write_back rc d None.
Proof.
  intro Dest. unfold reinst_lines,rpinst_lines,rlet_lines,rstore_key,sign_lines. rewrite Dest.
  destruct flip,p; try reflexivity; rewrite app_nil_r; destruct x as [n| |]; try reflexivity;
    cbv beta iota zeta delta [sign_op floating short int_class class_half x87_op float_compute rint_op_into rload_into rload];
    destruct (nm_find n _) as [[]|]; reflexivity.
Qed.

Lemma sign_step ge f e locals b rest j m d flip p x i :
  value_x ge e (floating p) x = Some (WInt i) ->
  inst_step ge (Semantics.mkFrame f e locals None (Exec b rest j)) m
    (Let d (floating p) (sign_op flip) [x]) =
    Some (IContinue (put d (WInt (signed_bits flip p i)) e) locals m).
Proof. intro X. destruct flip,p; cbn -[value_x Ops.op_res signed_bits] in X |- *; rewrite X; reflexivity. Qed.

Lemma sign_range flip p i : wrap (width (short p)) i = i ->
  wrap (width (short p)) (signed_bits flip p i) = signed_bits flip p i.
Proof. intro X. destruct flip; [apply (answer_range Toggle _ i (mask_of p) X); destruct p; reflexivity|exact X]. Qed.

Lemma sign_trace {rt code} (a : addresses rt code) c lo l rc flip p arg src u :
  let half := short p in let z := width half in let x := read_input z src u in
  locate rc arg = Some src -> allowed rc c (lc_mem l) u z src ->
  sign_lines rc flip p arg <> [] /\ trace a c lo l (sign_lines rc flip p arg) u (delivered u RAX (signed_bits flip p x)).
Proof.
  intros half z x X Access. pose proof (stage_operand a c lo l rc arg src half "a" RAX u X Access
    (or_introl (conj eq_refl eq_refl))) as Load. unfold sign_lines. cbn zeta. fold half. split.
  - intro E. apply app_eq_nil in E as [E _]. destruct Load as (op & suf & args & Eq & _). congruence.
  - set (v := set_reg S64 RAX x u). eapply trace_app with (mid:=eq v);
      [eapply trace_move; [exact Load|reflexivity]|]. intros v' <-.
    assert (Small : wrap z x = x) by apply input_range.
    assert (Wide : wrap S64 x = x) by (rewrite <- Small; apply wrap_wider; unfold z; destruct half; cbn; lia).
    destruct flip.
    + pose proof (stage_operand a c lo l rc (Const (mask_of p)) (Literal (mask_of p)) half "c" RCX v
        eq_refl I (or_intror (conj eq_refl eq_refl))) as Mask.
      assert (Fit : wrap z (mask_of p) = mask_of p) by (unfold z,half; destruct p; reflexivity).
      cbn [read_input] in Mask. fold z in Mask. rewrite Fit in Mask.
      eapply trace_app with (mid:=eq (set_reg S64 RCX (mask_of p) v)); [eapply trace_move; [exact Mask|reflexivity]|].
      intros w <-. apply (count_finish a c lo l half (Calc Toggle) None u _ x (mask_of p)); try assumption; try discriminate.
      * split; [reflexivity|]. split; [reflexivity|]. intros r Obs Ne. unfold v. rewrite !get_set_reg_other; try easy.
        destruct Obs as [->|[->|[hr ->]]]; try discriminate. destruct hr; discriminate.
      * unfold v. rewrite get_set_reg_other,get_set_reg_same by (destruct half; cbn; discriminate || lia). exact Small.
      * rewrite get_set_reg_same by (destruct half; cbn; lia). exact Fit.
    + split; [split; [reflexivity|split; [reflexivity|intros; now apply get_set_reg_other]]|].
      unfold v. now rewrite get_set_reg_same by easy.
Qed.

Definition sign_ok rc d k op args := match k,op,args with
  | (Single|Double),(Copy|Neg),[x] => match nm_find d (rc_reg rc),locate rc x with
    | None,Some _ => has_location rc d | _,_ => false end
  | _,_,_ => false end.
Definition fam_sign := let_family sign_ok.

Lemma sign_shape rc d k op args : sign_ok rc d k op args = true ->
  exists p flip x s, k = floating p /\ op = sign_op flip /\ args = [x] /\
    nm_find d (rc_reg rc) = None /\ has_location rc d = true /\ locate rc x = Some s.
Proof.
  unfold sign_ok. destruct k; try discriminate; destruct op; try discriminate;
    destruct args as [|x [|]]; try discriminate; destruct (nm_find d _) eqn:D; try discriminate;
    destruct (locate rc x) as [s|] eqn:X; try discriminate; intro Home;
    first [exists SingleLane,true,x,s; repeat split; assumption | exists DoubleLane,true,x,s; repeat split; assumption
          |exists SingleLane,false,x,s; repeat split; assumption | exists DoubleLane,false,x,s; repeat split; assumption].
Qed.

Theorem run_sign_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_sign.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (sign_shape _ _ _ _ _ Ok) as (p & flip & x & s & -> & -> & -> & _).
    destruct p,flip; reflexivity. }
  - intros item ord eb off idx d k op args Act Ok.
    destruct (sign_shape _ _ _ _ _ Ok) as (p & flip & x & s & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted.
    rewrite Act,sign_emit by exact Dest. unfold sign_lines. rewrite !Forall_app. repeat split; try apply stage_form.
    + destruct flip; [apply Forall_app; split; [apply stage_form|repeat constructor]|constructor].
    + unfold write_back,slot_store,with_slot. destruct (slot _ _); repeat constructor.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k op args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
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

Theorem run_sign {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_sign.
Proof. exact (run_sign_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module SignExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "sign"() -> (RClass L) {
  @"entry": %"x" : Single = Copy #2143289345;
            %"s" : Single = Neg %"x";
            %"d" : Double = (ExtF Single) %"s";
            %"c" : Double = Copy %"d";
            %"n" : Double = Neg %"c";
            %"r" : L = Cast %"n" => ret %"r"
} }].
End SignExample.

Example float_sign_selection : let md := SignExample.program in
  Validate.valid md = Some true /\
  match force_pieces (module_code_allocated md) with Some _ => True | None => False end /\
  List.length (filter fam_sign (items md)) = 4%nat.
Proof. vm_compute. repeat split. Qed.

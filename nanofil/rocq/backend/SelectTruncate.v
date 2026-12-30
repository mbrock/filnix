(** A floating-point conversion can overflow even when the program
    passes validation. The processor then returns a word with only
    the sign bit set. We follow that word from the scratch register
    to the destination without changing any [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectScratch SelectDivide SelectLanes Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Inductive output := SignedResult (half : bool) | UnsignedResult | Bits.
Definition narrow kind p := match kind with
  | SignedResult half => half | UnsignedResult => true | Bits => short p end.
Definition out_op kind p := match kind with
  | SignedResult _ => FloatToInt (floating p) Signed
  | UnsignedResult => FloatToInt (floating p) Unsigned | Bits => Cast end.
Definition trunc_half kind := match kind with SignedResult half => half | _ => false end.
Definition result_bits kind p x := match kind with
  | Bits => x
  | _ => wrap (width (narrow kind p)) (truncate_lane (format_of p) (width (trunc_half kind)) x) end.

Lemma trunc_step ge f e locals b rest j m d kind p arg x :
  value_x ge e (floating p) arg = Some (WInt x) ->
  inst_step ge (Semantics.mkFrame f e locals None (Exec b rest j)) m
    (Let d (int_class (narrow kind p)) (out_op kind p) [arg]) =
    Some (IContinue (put d (WInt (result_bits kind p x)) e) locals m).
Proof.
  intro Value. destruct kind as [[]| |],p; cbn -[value_x Ops.op_res result_bits] in Value |- *;
    rewrite Value; try reflexivity;
    unfold result_bits,truncate_lane,Ops.op_res,sse_integer,signed_truncation;
    cbn [fmt_of modulus floating out_op int_class narrow format_of];
    destruct (ieee_to_int _ _); reflexivity.
Qed.

Definition trunc_code kind p := match kind with
  | Bits => []
  | _ => to_xmm (floating p) "a" "xmm0" ++ truncate_float (floating p) (int_class (trunc_half kind)) end.
Definition clear_high kind := match kind with
  | UnsignedResult => [ins "mov" "l" [reg "eax";reg "eax"]] | _ => [] end.
Definition trunc_lines rc kind p arg dst :=
  rload rc arg (int_class (short p)) "a" ++ trunc_code kind p ++ clear_high kind ++ from_rax (narrow kind p) dst.

Lemma emitted_trunc rc b idx d kind p arg :
  temp_is_w rc d = narrow kind p ->
  let dst := nm_find d (rc_reg rc) in
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class (narrow kind p)) (out_op kind p) [arg])))) =
    trunc_lines rc kind p arg dst ++ write_back rc d dst.
Proof.
  intro Width. cbn zeta. unfold reinst_lines,rpinst_lines,rlet_lines,rstore_key,trunc_lines.
  rewrite Width. destruct (nm_find d _) as [r|]; destruct kind as [[]| |],p;
    cbv beta iota zeta delta [out_op narrow short floating int_class trunc_half trunc_code clear_high
      sse_class x87_op float_compute rfloat_op rfloat_load EmitOps.float_integer from_rax write_back];
    rewrite <- !app_assoc; rewrite ?app_nil_r; try reflexivity; destruct r; reflexivity.
Qed.

(** An unsigned word goes through a signed long conversion. The move
    from EAX to itself discards the upper half even on overflow. *)
Lemma trunc_core {rt code} (a : addresses rt code) c lo l kind p u x : wrap (lane p) x = x ->
  trace a c lo l (trunc_code kind p ++ clear_high kind) (set_reg S64 RAX x u)
    (fun v => unchanged u v RAX /\ regs v RAX = result_bits kind p x).
Proof.
  intro Small. pose (z := width (trunc_half kind)). destruct kind as [half| |].
  3: { split; [split; [reflexivity|split; [reflexivity|intros; now apply get_set_reg_other]]|].
       rewrite regs_set_reg_64. cbn [result_bits]. rewrite <- Small. apply wrap_wider. destruct p; cbn; lia. }
  all: eapply trace_app with (mid:=fun v => unchanged u v RAX /\ regs v RAX =
    wrap z (truncate_lane (format_of p) z x)).
  - eapply scalar_trace with (ops:=[ToXmm (lane p) RAX XMM0; ToInteger p (width half) XMM0 RAX]);
      [destruct p,half; repeat constructor|].
    cbn [fold_left]. pose proof (lane_input p u x Small) as E. cbn [xmm_step] in E |- *. rewrite E.
    split; [split; [reflexivity|split; [reflexivity|intros; rewrite get_set_reg_other by assumption; now apply get_set_reg_other]]|].
    destruct half; [apply regs_set_reg_32|apply regs_set_reg_64].
  - intros v Done. exact Done.
  - eapply scalar_trace with (ops:=[ToXmm (lane p) RAX XMM0; ToInteger p S64 XMM0 RAX]);
      [destruct p; repeat constructor|].
    cbn [fold_left]. pose proof (lane_input p u x Small) as E. cbn [xmm_step] in E |- *. rewrite E.
    split; [split; [reflexivity|split; [reflexivity|intros; rewrite get_set_reg_other by assumption; now apply get_set_reg_other]]|].
    apply regs_set_reg_64.
  - intros v [(B & M & Other) R]. eapply trace_move with (v:=set_reg S32 RAX (get_reg S32 RAX v) v).
    + eapply decoded_move with (i:=IMov S32 (SReg RAX) RAX); [auto|reflexivity|intros; discriminate|reflexivity].
    + split; [split; [exact B|split; [exact M|intros; rewrite get_set_reg_other by assumption; now apply Other]]|].
      rewrite regs_set_reg_32. unfold get_reg. rewrite R,wrap_wrap,wrap_narrower by (cbn; lia). reflexivity.
Qed.

Lemma trunc_range kind p src u : wrap (width (narrow kind p)) (result_bits kind p (read_input (lane p) src u)) =
  result_bits kind p (read_input (lane p) src u).
Proof. destruct kind; try apply wrap_wrap. destruct p; apply input_range. Qed.

Lemma trunc_trace {rt code} (a : addresses rt code) c lo l rc kind p arg src dst u :
  locate rc arg = Some src -> allowed rc c (lc_mem l) u (lane p) src ->
  trunc_lines rc kind p arg dst <> [] /\ trace a c lo l (trunc_lines rc kind p arg dst) u
    (delivered u (target_reg dst) (result_bits kind p (read_input (lane p) src u))).
Proof.
  intros X Access. assert (Size : width (short p) = lane p) by (destruct p; reflexivity).
  pose proof (stage_operand a c lo l rc arg src (short p) "a" RAX u X) as Load. rewrite Size in Load.
  specialize (Load Access (or_introl (conj eq_refl eq_refl))). unfold trunc_lines. split.
  - intro E. apply app_eq_nil in E as [E _]. destruct Load as (op & suf & args & Eq & _). congruence.
  - eapply trace_app with (mid:=eq (set_reg S64 RAX (read_input (lane p) src u) u));
      [eapply trace_move; [exact Load|reflexivity]|]. intros v <-. rewrite app_assoc.
    eapply trace_app; [exact (trunc_core a c lo l kind p u _ (input_range _ _ _))|].
    intros w. apply deliver_rax,trunc_range.
Qed.

Definition choose_output k o := match k,o with
  | W,Cast => Some (Bits,SingleLane) | L,Cast => Some (Bits,DoubleLane)
  | W,FloatToInt Single Signed => Some (SignedResult true,SingleLane)
  | W,FloatToInt Double Signed => Some (SignedResult true,DoubleLane)
  | L,FloatToInt Single Signed => Some (SignedResult false,SingleLane)
  | L,FloatToInt Double Signed => Some (SignedResult false,DoubleLane)
  | W,FloatToInt Single Unsigned => Some (UnsignedResult,SingleLane)
  | W,FloatToInt Double Unsigned => Some (UnsignedResult,DoubleLane)
  | _,_ => None end.

Definition trunc_ok rc d k o args := match choose_output k o,args with
  | Some (kind,p),[arg] => Bool.eqb (temp_is_w rc d) (narrow kind p) && has_location rc d &&
      match locate rc arg with Some _ => true | None => false end
  | _,_ => false end.
Definition fam_truncate := let_family trunc_ok.

Lemma trunc_shape rc d k o args : trunc_ok rc d k o args = true ->
  exists kind p arg src, k = int_class (narrow kind p) /\ o = out_op kind p /\ args = [arg] /\
    temp_is_w rc d = narrow kind p /\ has_location rc d = true /\ locate rc arg = Some src.
Proof.
  unfold trunc_ok. destruct (choose_output k o) as [[kind p]|] eqn:C; try discriminate.
  destruct args as [|arg [|]]; try discriminate. rewrite !andb_true_iff. intros [[Width Home] Found].
  rewrite Bool.eqb_true_iff in Width. destruct (locate rc arg) as [src|] eqn:X; try discriminate.
  exists kind,p,arg,src. enough (k = int_class (narrow kind p) /\ o = out_op kind p) as [A B]
    by (repeat split; assumption).
  clear -C. destruct k,o; try discriminate; cbn [choose_output] in C;
    repeat match type of C with context [match ?v with _ => _ end] => destruct v end;
    try discriminate; injection C as <- <-; now split.
Qed.

Theorem run_truncate_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_truncate.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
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
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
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

Theorem run_truncate {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_truncate.
Proof. exact (run_truncate_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module TruncateExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "overflow"(L %"x") -> (RClass W) {
  @"entry": %"s" : Single = (IntToFloat L Signed) #4294967296;
            %"r" : W = (FloatToInt Single Signed) %"s";
            %"d" : Double = Cast %"x";
            %"w" : W = (FloatToInt Double Unsigned) %"d";
            %"l" : L = Cast %"d";
            %"t" : W = Xor %"r", %"w";
            %"u" : W = Xor %"t", %"l" => ret %"u"
} }].
End TruncateExample.

Example selected_truncations : Validate.valid TruncateExample.program = Some true /\
  match force_pieces (module_code_allocated TruncateExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_truncate (items TruncateExample.program)) = 3%nat.
Proof. vm_compute. repeat split. Qed.

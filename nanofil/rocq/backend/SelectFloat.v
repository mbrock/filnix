(** The allocator keeps floating-point temporaries in private slots.
    Each conversion reads its operand before overwriting the result
    slot, so the two can share an address. The XMM registers hold
    scratch values and never carry a [[capability]] to the next cut. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectScratch SelectLanes Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition choose_conversion p o := match o with
  | IntToFloat W Signed => Some (SignedInput true)
  | IntToFloat L Signed => Some (SignedInput false)
  | IntToFloat W Unsigned => Some UnsignedWord
  | ExtF Single => if short p then None else Some Resize
  | Truncd => if short p then Some Resize else None
  | Sqrt => Some SquareRoot
  | Cast => Some Reinterpret
  | _ => None end.

Definition float_ok rc d k o args := match k,args with
  | (Single|Double),[arg] =>
    let p := match k with Single => SingleLane | _ => DoubleLane end in
    match choose_conversion p o, nm_find d (rc_reg rc), locate rc arg with
    | Some _,None,Some _ => has_location rc d
    | _,_,_ => false end
  | _,_ => false end.
Definition fam_float := let_family float_ok.

Lemma conversion_chosen p o kind : choose_conversion p o = Some kind -> o = conversion_op kind p.
Proof.
  destruct o; try discriminate; destruct p; cbn [choose_conversion short];
    repeat match goal with |- context [match ?k with _ => _ end] => destruct k end;
    discriminate || (injection 1 as <-; reflexivity).
Qed.

Lemma float_shape rc d k o args : float_ok rc d k o args = true ->
  exists p kind arg src, k = floating p /\ o = conversion_op kind p /\ args = [arg] /\
    nm_find d (rc_reg rc) = None /\ has_location rc d = true /\ locate rc arg = Some src.
Proof.
  unfold float_ok. destruct k; try discriminate; destruct args as [|arg [|]]; try discriminate;
    match goal with |- context [choose_conversion ?p _] =>
      destruct (choose_conversion p o) as [kind|] eqn:C; try discriminate;
      destruct (nm_find _ _) as [r|] eqn:D; try discriminate; destruct (locate _ _) as [src|] eqn:X; try discriminate;
      intro Loc; exists p,kind,arg,src; repeat split; try assumption; exact (conversion_chosen _ _ _ C) end.
Qed.

Lemma float_lines rc b idx d kind p arg : nm_find d (rc_reg rc) = None ->
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (floating p) (conversion_op kind p) [arg])))) =
    conversion_lines rc kind p arg ++ write_back rc d None.
Proof.
  intro Dest. unfold reinst_lines,rpinst_lines,rlet_lines,rstore_key,conversion_lines. rewrite Dest.
  destruct kind as [[]| | | |],p; cbv beta iota zeta delta [conversion_op floating int_class short opposite
    source_half source_class lane_lines x87_op float_compute class_eqb sse_class rfloat_op rfloat_load
    integer_float float_suffix write_back]; rewrite <- !app_assoc; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma conversion_step ge f e locals b rest j m d kind p arg x :
  value_x ge e (source_class kind p) arg = Some (WInt x) ->
  inst_step ge (Semantics.mkFrame f e locals None (Exec b rest j)) m
    (Let d (floating p) (conversion_op kind p) [arg]) =
    Some (IContinue (put d (WInt (converted kind p x)) e) locals m).
Proof.
  intro Value. pose proof (conversion_value kind p x m) as Eval.
  destruct kind as [[]| | | |],p; cbn -[value_x Ops.op_res converted] in Value,Eval |- *;
    rewrite Value,Eval; reflexivity.
Qed.

Lemma conversion_form code rc kind p arg d :
  Forall (fun line => uninterrupted (outside_code code) line = true) (conversion_lines rc kind p arg ++ write_back rc d None).
Proof.
  unfold conversion_lines. rewrite !Forall_app. split.
  - split; [apply stage_form|destruct kind as [[]| | | |],p; repeat constructor].
  - unfold write_back,slot_store,with_slot. destruct (slot _ _); repeat constructor.
Qed.

Theorem run_float_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_float.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (float_shape _ _ _ _ _ Ok) as (p & kind & arg & src & -> & -> & -> & _).
    destruct p,kind as [[]| | | |]; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (float_shape _ _ _ _ _ Ok) as (p & kind & arg & src & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted.
    rewrite Act,float_lines by exact Dest. apply conversion_form.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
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

Theorem run_float {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_float.
Proof. exact (run_float_by w md outputs a ge (FileRun a hs)). Qed.

(** A single-precision result must overwrite the high bits left by
    a previous 64-bit value. We keep eight integers live so that the
    allocator puts one on the stack, then reuses its slot. *)
End CallerMode.

Module FloatExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "reuse"() -> (RClass W) {
  @"entry": %"a" : L = Copy #4294967297;
            %"b" : L = Copy #4294967298;
            %"c" : L = Copy #4294967299;
            %"d" : L = Copy #4294967300;
            %"e" : L = Copy #4294967301;
            %"f" : L = Copy #4294967302;
            %"g" : L = Copy #4294967303;
            %"h" : L = Copy #4294967304;
            %"i" : L = Add %"a", %"h";
            %"t" : Single = (IntToFloat W Signed) #7;
            %"s" : Single = (IntToFloat L Signed) %"i";
            %"j" : L = Add %"i", %"c";
            %"k" : L = Add %"j", %"d";
            %"l" : L = Add %"k", %"e";
            %"m" : L = Add %"l", %"f";
            %"n" : L = Add %"m", %"g";
            %"o" : L = Add %"n", %"b";
            %"u" : Single = Add %"s", %"t";
            %"r" : W = Cast %"u";
            %"z" : W = Xor %"r", %"o" => ret %"z"
} }].
End FloatExample.

Example reuse_single_slot :
  let md := FloatExample.program in let lines := map emitted (items md) in
  Validate.valid md = Some true /\
  match force_pieces (module_code_allocated md) with Some _ => True | None => False end /\
  List.length (filter fam_float (items md)) = 2%nat /\
  exists off, let store := ins "mov" "q" [reg "rax";mem off "rbp"] in
    In [ins "movabs" "q" [imm 4294967304;reg "rax"];store] lines /\
    exists load, In [load;ins "cvtsi2ss" "q" [reg "rax";reg "xmm0"];ins0 "movd" [reg "xmm0";reg "eax"];store]
      (map emitted (filter fam_float (items md))).
Proof. vm_compute. repeat split. exists (-24). split; [tauto|]. eexists. right. left. reflexivity. Qed.

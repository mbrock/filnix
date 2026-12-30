(** A scalar arithmetic instruction writes only the low lane of XMM0.
    The move back to RAX must discard the remaining bits before the
    compiler stores the result in a slot that may later hold a [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped LocatedFloat Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectScratch SelectLanes SelectLanePair Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition binary_op o := match o with FAdd => Add | FSub => Sub | FMul => Mul | FDiv => Div end.
Definition binary_lines p o :=
  let name := match o with FAdd => "add" | FSub => "sub" | FMul => "mul" | FDiv => "div" end in
  [ins name (if short p then "ss" else "sd") [reg "xmm1"; reg "xmm0"]] ++ from_xmm (floating p) "xmm0" "a".

Lemma binary_emit rc b idx d p o x y : nm_find d (rc_reg rc) = None ->
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (floating p) (binary_op o) [x;y])))) =
    (pair_load rc p x y ++ binary_lines p o) ++ write_back rc d None.
Proof.
  intro Dest. unfold reinst_lines,rpinst_lines,rlet_lines,rstore_key,pair_load. rewrite Dest, <- (app_assoc _ _ (binary_lines p o)).
  destruct o,p; reflexivity.
Qed.

Lemma binary_step ge f e locals b rest j m d p o x y i h :
  value_x ge e (floating p) x = Some (WInt i) -> value_x ge e (floating p) y = Some (WInt h) ->
  inst_step ge (Semantics.mkFrame f e locals None (Exec b rest j)) m
    (Let d (floating p) (binary_op o) [x;y]) =
    Some (IContinue (put d (WInt (ieee_binary (format_of p) o i h)) e) locals m).
Proof.
  intros X Y. destruct o,p; cbn -[value_x Ops.op_res ieee_binary] in X,Y |- *; rewrite X,Y; reflexivity.
Qed.

Lemma binary_range p o i h : wrap (lane p) i = i -> wrap (lane p) h = h ->
  wrap (lane p) (ieee_binary (format_of p) o i h) = ieee_binary (format_of p) o i h.
Proof.
  intros I H. apply wrap_small. enough (fits (format_of p) (ieee_binary (format_of p) o i h)) by (destruct p; assumption).
  apply ieee_binary_fits; [rewrite <- I|rewrite <- H]; destruct p; apply wrap_range.
Qed.

Lemma binary_trace {rt code} (a : addresses rt code) c lo l rc p o x y left right u :
  let z := lane p in locate rc x = Some left -> locate rc y = Some right ->
  allowed rc c (lc_mem l) u z left -> allowed rc c (lc_mem l) u z right ->
  trace a c lo l (pair_load rc p x y ++ binary_lines p o) u
    (delivered u RAX (ieee_binary (format_of p) o (read_input z left u) (read_input z right u))).
Proof.
  intros z X Y Left Right. eapply trace_app; [exact (load_pair a c lo l rc p x y left right u X Y Left Right)|].
  intros v [(B & M & Other) [I H]].
  eapply scalar_trace with (ops:=[BinaryLane o p XMM1 XMM0; FromXmm z XMM0 RAX]);
    [unfold z; destruct o,p; repeat constructor|].
  unfold z. cbn [fold_left xmm_step]. rewrite I,H. split.
  - split; [exact B|]. split; [exact M|]. intros r Obs Ne. rewrite get_set_reg_other by exact Ne. now apply Other.
  - rewrite lane_output. apply binary_range; apply input_range.
Qed.

Definition choose_binary o := match o with
  | Add => Some FAdd | Sub => Some FSub | Mul => Some FMul | Div => Some FDiv | _ => None end.
Definition binary_ok rc d k o args := match k,choose_binary o,args with
  | (Single|Double),Some _,[x;y] => match nm_find d (rc_reg rc),locate rc x,locate rc y with
    | None,Some _,Some _ => has_location rc d | _,_,_ => false end
  | _,_,_ => false end.
Definition fam_binary_float := let_family binary_ok.

Lemma binary_shape rc d k op args : binary_ok rc d k op args = true ->
  exists p o x y left right, k = floating p /\ op = binary_op o /\ args = [x;y] /\
    nm_find d (rc_reg rc) = None /\ has_location rc d = true /\ locate rc x = Some left /\ locate rc y = Some right.
Proof.
  unfold binary_ok. destruct (choose_binary op) as [o|] eqn:C; [|destruct k; discriminate].
  assert (O : op = binary_op o) by (destruct op; try discriminate; injection C as <-; reflexivity).
  destruct args as [|x [|y [|]]]; try (destruct k; discriminate).
  destruct (nm_find d _) eqn:D; [destruct k; discriminate|].
  destruct (locate rc x) as [s|] eqn:X, (locate rc y) as [t|] eqn:Y; try (destruct k; discriminate).
  destruct k; try discriminate; intro Home; [exists SingleLane|exists DoubleLane];
    exists o,x,y,s,t; repeat split; assumption.
Qed.

Theorem run_binary_float_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_binary_float.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (binary_shape _ _ _ _ _ Ok) as (p & o & x & y & s & t & -> & -> & -> & _).
    destruct p,o; reflexivity. }
  - intros item ord eb off idx d k op args Act Ok.
    destruct (binary_shape _ _ _ _ _ Ok) as (p & o & x & y & s & t & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted.
    rewrite Act,binary_emit by exact Dest. rewrite !Forall_app. repeat split; try apply pair_form.
    + destruct p,o; repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (slot _ _); repeat constructor.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k op args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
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

Theorem run_binary_float {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_binary_float.
Proof. exact (run_binary_float_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module BinaryFloatExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "arithmetic"() -> (RClass L) {
  @"entry": %"s" : Single = Div #0, #0;
            %"m" : Single = Mul %"s", #1065353216;
            %"d" : Double = (ExtF Single) %"m";
            %"a" : Double = Add %"d", %"d";
            %"b" : Double = Sub %"a", %"d";
            %"r" : L = Cast %"b" => ret %"r"
} }].
End BinaryFloatExample.

Example binary_float_selection : let md := BinaryFloatExample.program in
  Validate.valid md = Some true /\
  match force_pieces (module_code_allocated md) with Some _ => True | None => False end /\
  List.length (filter fam_binary_float (items md)) = 4%nat.
Proof. vm_compute. repeat split. Qed.

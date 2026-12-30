(** A shift uses only five or six bits of its count. The emitter
    masks a literal itself and leaves the processor to mask a register.
    Neither path depends on the upper bits of a word home or on a
    [[capability]] for the integer being shifted. *)

From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditCompiler Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectDriver SelectInv SelectCompare Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet SelectALU
  SelectSpill SelectScratch.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition shift_op kind := match kind with ShiftLeft => Shl | ShiftRight => Shr | ShiftSigned => Sar end.
Definition shift_name kind := match kind with ShiftLeft => "shl" | ShiftRight => "shr" | ShiftSigned => "sar" end.
Definition count half y := y mod size_bits (width half).
Definition shifted kind half x n :=
  let z := width half in let p := 2 ^ n in
  match kind with
  | ShiftLeft => wrap z (x*p) | ShiftRight => x/p | ShiftSigned => wrap z (signed_at z x / p) end.

Lemma count_small half y : 0 <= count half y < size_bits (width half).
Proof. apply Z.mod_pos_bound. destruct half; cbn; lia. Qed.

Lemma count_mask half y : count half (wrap S8 y) = count half y /\ count half (wrap S32 y) = count half y.
Proof.
  unfold count,wrap. destruct half; split; apply Z.mod_mod_divide; apply Z.mod_divide; cbn; congruence.
Qed.

Lemma shift_range kind half x n : wrap (width half) x = x -> 0 <= n ->
  wrap (width half) (shifted kind half x n) = shifted kind half x n.
Proof.
  intros X N. destruct kind; cbn [shifted]; try apply wrap_wrap.
  pose proof (wrap_range (width half) x) as R. rewrite X in R.
  assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia). apply wrap_small. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; nia.
Qed.

Definition shifting kind half n r := match kind with
  | ShiftLeft => IShift true (width half) n r | ShiftRight => IShift false (width half) n r
  | ShiftSigned => ISar (width half) n r end.

Definition shift_effect kind half n r h u :=
  match Amd64Step.step h (shifting kind half n r) u with Amd64Step.Next v => v | _ => u end.

Lemma shift_result kind half n r h u :
  exists eff, shift_effect kind half n r h u = set_flags h eff (set_reg (width half) r
    (shifted kind half (get_reg (width half) r u) (count half n)) u).
Proof.
  pose proof (count_small half n) as N. unfold count in *. destruct kind,half;
    cbn [shift_effect shifting shifted width Amd64Step.step] in *;
    rewrite ?Z.shiftl_mul_pow2, ?Z.shiftr_div_pow2 by lia; eexists; reflexivity.
Qed.

Definition target_name (half : bool) dst := if half then target_low dst else target_full dst.

Lemma immediate_shift {rt code} (a : addresses rt code) kind half dst n : 0 <= n < 256 ->
  register_line a (ins (shift_name kind) (class_suffix half) [imm n;reg (target_name half dst)])
    (shift_effect kind half n (target_reg dst)).
Proof.
  intro N. assert (Fit : (0 <=? n) && (n <? 256) = true) by (rewrite andb_true_iff,Z.leb_le,Z.ltb_lt; lia).
  apply andb_true_iff in Fit as [Lo Hi].
  apply ordinary_register with (i:=shifting kind half n (target_reg dst));
    destruct kind,half; try reflexivity; destruct dst as [r|]; try destruct r; lazy -[Z.leb Z.ltb]; now rewrite Lo,Hi.
Qed.

Lemma cl_shift {rt code} (a : addresses rt code) kind half dst :
  register_line a (ins (shift_name kind) (class_suffix half) [reg "cl";reg (target_name half dst)])
    (fun h u => shift_effect kind half (get_reg S8 RCX u) (target_reg dst) h u).
Proof.
  assert (D : file_decode code (ins (shift_name kind) (class_suffix half) [reg "cl";reg (target_name half dst)]) =
    Some (Extra (ShiftCL kind half (target_reg dst)))) by (destruct kind,half,dst as [r|]; try destruct r; reflexivity).
  split.
  - intros. eexists. split; [exact D|]. intros p n need T. discriminate.
  - intros h pc u. rewrite (extra_decoded a _ _ _ _ _ D). destruct kind,half; split; reflexivity.
Qed.

Definition chosen_shift o := match o with
  | Shl => Some ShiftLeft | Shr => Some ShiftRight | Sar => Some ShiftSigned | _ => None end.
Lemma shifted_result kind half dst h u v n : unchanged u v dst ->
  delivered u dst (shifted kind half (get_reg (width half) dst v) (count half n))
    (shift_effect kind half n dst h v).
Proof.
  intro Keep. destruct (shift_result kind half n dst h v) as [eff ->].
  pose proof (delivered_flags half dst v u h eff
    (shifted kind half (get_reg (width half) dst v) (count half n)) Keep) as Done.
  rewrite shift_range in Done by (apply wrap_wrap || apply count_small). exact Done.
Qed.

Definition active_count half y := match y with Const i => negb (count half i =? 0) | _ => true end.
Definition shift_ok rc d k o args := match k,chosen_shift o,args with
  | (W|L),Some _,[x;y] => has_location rc d &&
    match locate rc x,locate rc y with
    | Some _,Some _ => active_count (match k with W => true | _ => false end) y
    | _,_ => false end
  | _,_,_ => false end.
Definition fam_shift := let_family shift_ok.

Lemma shift_shape rc d k o args : shift_ok rc d k o args = true ->
  exists half kind x y p q, k = int_class half /\ o = shift_op kind /\ args = [x;y] /\
    has_location rc d = true /\ locate rc x = Some p /\ locate rc y = Some q /\ active_count half y = true.
Proof.
  unfold shift_ok. destruct (chosen_shift o) as [kind|] eqn:S; [|destruct k; discriminate].
  assert (o = shift_op kind) by (destruct o; try discriminate; injection S as <-; reflexivity). subst o.
  destruct k; try discriminate; destruct args as [|x [|y [|]]]; try discriminate;
    rewrite andb_true_iff; intros [Home Ok]; destruct (locate rc x) as [p|] eqn:X; try discriminate;
    destruct (locate rc y) as [q|] eqn:Y; try discriminate.
  - exists true,kind,x,y,p,q. repeat split; assumption.
  - exists false,kind,x,y,p,q. repeat split; assumption.
Qed.

Definition shift_core rc kind half x y dst := rshift_into rc (shift_name kind) half x y (target_full dst) (target_low dst).

Lemma shift_lines rc b idx d half kind x y :
  let dst := nm_find d (rc_reg rc) in
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) (shift_op kind) [x;y])))) =
    shift_core rc kind half x y dst ++ write_back rc d dst.
Proof.
  cbn zeta. unfold reinst_lines,rpinst_lines,rlet_lines. destruct (nm_find d _) as [r|];
    [rewrite app_nil_r|]; destruct kind,half; reflexivity.
Qed.

Lemma shift_trace {rt code} (a : addresses rt code) c lo l rc kind half x y p q dst u :
  locate rc x = Some p -> locate rc y = Some q -> active_count half y = true ->
  allowed rc c (lc_mem l) u (width half) p -> allowed rc c (lc_mem l) u S32 q ->
  let z := width half in let r := target_reg dst in let lines := shift_core rc kind half x y dst in
  lines <> [] /\ trace a c lo l lines u (delivered u r
    (shifted kind half (read_input z p u) (count half (read_input S32 q u)))).
Proof.
  intros X Y Active Left Right z r lines. unfold lines,shift_core,rshift_into.
  destruct y as [m|i|]; try discriminate.
  - pose proof (stage_operand a c lo l rc (Tmp m) q true "c" RCX u Y Right (or_intror (conj eq_refl eq_refl))) as Stage.
    split; [intro E; apply app_eq_nil in E as [_ E]; apply app_eq_nil in E; discriminate (proj2 E)|].
    eapply trace_app with (mid:=eq (set_reg S64 RCX (read_input S32 q u) u)); [eapply trace_move; [exact Stage|reflexivity]|].
    intros mid <-. destruct (after_stage rc c (lc_mem l) u z p RCX (read_input S32 q u) (or_intror eq_refl) Left) as [Access Same].
    eapply trace_app; [exact (load_first a c lo l rc x p half dst _ X Access)|]. intros v [(B & M & O) [Value Other]].
    apply trace_register. split; [destruct kind; reflexivity|]. eexists. split; [exact (cl_shift a kind half dst)|]. intro h.
    assert (Keep : unchanged u v r).
    { split; [exact B|]. split; [exact M|]. intros s Obs Ne. rewrite O by assumption.
      apply get_set_reg_other. destruct Obs as [->|[->|[g ->]]]; try discriminate. destruct g; discriminate. }
    pose proof (shifted_result kind half r h u v (get_reg S8 RCX v) Keep) as Done.
    assert (Low : count half (get_reg S8 RCX v) = count half (read_input S32 q u)).
    { replace (get_reg S8 RCX v) with (wrap S8 (get_reg z RCX v)) by
        (unfold get_reg,z; rewrite wrap_narrower by (destruct half; cbn; lia); reflexivity).
      unfold z. rewrite Other by (destruct dst as [s|]; [destruct s|]; discriminate).
      rewrite get_set_reg_same,wrap_narrower by (destruct half; cbn; lia). apply count_mask. }
    unfold r in Done. unfold z in Same. now rewrite Value,Same,Low in Done.
  - injection Y as <-. unfold active_count in Active. apply negb_true_iff in Active.
    replace (i mod (if half then 32 else 64)) with (count half i) by (destruct half; reflexivity).
    rewrite Active. split; [intro E; apply app_eq_nil in E; discriminate (proj2 E)|].
    eapply trace_app; [exact (load_first a c lo l rc x p half dst u X Left)|]. intros v [Keep [Value _]].
    assert (Fit : 0 <= count half i < 256) by (pose proof (count_small half i); destruct half; cbn [width size_bits] in *; lia).
    apply trace_register. split; [destruct kind; reflexivity|]. eexists. split; [exact (immediate_shift a kind half dst _ Fit)|]. intro h.
    pose proof (shifted_result kind half _ h u v (count half i) Keep) as Done.
    assert (Twice : count half (count half i) = count half i) by (apply Z.mod_small,count_small).
    rewrite Value,Twice in Done. cbn [read_input]. rewrite (proj2 (count_mask half i)). exact Done.
Qed.

Lemma shift_form code rc kind half x y dst : Forall (fun line => uninterrupted (outside_code code) line = true)
  (shift_core rc kind half x y dst).
Proof.
  assert (Load : Forall (fun line => uninterrupted (outside_code code) line = true)
    (rload_into rc x half (target_full dst) (target_low dst))).
  { unfold rload_into,load_const_reg,with_slot. destruct x; repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
    | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
    end; repeat constructor. }
  unfold shift_core,rshift_into. destruct y; repeat rewrite Forall_app.
  - split; [apply (stage_form _ _ _ true)|]. split; [exact Load|destruct kind; repeat constructor].
  - split; [exact Load|]. destruct (_ =? _); destruct kind; repeat constructor.
  - split; [apply (stage_form _ _ _ true)|]. split; [exact Load|destruct kind; repeat constructor].
Qed.

Theorem run_shift_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_shift.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & x & y & p & q & -> & -> & -> & _).
    destruct half,kind; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & x & y & p & q & -> & -> & -> & _).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,shift_lines. apply Forall_app. split.
    + apply shift_form.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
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

Theorem run_shift {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_shift.
Proof. exact (run_shift_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module CountExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "shift"(L %"x", W %"n") -> (RClass W) {
  @"entry": %"a" : L = Sar %"x", %"n";
            %"b" : L = Shr %"a", #67;
            %"c" : W = Shl %"b", %"b";
            %"d" : W = Sar %"x", #5;
            %"e" : W = Shr %"x", #7;
            %"f" : W = Shl #1, %"n";
            %"g" : W = Shl %"n", #11;
            %"h" : W = Shl %"n", #12;
            %"i" : W = Shl %"n", #13;
            %"j" : W = Shl %"n", #14;
            %"k" : W = Shl %"n", #15;
            %"s" : W = Shr %"c", %"d";
            %"t" : W = Shr %"s", %"e";
            %"u" : W = Shr %"t", %"f";
            %"v" : W = Shr %"u", %"g";
            %"w" : W = Shr %"v", %"h";
            %"p" : W = Shr %"w", %"i";
            %"q" : W = Shr %"p", %"j";
            %"r" : W = Shr %"q", %"k" => ret %"r"
} }].
End CountExample.

Example selected_shifts : Validate.valid CountExample.program = Some true /\
  match force_pieces (module_code_allocated CountExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_shift (items CountExample.program)) = 19%nat.
Proof. vm_compute. repeat split. Qed.

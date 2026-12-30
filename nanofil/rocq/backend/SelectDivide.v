(** The IR defines division by zero and signed overflow, but a bare
    AMD64 divide would fault. We follow the emitter's operand rewrites
    through the whole file and show that every execution delivers the
    IR result. The scratch registers never hold a live [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located LocatedAllocation
  LocatedTyped Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectInv
  SelectLet SelectCompare SelectALU SelectSpill SelectScratch Fuse Amd64Compiled Amd64AuditCompiler
  Amd64Total Amd64DivisionCode Amd64Division Amd64DivisionStep.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Each line must reach the ordinary decoder. In particular, a
    helper or a special file instruction must not intercept it. *)
Section CallerMode.
Context {allow_locals : bool}.

Definition ordinary code line i := match line with
  | Ins _ _ _ => local_call code line = None /\ extra_decode line = None /\ helper_form line = line /\
    is_ret line = false /\ audit_decode line = Some (Ordinary i) /\
    forall u, attempted (Basic (Ordinary i)) u = None
  | _ => False end.

Lemma ordinary_division code sg rem half : Forall2 (ordinary code)
  (division_lines sg rem (int_class half)) (division_code sg rem (width half)).
Proof. destruct sg,rem,half; repeat constructor. Qed.

Lemma trace_ordinary {rt code} (a : addresses rt code) c lo l lines insts u post :
  Forall2 (ordinary code) lines insts ->
  (forall out, runs insts u out -> exists v, out = Amd64Step.Next v /\ post v) ->
  trace a c lo l lines u post.
Proof.
  intro Match. revert u. induction Match as [|line i lines insts E Match IH]; intros u Correct.
  - destruct (Correct _ (runs_done _)) as (v & Eq & End). injection Eq as ->. exact End.
  - destruct line as [| |op suf args|]; try contradiction.
    destruct E as (Call & Extra & Normal & Ret & Decode & Access). split.
    + exists (Basic (Ordinary i)). split.
      * unfold file_decode. now rewrite Call,Extra,Normal,Decode.
      * intros p n need Touch. rewrite file_attempted_basic,Access in Touch. discriminate.
    + intros h pc. destruct (Amd64Step.step h i u) as [v|fault] eqn:Step.
      * exists v. split.
        -- unfold file_step. rewrite Call,Extra,Ret,Normal.
           rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step]. now rewrite Step.
        -- apply IH. intros out Run. apply Correct. eapply runs_step; eassumption.
      * destruct (Correct _ (runs_fault h i insts u fault Step)) as (v & Eq & _). discriminate.
Qed.

Definition quotient_or_remainder sg (rem : bool) z x y :=
  (if rem then machine_remainder else machine_quotient) sg z (safe_dividend sg z x y) (safe_divisor sg z y).

Lemma division_value sg rem half p q u :
  let z := width half in let x := read_input z p u in let y := read_input z q u in
  let result := quotient_or_remainder sg rem z x y in
  Ops.alu (division_op sg rem) (int_class half) [WInt x; WInt y] = Some (WInt result) /\ wrap z result = result.
Proof.
  intros z x y result. assert (Size : class_size (int_class half) = Some z) by (destruct half; reflexivity).
  assert (X : 0 <= x < size_modulus z) by (unfold x; rewrite <- input_range; apply wrap_range).
  assert (Y : 0 <= y < size_modulus z) by (unfold y; rewrite <- input_range; apply wrap_range).
  split.
  - destruct rem; [apply total_remainder_agrees|apply total_quotient_agrees]; assumption.
  - apply wrap_small. unfold result,quotient_or_remainder. destruct rem;
      [apply machine_remainder_range|apply machine_quotient_range];
      [apply safe_dividend_range|apply safe_divisor_safe|apply safe_dividend_range|apply safe_divisor_safe]; assumption.
Qed.

Definition from_rax half dst := match dst with
  | None => []
  | Some r => [ins "mov" (class_suffix half) [reg (reg_name "a" half);reg (hreg_at r half)]] end.

Lemma deliver_rax {rt code} (a : addresses rt code) c lo l half dst u w result :
  wrap (width half) result = result -> unchanged u w RAX /\ regs w RAX = result ->
  trace a c lo l (from_rax half dst) w (delivered u (target_reg dst) result).
Proof.
  intros Small [(Bytes & Map & Other) Value].
  assert (Wide : wrap S64 result = result).
  { rewrite <- Small. apply wrap_wider. destruct half; cbn; lia. }
  destruct dst as [r|].
  - eapply trace_move with (v:=set_reg S64 (home_register r) result w).
    + rewrite <- Small, <- zero_upper. eapply decoded_move with (i:=IMov (width half) (SReg RAX) (home_register r));
        [auto|destruct half,r; reflexivity|intros; discriminate|].
      intro h. cbn [Amd64Step.step source_value]. unfold get_reg. now rewrite Value.
    + split.
      * split; [exact Bytes|]. split; [exact Map|]. intros g Obs Ne. rewrite get_set_reg_other by assumption.
        apply Other; [exact Obs|]. destruct Obs as [->|[->|[h ->]]]; try discriminate. destruct h; discriminate.
      * cbn [target_reg]. now rewrite get_set_reg_same by easy.
  - split; [exact (conj Bytes (conj Map Other))|]. unfold get_reg. cbn [target_reg]. now rewrite Value.
Qed.

Definition divide_core rc sg rem half x y dst :=
  rload rc x (int_class half) "a" ++ rload rc y (int_class half) "c" ++
  division_lines sg rem (int_class half) ++ from_rax half dst.

Lemma divide_lines rc b idx d sg rem half x y :
  let dst := nm_find d (rc_reg rc) in
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) (division_op sg rem) [x;y])))) =
    divide_core rc sg rem half x y dst ++ write_back rc d dst.
Proof.
  cbn zeta. unfold reinst_lines,rpinst_lines,rlet_lines,divide_core.
  destruct (nm_find d _) as [r|]; [rewrite app_nil_r|];
    destruct sg,rem,half; cbv beta iota zeta delta [division_op int_class x87_op float_compute sse_class
      rint_op_into class_half rdivision division_lines from_rax target_full target_low write_back];
    rewrite <- !app_assoc; try reflexivity; destruct r; reflexivity.
Qed.

Lemma divide_trace {rt code} (a : addresses rt code) c lo l rc sg rem half x y p q dst u :
  locate rc x = Some p -> locate rc y = Some q ->
  allowed rc c (lc_mem l) u (width half) p -> allowed rc c (lc_mem l) u (width half) q ->
  let z := width half in let result := quotient_or_remainder sg rem z (read_input z p u) (read_input z q u) in
  let lines := divide_core rc sg rem half x y dst in
  lines <> [] /\ trace a c lo l lines u (delivered u (target_reg dst) result).
Proof.
  intros X Y Left Right z result lines. unfold lines,divide_core.
  set (v := set_reg S64 RAX (read_input z p u) u).
  set (s := set_reg S64 RCX (read_input z q u) v).
  pose proof (stage_operand a c lo l rc x p half "a" RAX u X Left (or_introl (conj eq_refl eq_refl))) as First.
  split; [intro E; apply app_eq_nil in E as [E _]; destruct First as (op & suf & args & Eq & _); congruence|].
  eapply trace_app with (mid:=eq v); [eapply trace_move; [exact First|reflexivity]|]. intros mid <-.
  destruct (after_stage rc c (lc_mem l) u z q RAX (read_input z p u) (or_introl eq_refl) Right) as [Access Same].
  pose proof (stage_operand a c lo l rc y q half "c" RCX v Y Access (or_intror (conj eq_refl eq_refl))) as Second.
  fold v in Same. unfold z in Same. rewrite Same in Second.
  eapply trace_app with (mid:=eq s); [eapply trace_move; [exact Second|reflexivity]|]. intros mid <-.
  destruct (division_value sg rem half p q u) as [Eval Small]. fold z result in Eval,Small.
  eapply trace_app with (mid:=fun w => unchanged u w RAX /\ regs w RAX = result).
  - eapply trace_ordinary; [exact (ordinary_division code sg rem half)|]. intros out Run.
    assert (Size : class_size (int_class half) = Some z) by (destruct half; reflexivity).
    destruct (division_code_keeps_memory sg rem _ z Size s out I Run) as (w & Eq & [Value Scratch] & Bytes & Map).
    exists w. split; [exact Eq|]. split.
    + split; [exact Bytes|]. split; [exact Map|]. intros r Obs Ne. unfold get_reg. rewrite Scratch;
        try (destruct Obs as [->|[->|[g ->]]]; try discriminate; destruct g; discriminate).
      change (get_reg S64 r s = get_reg S64 r u). unfold s,v. rewrite !get_set_reg_other;
        try reflexivity; destruct Obs as [->|[->|[g ->]]]; try discriminate; destruct g; discriminate.
    + unfold s,v in Value. rewrite get_set_reg_other in Value by discriminate.
      rewrite !get_set_reg_same,!input_range in Value by (destruct half; cbn; lia).
      rewrite Eval in Value. now injection Value.
  - intros w. apply deliver_rax. exact Small.
Qed.

(** Both operands reach scratch registers before the first divide
    instruction. Their homes can therefore coincide with the result. *)
Definition chosen_division o := match o with
  | Div => Some (Signed,false) | Rem => Some (Signed,true)
  | Udiv => Some (Unsigned,false) | Urem => Some (Unsigned,true)
  | _ => None end.

Definition divide_ok rc d k o args := match k,chosen_division o,args with
  | (W|L),Some _,[x;y] => has_location rc d &&
    match locate rc x,locate rc y with Some _,Some _ => true | _,_ => false end
  | _,_,_ => false end.
Definition fam_divide := let_family divide_ok.

Lemma divide_shape rc d k o args : divide_ok rc d k o args = true ->
  exists half sg rem x y p q, k = int_class half /\ o = division_op sg rem /\ args = [x;y] /\
    has_location rc d = true /\ locate rc x = Some p /\ locate rc y = Some q.
Proof.
  unfold divide_ok. destruct (chosen_division o) as [[sg rem]|] eqn:S; [|destruct k; discriminate].
  assert (o = division_op sg rem) by (destruct o; try discriminate; injection S as <- <-; reflexivity). subst o.
  destruct k; try discriminate; destruct args as [|x [|y [|]]]; try discriminate;
    rewrite andb_true_iff; intros [Home Ok]; destruct (locate rc x) as [p|] eqn:X; try discriminate;
    destruct (locate rc y) as [q|] eqn:Y; try discriminate.
  - exists true,sg,rem,x,y,p,q. repeat split; assumption.
  - exists false,sg,rem,x,y,p,q. repeat split; assumption.
Qed.

Theorem run_divide_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_divide.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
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
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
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

Theorem run_divide {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_divide.
Proof. exact (run_divide_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module DivideExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "divide"(L %"x", W %"y") -> (RClass W) {
  @"entry": %"a" : L = Div #9223372036854775808, #18446744073709551615;
            %"b" : L = Urem %"x", #0;
            %"c" : W = Rem %"a", %"y";
            %"d" : W = Udiv %"b", %"c" => ret %"d"
} }].
End DivideExample.

Example selected_divisions : Validate.valid DivideExample.program = Some true /\
  match force_pieces (module_code_allocated DivideExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_divide (items DivideExample.program)) = 4%nat.
Proof. vm_compute. repeat split. Qed.

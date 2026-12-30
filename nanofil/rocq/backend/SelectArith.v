(** The allocator can turn an integer sum into an address calculation.
    Even when the processor reads two full registers, only their low
    halves contribute to a word result. The calculation reads no memory
    and needs no [[capability]] for the address it produces. *)

From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditCompiler
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectFlight SelectDriver SelectInv SelectCompare
  Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet Amd64EmitEffective Amd64EmitStack SelectSpill.
From Backend Require RegsProof Amd64EmitOperand.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition add_ok rc d k o args := match k,o,args with
  | (W|L),Add,[Tmp n;y] =>
    match nm_find n (rc_reg rc), nm_find d (rc_reg rc), rhs rc (match k with W => true | _ => false end) y with
    | Some _,Some _,Some (_,SReg _) => true
    | Some _,Some _,Some (_,SImm i) => negb (i =? 0)
    | _,_,_ => false end
  | _,_,_ => false end.

Definition fam_add := let_family add_ok.

Section Lines.
Context {rt code} (a : addresses rt code).

(** Both forms of addition write the same bits. Only the two-address
    instruction changes the flags, which the next cut ignores. *)
Definition sum_line half dst x y lines :=
  exists op suf args (effect : havoc -> machine -> machine),
    lines = [Ins op (Some suf) args] /\
    uninterrupted (outside_code code) (Ins op (Some suf) args) = true /\
    register_line a (Ins op (Some suf) args) effect /\
    forall h u, let z := width half in
      let v := set_reg S64 (target_reg dst) (wrap z (get_reg z (home_register x) u + source_value z y u)) u in
      effect h u = v \/ exists flags, effect h u = set_flags h flags v.

Lemma inplace half dst arg src :
  audit_decode (ins "add" (class_suffix half) [arg;reg (hreg_at dst half)]) =
    Some (Ordinary (IBinary BAdd (width half) src (home_register dst))) ->
  sum_line half (Some dst) dst src [ins "add" (class_suffix half) [arg;reg (hreg_at dst half)]].
Proof.
  intro Decode. set (z := width half). set (r := home_register dst).
  exists "add",(class_suffix half),[arg;reg (hreg_at dst half)],
    (fun h u => set_flags h (binary_flags BAdd z (get_reg z r u) (source_value z src u))
      (set_reg z r (wrap z (get_reg z r u + source_value z src u)) u)).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - apply ordinary_register with (i:=IBinary BAdd z src r); try reflexivity; try exact Decode.
    destruct arg,half; reflexivity.
  - intros h u v. right. unfold z,v. rewrite zero_upper. eexists; reflexivity.
Qed.

Lemma low_sum x y : wrap S32 (wrap S64 x + y) = wrap S32 (x + y).
Proof. rewrite <- (wrap_add_l S32 (wrap S64 x)), wrap_narrower, wrap_add_l by (cbn; lia). reflexivity. Qed.

Definition destination dst (half : bool) := if half then target_low dst else target_full dst.

Lemma addr_line half dst x iv : fits_signed S32 iv = true ->
  sum_line half dst x (SImm iv) [ins "lea" (class_suffix half) [Layout.mem iv (hreg64 x);reg (destination dst half)]].
Proof.
  intro Fits. set (addr := mkAddress (home_register x) iv).
  exists "lea",(class_suffix half),[Layout.mem iv (hreg64 x);reg (destination dst half)],
    (fun _ u => set_reg (width half) (target_reg dst) (effective_address addr u) u).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - destruct half.
    + apply ordinary_register with (i:=ILea32 addr (target_reg dst)); try reflexivity.
      unfold addr. destruct dst as [r|]; [destruct r|]; destruct x; lazy -[fits_signed]; now rewrite Fits.
    + assert (D : audit_decode (ins "lea" "q" [Layout.mem iv (hreg64 x);reg (target_full dst)]) =
        Some (Lea addr (target_reg dst))).
      { unfold addr. destruct dst as [r|]; [destruct r|]; destruct x; lazy -[fits_signed]; now rewrite Fits. }
      change (audit_decode (Ins "lea" (Some (class_suffix false)) [Layout.mem iv (hreg64 x);reg (destination dst false)]) =
        Some (Lea addr (target_reg dst))) in D.
      split.
      * intros. exists (Basic (Lea addr (target_reg dst))). split.
        -- unfold file_decode. cbn [ins local_call extra_decode helper_form]. now rewrite D.
        -- intros p n need T. rewrite file_attempted_basic in T. discriminate.
      * intros h pc u. split; [|reflexivity]. unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
        rewrite (audit_decode_sound rt h _ _ _ D). reflexivity.
  - intros h u v. left. unfold v,addr,effective_address,get_reg,set_reg.
    destruct half; cbn [width merge_reg source_value address_base address_displacement];
      rewrite ?wrap_wrap, ?(wrap_wider S32 S64), ?(wrap_narrower S32 S64), !wrap_add_l, !wrap_add_r, ?low_sum by (cbn; lia); reflexivity.
Qed.

Lemma index_line half dst x y :
  sum_line half dst x (SReg (home_register y)) [ins "lea" (class_suffix half)
    [mem_index 0 (hreg64 x) (hreg64 y);reg (destination dst half)]].
Proof.
  set (addr := mkAddress (home_register x) 0).
  exists "lea",(class_suffix half),[mem_index 0 (hreg64 x) (hreg64 y);reg (destination dst half)],
    (fun _ u => set_reg (width half) (target_reg dst)
      (if half then effective_address addr u + get_reg S64 (home_register y) u else indexed_target addr (home_register y) u) u).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - pose proof (home_spelling x) as X. pose proof (home_spelling y) as Y. unfold spells in X,Y.
    destruct half.
    + apply ordinary_register with (i:=ILeaIndex32 addr (home_register y) (target_reg dst)); try reflexivity.
      assert (D : register (target_low dst) = Some (S32,target_reg dst)) by (destruct dst as [r|]; [destruct r|]; reflexivity).
      unfold addr. lazy -[register gpr_eqb hreg64 target_low target_reg home_register].
      now rewrite X,Y,D,index_ok.
    + assert (D : audit_decode (Ins "lea" (Some (class_suffix false))
        [mem_index 0 (hreg64 x) (hreg64 y);reg (destination dst false)]) =
        Some (IndexedLea addr (home_register y) (target_reg dst))).
      { assert (D : register (target_full dst) = Some (S64,target_reg dst)) by (destruct dst as [r|]; [destruct r|]; reflexivity).
        unfold addr. lazy -[register gpr_eqb hreg64 target_full target_reg home_register]. now rewrite X,Y,D,index_ok. }
      split.
      * intros. exists (Basic (IndexedLea addr (home_register y) (target_reg dst))). split.
        -- unfold file_decode. cbn [ins local_call extra_decode helper_form]. now rewrite D.
        -- intros p n need T. rewrite file_attempted_basic in T. discriminate.
      * intros h pc u. split; [|reflexivity]. unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
        rewrite (audit_decode_sound rt h _ _ _ D). reflexivity.
  - intros h u v. left. unfold v,addr,indexed_target,effective_address,set_reg.
    destruct half; cbn [width merge_reg source_value address_base address_displacement];
      unfold get_reg; rewrite Z.add_0_r, ?wrap_wrap, ?(wrap_wider S32 S64) by (cbn; lia);
      repeat rewrite wrap_add_l; repeat rewrite wrap_add_r; try reflexivity.
    rewrite low_sum, (Z.add_comm _ (wrap S64 _)), low_sum, Z.add_comm. reflexivity.
Qed.

Lemma add_lines rc d b idx half n y x dst arg src :
  nm_find n (rc_reg rc) = Some x -> nm_find d (rc_reg rc) = Some dst ->
  rhs rc half y = Some (arg,src) -> (match src with SImm iv => negb (iv =? 0) | _ => true end) = true ->
  sum_line half (Some dst) x src (reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) Add [Tmp n;y]))))).
Proof.
  intros X D Y Nonzero.
  replace (reinst_lines _ _ _) with (radd_into rc half (Tmp n) y (Some dst) (hreg64 dst) (hreg32 dst))
    by (destruct half; unfold reinst_lines,rpinst_lines,rlet_lines; rewrite D; reflexivity).
  unfold rhs in Y. destruct y as [m|i|]; try discriminate.
  - destruct (nm_find m (rc_reg rc)) as [r|] eqn:R; try discriminate. injection Y as <- <-.
    unfold radd_into. rewrite X,R. destruct (String.eqb (hreg64 x) (hreg64 dst)) eqn:E.
    + assert (x = dst) by (destruct x,dst; discriminate || reflexivity). subst x.
      apply inplace. destruct half,r,dst; reflexivity.
    + destruct (String.eqb (hreg64 r) (hreg64 dst)) eqn:F; [|apply index_line].
      assert (r = dst) by (destruct r,dst; discriminate || reflexivity). subst r.
      pose proof (inplace half dst (reg (hreg_at x half)) (SReg (home_register x))
        ltac:(destruct half,x,dst; reflexivity)) as Swap.
      unfold sum_line in *. cbn [source_value] in *. now setoid_rewrite Z.add_comm.
  - destruct (integer_immediate half i) as [iv|] eqn:I; try discriminate. injection Y as <- <-.
    apply negb_true_iff in Nonzero. unfold radd_into. rewrite X,I,Nonzero.
    pose proof (selected_displacement _ _ _ I) as Fits.
    destruct (String.eqb (hreg64 x) (hreg64 dst)) eqn:E; [|now apply addr_line].
    assert (x = dst) by (destruct x,dst; discriminate || reflexivity). subst x.
    apply inplace. pose proof (displacement_fits half _ Fits) as Fit.
    destruct half,dst; unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite Fit.
Qed.

Lemma add_shape rc d k o args : add_ok rc d k o args = true ->
  exists half n y x dst arg src, k = int_class half /\ o = Add /\ args = [Tmp n;y] /\
    nm_find n (rc_reg rc) = Some x /\ nm_find d (rc_reg rc) = Some dst /\
    rhs rc half y = Some (arg,src) /\ (match src with SImm iv => negb (iv =? 0) | _ => true end) = true.
Proof.
  unfold add_ok. destruct k; try discriminate; destruct o; try discriminate;
    destruct args as [|[n| |] [|y [|]]]; try discriminate;
    destruct (nm_find n _) as [x|] eqn:X; try discriminate; destruct (nm_find d _) as [dst|] eqn:D; try discriminate.
  - destruct (rhs rc true y) as [[arg src]|] eqn:R; try discriminate.
    intro H. exists true,n,y,x,dst,arg,src. repeat split; assumption.
  - destruct (rhs rc false y) as [[arg src]|] eqn:R; try discriminate.
    intro H. exists false,n,y,x,dst,arg,src. repeat split; assumption.
Qed.
End Lines.

Theorem run_add_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_add.
Proof.
  intros V Plain Keep Built Typed. apply run_let_by.
  { apply let_stays. intros rc d k op args Ok.
    destruct (add_shape _ _ _ _ _ Ok) as (half & n & y & x & dst & arg & src & -> & -> & -> & _).
    destruct half; reflexivity. }
  - apply (integer_sites_by w md outputs a ge route _ V Plain Keep Built Typed).
    intros item ord eb off idx d k o args Act Ok.
    destruct (add_shape _ _ _ _ _ Ok) as (half & n & y & x & dst & arg & src & -> & -> & -> & X & D & Y & Nz).
    split; [destruct half; auto|]. split.
    + intros f Valid t Use. destruct half; cbn [int_class Validate.valid_inst op_arg_classes combine forallb fst snd] in Valid;
        repeat rewrite andb_true_iff in Valid; destruct Valid as [_ [_ [A [B _]]]];
        destruct Use as [Eq|[Eq|[]]]; [injection Eq as <-|subst y|injection Eq as <-|subst y];
        eapply integer_use; [|exact A| |exact B| |exact A| |exact B]; unfold operand_class; cbn; auto.
    + destruct (add_lines a _ _ (eb_label eb) idx _ _ _ _ _ _ _ X D Y Nz) as (op & suf & operands & effect & Lines & No & _).
      unfold resumes,emitted. rewrite Act,Lines. unfold numbered. now rewrite (uninterrupted_line _ md _ No).
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (add_shape _ _ _ _ _ Ok) as (half & n & y & x & dst & arg & src & -> & -> & -> & X & D & Y & Nz).
    destruct (add_lines a _ _ b idx _ _ _ _ _ _ _ X D Y Nz) as (op & suf & operands & effect & Lines & _ & Line & Run).
    cbn zeta. rewrite Lines. split; [discriminate|]. intros _ Rep post pc _. split; [apply Line|].
    intro h. rewrite (proj1 (proj2 Line h pc u)).
    replace (operand_class Add (int_class half)) with (int_class half) in Input by (destruct half; reflexivity).
    replace (integer_size (int_class half)) with (width half) in Input by (destruct half; reflexivity).
    pose proof (Input n (or_introl eq_refl) x X) as Left.
    destruct (direct_rhs rc half y arg src ge (view pm st) u Y
      (fun t Eq => Input t (or_intror (or_introl Eq)))) as (_ & Right & _).
    set (v := wrap (width half) (get_reg (width half) (home_register x) u + source_value (width half) src u)).
    set (i := Let d (int_class half) Add [Tmp n;y]).
    assert (Eval : inst_step ge (frame_of lo (mkLFrame f st locals None (Exec b (i::locs ++ rest) j))) m i =
        Some (IContinue (put d (WInt v) (view pm st)) locals m)).
    { unfold i,pm in *. destruct half; cbn -[value_x view lo_place get_reg source_value] in Left,Right |- *;
        rewrite Left,Right; reflexivity. }
    destruct (Home dst D) as [Place Saved].
    assert (Finish : forall t, bytes t = bytes u -> mapped t = mapped u ->
      (forall s, body pm rc s st u -> body pm rc s st t) -> exists next,
      lreachable ge lo (cursor f st locals cs b (i::locs ++ rest) j m fuel) next /\
      post None next (set_reg S64 (home_register dst) v t)).
    { intros t Bytes Map Body. exact (write_result md entry ge f pl rc st locals cs b locs rest j m fuel d (int_class half)
        Add [Tmp n;y] u t dst v Skip Plan Context ltac:(destruct half; auto) Member Unique Place Saved Rep Bytes Map Body
        ltac:(unfold v; destruct half; apply wrap_wrap) Eval). }
    destruct (Run h u) as [->|[eff ->]].
    + destruct (Finish u eq_refl eq_refl (fun _ H => H)) as (next & Path & End).
      exists next. split; [exact Path|]. left. split; [reflexivity|exact End].
    + destruct (Finish (set_flags h eff u) eq_refl eq_refl (fun _ H => flags_body _ _ _ _ _ _ _ H)) as (next & Path & End).
      exists next. split; [exact Path|]. left. split; [reflexivity|exact End].
Qed.

Theorem run_add {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_add.
Proof. exact (run_add_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module AddExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "sum"(L %"x", L %"y") -> (RClass W) {
  @"entry": %"s" : L = Add %"x", %"y";
            %"w" : W = Add %"s", #4294967295 => ret %"w"
} }].
End AddExample.

Example selected_sums : Validate.valid AddExample.program = Some true /\
  match force_pieces (module_code_allocated AddExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_add (items AddExample.program)) = 2%nat.
Proof. vm_compute. repeat split. Qed.

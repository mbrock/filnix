(** An extension reads the low byte, halfword or word of a register.
    The processor clears the high half on a 32-bit write, so an
    unsigned extension can produce a 64-bit result with a 32-bit move. *)

From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64StaticUsesLines Amd64AuditDecode Amd64AuditCompiler Amd64File Located
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectInv SelectCompare
  Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet.
From Nanofil Require Validate.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition extend_ok rc d k o args := match o,args with
  | Ext t,[Tmp n] =>
    match k,ext_op t k,nm_find n (rc_reg rc),nm_find d (rc_reg rc) with
    | (W|L),Some _,Some _,Some _ => true
    | _,_,_,_ => false end
  | _,_ => false end.

Definition fam_extend := let_family extend_ok.

Definition extending t half src dst := match t with
  | Sb => IMovsx S8 (width half) src dst | Sh => IMovsx S16 (width half) src dst
  | Sw => IMovsx S32 S64 src dst | Ub => IMovzx S8 S32 src dst
  | Uh => IMovzx S16 S32 src dst | Uw => IMov S32 (SReg src) dst end.

(** Narrowing the source to the IR word size before the extension
    preserves every bit that the selected instruction reads. *)
Lemma extend_step t half op suf to_a src dst h u :
  ext_op t (int_class half) = Some (op,suf,to_a) ->
  Amd64Step.step h (extending t half src dst) u = Amd64Step.Next
    (set_reg S64 dst (wrap (width half) (extension t (get_reg S32 src u))) u).
Proof.
  assert (Read : forall x, extension t x = match t with
    | Sw => signed_at S32 x | Uw => wrap S32 x | Sh => signed_at S16 x
    | Uh => wrap S16 x | Sb => signed_at S8 x | Ub => wrap S8 x end) by (destruct t; reflexivity).
  intro Form. rewrite Read. destruct t,half; try discriminate;
    cbn [extending Amd64Step.step width size_ltb source_value]; unfold set_reg, get_reg;
    cbn [merge_reg]; unfold signed_at,sign_bit;
    rewrite ?(wrap_narrower S16 S32), ?(wrap_narrower S8 S32), ?wrap_wrap by (cbn; lia);
    repeat rewrite wrap_wider by (cbn; lia); reflexivity.
Qed.

Lemma extend_line {rt code} (a : addresses rt code) t half op suf to_a src dst :
  ext_op t (int_class half) = Some (op,suf,to_a) ->
  register_line a (ins op suf [reg (hreg_ext_from src t);
    reg (if String.eqb to_a "eax" then hreg32 dst else hreg64 dst)])
    (fun _ u => set_reg S64 (home_register dst)
      (wrap (width half) (extension t (get_reg S32 (home_register src) u))) u).
Proof.
  intro Form. apply ordinary_register with (i:=extending t half (home_register src) (home_register dst));
    try reflexivity; try (intros; eapply extend_step; exact Form);
    destruct t,half; try discriminate; injection Form as <- <- <-; try reflexivity;
    destruct src,dst; reflexivity.
Qed.

(** The move advances one located instruction. The destination may
    be the source register, since the read precedes the write. *)
Theorem extend_register {result : FileCall.exit_contract} md c entry {rt code} (a : addresses rt code) ge pl rc idx f st locals cs b locs rest j m fuel
    d half t n u src dst op suf to_a :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in let k := int_class half in
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  prepared_insts locs = [] -> ext_op t k = Some (op,suf,to_a) -> nm_find n (rc_reg rc) = Some src -> nm_find d (rc_reg rc) = Some dst ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) -> pm_home pm d = HReg dst ->
  (In dst callee_saved_hregs -> exists off, In (dst,off) (rc_saves rc)) ->
  value_x ge (view pm st) W (Tmp n) = Some (WInt (get_reg S32 (home_register src) u)) ->
  let i := Let d k (Ext t) [Tmp n] in let lines := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
  lines <> [] /\ private_impl result md c entry a ge lo lines
    (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel).
Proof.
  intros sy lo pm k Plan Context Skip Form Src Dst Member Unique Home Saved Input i lines.
  pose proof (extend_line a t half op suf to_a src dst Form) as Move.
  assert (Lines : lines = [ins op suf [reg (hreg_ext_from src t);
    reg (if String.eqb to_a "eax" then hreg32 dst else hreg64 dst)]]).
  { unfold lines,i,k,int_class in *. destruct half; unfold reinst_lines,rpinst_lines,rlet_lines;
      rewrite Dst; cbn [x87_op float_compute rint_op_into class_half]; unfold rext_into;
      rewrite Form,Src; reflexivity. }
  rewrite Lines. split; [discriminate|].
  - intros _ Rep post pc _. split; [apply Move|]. intro h. rewrite (proj1 (proj2 Move h pc u)).
    set (x := wrap (width half) (extension t (get_reg S32 (home_register src) u))).
    assert (Eval : inst_step ge (frame_of lo (mkLFrame f st locals None (Exec b (i::locs ++ rest) j))) m i =
      Some (IContinue (put d (WInt x) (view pm st)) locals m)).
    { unfold i,k,pm in *. destruct half; cbn -[value_x view lo_place] in Input |- *; rewrite Input; reflexivity. }
    destruct (write_result md entry ge f pl rc st locals cs b locs rest j m fuel d k (Ext t) [Tmp n] u u dst x Skip Plan Context
      ltac:(destruct half; auto) Member Unique Home Saved Rep eq_refl eq_refl (fun _ H => H)
      ltac:(unfold k, x; destruct half; apply wrap_wrap) Eval) as (next & Path & End).
    exists next. split; [exact Path|]. left. split; [reflexivity|exact End].
Qed.

Lemma extend_form md outputs x ord eb off idx d k o args :
  action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  extend_ok (context x) d k o args = true ->
  (k = W \/ k = L) /\ integer_args md d k o args /\ resumes outputs md x = [].
Proof.
  intros Act Ok. unfold extend_ok in Ok. destruct o; try discriminate. destruct args as [|[n| |] [|]]; try discriminate.
  match type of Act with context [Ext ?t] => rename t into how end.
  destruct k; try discriminate; split; [auto|split|auto|split].
  1,3: intros f Valid t [Eq|[]]; injection Eq as <-;
    cbn [Validate.valid_inst op_arg_classes combine forallb fst snd] in Valid;
    repeat rewrite andb_true_iff in Valid; apply (integer_use f n W); tauto.
  all: unfold resumes,emitted; rewrite Act; unfold reinst_lines,rpinst_lines,rlet_lines;
    destruct (nm_find d (rc_reg (context x))) as [dest|] eqn:Dst;
    cbn [x87_op float_compute rint_op_into class_half]; unfold rext_into;
    destruct (nm_find n (rc_reg (context x))) as [src|] eqn:Src;
    destruct how; discriminate || reflexivity.
Qed.

Theorem run_extend_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_extend.
Proof.
  intros V Plain Keep Built Typed. apply run_let_by; [|exact (integer_sites_by w md outputs a ge route _ V Plain Keep Built Typed (extend_form md outputs))|].
  { apply let_stays. intros rc d k op args Ok.
    destruct op; try discriminate. destruct args as [|[n| |] [|]]; try discriminate. destruct k; discriminate || reflexivity. }
  intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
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

Theorem run_extend {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_extend.
Proof. exact (run_extend_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

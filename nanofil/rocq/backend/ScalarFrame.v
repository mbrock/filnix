(** The emitter first generates the body with a linked frame. It can
    omit the link only if that body contains no calls. A scalar call
    therefore forces a frame even when the selector cannot handle its
    arguments or its result. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Layout Amd64Survives
  Amd64StaticUsesLines SelectDriver SelectWindows SelectLayout SelectRep SelectFamilies
  SelectInvoke SelectImportLane.
From Backend Require SelectObligations SelectDirectPacket.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Register allocation adds space for saved registers before it rounds
    the frame size. The number of spills cannot change the alignment. *)
Lemma alignment sy f pl rc : allocated_context sy f pl = Some rc -> depth rc mod 16 = 0.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
  intro C. injection C as <-. unfold depth. cbn [rc_cx]. unfold build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] bytes].
  destruct (place_callee_saves _ _ _) as [saves size].
  destruct (fold_left (lower_slot _) _ _) as [roots offset]. apply round16_bounds.
Qed.

(** A call in any selected instruction suffices. We ask about the trial
    context because it determines whether the compiler emits a second body. *)
Lemma linked sy f pl rc eb op : allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> In op (eb_insts eb) ->
  (forall trial, lines_reach_safepoint (reinst_lines trial (eb_label eb) op) = true) ->
  rc_framed rc = true.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
  intros C B I Calls. injection C as <-. cbn [rc_framed].
  match goal with |- lines_reach_safepoint (reblocks_lines_acc ?trial _ _) = true =>
    destruct (emitted_instruction trial _ [] eb op B I) as (pre & post & Body);
    specialize (Calls trial) end.
  rewrite Body. unfold lines_reach_safepoint in *. now rewrite !existsb_app,Calls,orb_true_r.
Qed.

Lemma calls rc b idx d name sig args :
  lines_reach_safepoint (reinst_lines rc b (scalar_op idx d name sig args)) = true.
Proof.
  unfold scalar_op,named_op,lines_reach_safepoint.
  cbn [reinst_lines rpinst_lines flat_map raction_lines].
  destruct (private_callee rc name); unfold rprivate_call,rfast_call;
    destruct (typed_locations _ _) as [[ls ns] nx]; cbn [entry_call];
    rewrite !existsb_app; cbn [existsb]; now rewrite ?orb_true_r.
Qed.

(** The source block has the same ordinal as its emitted block. The
    frame and the alignment follow from membership in the allocated
    plan, without a successful family check or an execution history. *)
Theorem facts md x n eb off op idx d name sig args : In x (items md) ->
  action x = Instruction n eb off op -> decode_scalar op = Some (idx,d,name,sig,args) ->
  rc_framed (context x) = true /\ depth (context x) mod 16 = 0 /\
  exists b gs, nth_error (fn_blocks (fn x)) n = Some b /\ aligned (lowered x) b eb gs /\
    nth_error (eb_insts eb) off = Some op.
Proof.
  intros X Act Decode. destruct (item_facts _ _ X) as (_ & _ & L & C & Member).
  apply SelectObligations.actions in Member as (a & Eq & Req).
  apply (f_equal action) in Eq. cbn [action] in Eq. subst a. rewrite Act in Req.
  destruct Req as [Bad|[[_ Bad]|(j & block & At & [[_ Bad]|[(k & instr & Op & E)|Bad]])]];
    try discriminate. injection E as <- <- <- <-.
  split.
  - apply decode_spec in Decode. subst op. eapply linked; [exact C|eapply nth_error_In; exact At|
      eapply nth_error_In; exact Op|intro; apply calls].
  - split; [eapply alignment; exact C|]. pose proof (lower_aligned _ _ _ L) as Blocks.
    clear -Blocks At Op. unfold aligned_function in Blocks. revert n At.
    induction Blocks as [|b e bs es [gs Match] More IH]; intros [|n] At; try discriminate.
    + injection At as ->. exists b,gs. exact (conj eq_refl (conj Match Op)).
    + exact (IH n At).
Qed.

(** Only the remaining tests need evidence from the source, the homes
    of the operands, or the callee. Both modes use the same frame. *)
Theorem residual locals md x n eb off op idx d name sig args b : In x (items md) ->
  action x = Instruction n eb off op -> decode_scalar op = Some (idx,d,name,sig,args) ->
  nth_error (fn_blocks (fn x)) n = Some b ->
  let rc := context x in
  let private := private_callee rc name in
  let target := if private then private_label (name_text name) else impl_symbol sig (name_text name) in
  fam_call_for locals md x =
    (no_local_objects (fn x) || (locals && done_call b eb off)) &&
    local_destination x d && forallb (mixed_argument x) args &&
    SelectDirectPacket.supports private (Abi.fast_args args) &&
    ScalarSaved.direct_source (SelectDirect.call_suffix b eb off) rc d name args &&
    scalar_target md private target name args (type_of rc d).
Proof.
  intros X Act Dec B. destruct (facts _ _ _ _ _ _ _ _ _ _ _ X Act Dec) as (Frame & Size & _).
  unfold fam_call_for. rewrite Act,Dec,B,Frame,Size,Z.eqb_refl,!andb_true_r. reflexivity.
Qed.

(** A function can return a pair of longs or one floating-point value
    without a buffer. Both sequences take two moves before the callee
    restores the caller's [[frame]]. No home uses a result register. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64Xmm Amd64File Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectCopy SelectMoves SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Return.
Context {functions : FileCall.table} {result : FileCall.exit_contract}
  (md : Syntax.module) (c : function_call) {rt code} (a : addresses rt code)
  (ge : genv) (lo : layout) (rc : rctx) (f : func) (st : store) (locals : list (name * option Z))
  (b : name) (m : Memory.mem) (fuel : Z) (u : machine).
Let s := call_machine c.
Let e := view (lo_place lo f) st.
Context (Area : exit_area rc s u) (Frame : frame rc s u) (Entry : call_function c = f)
  (External : returns_outside a c) (K : Z -> Prop) (ro : Z -> bool) (arrays : Z -> Z)
  (Heap : private_heap s K m ro arrays u).

(** The first load writes RDX. Even if both operands name the same
    temporary, the second load still reads the original value. *)
Lemma longs prefix left right x y :
  let j := JRets [left;right] in let first := at_inst f st locals [] b prefix j m fuel in
  let last := at_inst f st locals [] b [] j m fuel in
  (exists m', invalidate_locals locals m = Some m') ->
  fn_ret f = RTuple [L;L] -> input_word false rc s u e left x -> input_word false rc s u e right y ->
  lreachable ge lo first last ->
  reports functions result ge lo c last u K ro (Rets [WInt (wrap S64 x);WInt (wrap S64 y)]) (wrap S64 (wrap S64 y)) ->
  implements result md c a ge lo (rejump_lines rc b None (EJumpPlain (PReturnRegisters [left;right])))
    first u (fun _ _ => False).
Proof.
  intros j first last [after Free] Sig Left Right Path Report _ _ post.
  set (v := set_reg S64 RDX (wrap S64 x) u).
  assert (Still : input_word false rc s v e right y).
  { destruct right as [n| |]; [|exact Right|exact Right]. destruct Right as [Value Loc]. split; [exact Value|].
    destruct (nm_find n _) as [r|]; [destruct r; exact Loc|].
    destruct Loc as (off & Slot & Ok & ->). exists off. split; [exact Slot|]. split; [destruct Ok; constructor; assumption|reflexivity]. }
  destruct (return_load a c lo first rc u e left x false "d" RDX (or_introl (conj eq_refl eq_refl)) Left (proj1 Frame))
    as (op & suf & args & Load & Safe & Step).
  destruct (return_load a c lo first rc v e right y false "c" RCX (or_intror (or_introl (conj eq_refl eq_refl))) Still (proj1 Frame))
    as (op' & suf' & args' & Load' & Safe' & Step').
  cbn [rejump_lines rpjump_lines]. rewrite Load,Load'. intros pc Here.
  split; [exact Safe|]. intro h. rewrite Step. exists first. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [exact Safe'|]. intro h'. fold v. rewrite Step'. exists last. split; [exact Path|]. left. split; [reflexivity|].
  refine (epilogue a c ge lo post last rc (set_reg S64 RCX (wrap S64 y) v) _ _ last
    (Rets [WInt (wrap S64 x);WInt (wrap S64 y)]) K ro arrays External _ (rt_refl _ _ _) _ Heap I _ I Report).
  - destruct Area. constructor; assumption.
  - destruct Frame as (BP & SP & TP & Regs & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
    split; [|exact Words]. intros r CS Miss. specialize (Regs r CS Miss). destruct r; exact Regs.
  - exists st. split; [apply loses_same|].
    change (Semantics.step ge (mkConfig (Semantics.mkFrame f e locals None (Exec b [] j)) [] m fuel) =
      Done (Rets [WInt (wrap S64 x); WInt (wrap S64 y)])).
    pose proof (input_value _ _ _ ge _ _ _ false Left) as A. pose proof (input_value _ _ _ ge _ _ _ false Right) as B.
    cbn -[value_x e] in A,B |- *. rewrite Sig. cbn -[value_x e]. rewrite A,B.
    unfold return_step. cbn -[invalidate_locals]. now rewrite Free.
  - intros t _ Flag D C _. rewrite Entry,Sig. cbn [FileCall.registers]. rewrite D,C. split; [exact Flag|].
    unfold v. rewrite get_set_reg_other by discriminate. rewrite !get_set_reg_same by easy. now rewrite !wrap_wrap.
Qed.

(** The caller reads only the low lane of XMM0. Clearing the exception
    flag overwrites the scratch copy in RAX after the transfer. *)
Lemma floating prefix (half : bool) src x :
  let k := if half then Single else Double in let first := at_inst f st locals [] b prefix (JRet src) m fuel in
  let last := at_inst f st locals [] b [] (JRet src) m fuel in
  (exists m', invalidate_locals locals m = Some m') ->
  fn_ret f = RClass k -> input_word half rc s u e src x -> lreachable ge lo first last ->
  reports functions result ge lo c last u K ro (Ret (WInt (wrap (width half) x))) (get_reg S64 RCX u) ->
  implements result md c a ge lo (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Registers)))
    first u (fun _ _ => False).
Proof.
  intros k first last [after Free] Sig Input Path Report _ _ post.
  set (z := width half). set (y := wrap z x). set (v := set_reg S64 RAX y u).
  assert (Value : value_x ge e k src = Some (WInt y)).
  { pose proof (input_value _ _ _ ge _ _ _ half Input) as Read. unfold value_x in *.
    destruct src as [n| |]; [destruct (lookup n e) as [[i| |]|]| |contradiction]; destruct half; discriminate || exact Read. }
  destruct (return_load a c lo first rc u e src x half "a" RAX (or_intror (or_intror (conj eq_refl eq_refl))) Input (proj1 Frame))
    as (op & suf & args & Load & Safe & Step).
  set (line := ins0 (Layout.xmm_move k) [reg (reg_name "a" half);reg "xmm0"]).
  assert (Decode : file_decode code line = Some (Extra (Scalar (ToXmm z RAX XMM0)))) by (destruct half; reflexivity).
  assert (Lines : rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Registers)) =
    rload rc src (if half then W else L) "a" ++ line :: (rframe_pop rc ++ rsuccess rc Registers))
    by (destruct half; cbn [k rejump_lines rpjump_lines rret_value]; rewrite <- app_assoc; reflexivity).
  rewrite Lines,Load. intros pc Here. split; [exact Safe|]. intro h. rewrite Step. exists first.
  split; [apply rt_refl|]. left. split; [reflexivity|]. split.
  - exists (Extra (Scalar (ToXmm z RAX XMM0))). split; [exact Decode|]. intros; discriminate.
  - intro h'. fold z y v. rewrite (proj1 (scalar_progress a h' (S pc) _ _ v Decode)).
    exists last. split; [exact Path|]. left. split; [reflexivity|].
    refine (epilogue a c ge lo post last rc (xmm_step (ToXmm z RAX XMM0) v) _ _ last (Ret (WInt y)) K ro arrays
      External _ (rt_refl _ _ _) _ Heap I _ I Report).
    + destruct Area. constructor; assumption.
    + destruct Frame as (BP & SP & TP & Regs & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
      split; [|exact Words]. intros r CS Miss. specialize (Regs r CS Miss). destruct r; exact Regs.
    + exists st. split; [apply loses_same|].
      change (Semantics.step ge (mkConfig (Semantics.mkFrame f e locals None (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WInt y))).
      cbn -[value_x e]. rewrite Sig. cbn -[value_x e]. rewrite Value.
      unfold return_step. cbn -[invalidate_locals]. now rewrite Free.
    + intros t _ Flag _ _ X. rewrite Entry,Sig. unfold k. destruct half; split; try exact Flag; rewrite X;
        unfold v,y,z; cbn [xmm_step set_xmm xmm_bits width]; rewrite get_set_reg_same by (cbn; lia);
        destruct (xmm_eq XMM0 XMM0); try contradiction; rewrite !wrap_wrap; try reflexivity;
        repeat rewrite wrap_narrower by (cbn; lia); reflexivity.
Qed.
End Return.

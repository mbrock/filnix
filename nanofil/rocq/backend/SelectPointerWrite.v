(** A pointer result occupies two homes. The processor writes the
    address to a register and the [[lower]] to a frame slot. The IR
    makes both words visible at once, after the second move. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64File Amd64Checks Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation SelectRep SelectFile SelectRoutes SelectFragment SelectCompare
  SelectMoves SelectLet SelectPointerRead SelectDriver SelectWindows Fuse Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pointer_bind md ge f st mid last locals cs b locs rest j m fuel d q x cap :
  let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d P (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) [Tmp q] in
  let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] -> In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  changes st mid (pm_home pm d) -> changes mid last (pm_lower pm d) ->
  read_temp pm last d P = Some (WPtr (mkPtr (load_bytes m x 8) (aux_at m x))) ->
  lookup q (view pm st) = Some (WPtr (mkPtr x cap)) -> raw_address x 0 = x ->
  access_res m x cap 8 Read 8 = Some ok ->
  local_path ge lo [d] l (cursor f last locals cs b rest j m fuel).
Proof.
  intros lo pm i l Skip Member Unique Address Lower Value Input Exact Pass.
  set (ptr := WPtr (mkPtr (load_bytes m x 8) (aux_at m x))).
  eapply rt_trans; [|exact (local_locations ge lo [d] f last locals cs b locs rest j m fuel Skip)].
  apply rt_step. split; [|split; [reflexivity|split; [reflexivity|auto]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
    (c':=mkConfig (Semantics.mkFrame f (put d ptr (view pm st)) locals None (Exec b (locs ++ rest) j))
      (callers_of lo cs) m fuel); try apply loses_same; try reflexivity.
  - apply step_next. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
      lc_frame lc_mem lf_at lf_doomed]. unfold i.
    match goal with |- context [inst_step ge ?fr ?mem ?op] =>
      pose proof (pointer_result ge fr mem q x cap d Input Exact Pass) as Eval;
      change (inst_step ge fr mem op = Some (IContinue (put d ptr (view pm st)) locals m)) in Eval end.
    now rewrite Eval.
  - change (writes pm [d] (view pm st) (put d ptr (view pm st)) st last). split.
    + intros n k InT Write. rewrite lookup_put_name in *.
      destruct (name_eqb n d) eqn:Eq.
      * apply name_eqb_true in Eq. subst n. now rewrite (Unique k InT).
      * apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
    + intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
      unfold occupies in Free. rewrite Lower,Address by tauto. reflexivity.
Qed.

(** Neither move can fault once we know that the caller owns the
    destination slot. The first move leaves RCX and RBP intact. *)
Lemma pointer_moves {functions : FileCall.table} {rt code} (a : addresses rt code) hs ge lo cut rep c l pc u rc entry d r off :
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  let v := set_reg S64 (home_register r) (get_reg S64 RAX u) u in
  let t := set_bytes (write_at S64 (bytes v) (at_slot entry off) (get_reg S64 RCX u)) v in
  nm_find d (rc_reg rc) = Some r -> temp_is_w rc d = false ->
  slot (rc_cx rc) (KLower (KTmp d)) = Some off -> within c entry -> slot_ok rc entry u off ->
  get_reg S64 RBP u = stack entry - 8 -> placed_at code pc (rflight_store rc d) -> cut (S pc) = false ->
  (exists next, lreachable ge lo l next /\ run (cut (S (S pc))) next (S (S pc)) t) -> run false l pc u.
Proof.
  intros run v t Reg Wide Slot Bounds Good BP Here Open Done.
  unfold rflight_store,rstore_key,slot_store,with_slot in Here. rewrite Reg,Wide,Slot in Here.
  cbn [app] in Here. destruct (placed_cons _ _ _ _ Here) as [First Rest].
  destruct (placed_cons _ _ _ _ Rest) as [Second _].
  assert (Move : moves a c lo l u [ins "mov" "q" [reg "rax";reg (hreg64 r)]] v).
  { eapply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
      [auto|destruct r; reflexivity|intros; discriminate|reflexivity]. }
  destruct Move as (op & suf & args & Line & Permit & Step). injection Line as <- <- <-.
  eapply line_rule; [exact First|exact Permit|]. intro h. rewrite Step. exists l. split; [apply rt_refl|].
  rewrite Open. assert (Base : get_reg S64 RBP v = stack entry - 8).
  { unfold v. rewrite get_set_reg_other; [exact BP|destruct r; discriminate]. }
  assert (Still : slot_ok rc entry v off) by (destruct Good; constructor; assumption).
  destruct (save_slot a c lo l entry Bounds rc v off "rcx" RCX eq_refl Still Base)
    as (op & suf & args & Line & Permit' & Step'). injection Line as <- <- <-.
  eapply line_rule; [exact Second|exact Permit'|]. intro h'. rewrite Step'.
  assert (Same : get_reg S64 RCX v = get_reg S64 RCX u) by (unfold v; apply get_set_reg_other; destruct r; discriminate).
  now rewrite Same.
Qed.

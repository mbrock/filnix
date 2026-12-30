(** A pointer result occupies two homes. The processor writes the
    address to a register or slot and the [[lower]] to a separate slot. The IR
    makes both words visible at once, after the second move. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64File Amd64Checks Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation SelectRep SelectFile SelectRoutes SelectFragment SelectCompare
  SelectMoves SelectLet SelectPointerRead SelectPointerDemand SelectDriver SelectWindows Fuse Gimso.
From Backend Require SelectStack.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pointer_bind md ge f st mid last locals cs b locs rest j m fuel d q base delta x cap es :
  let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d P (RawLoadPointer delta es) [Tmp q] in
  let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  (es = load_effects \/ es = local_load_effects) ->
  prepared_insts locs = [] -> In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  changes st mid (pm_home pm d) -> changes mid last (pm_lower pm d) ->
  read_temp pm last d P = Some (WPtr (mkPtr (load_bytes m x 8) (aux_at m x))) ->
  lookup q (view pm st) = Some (WPtr (mkPtr base cap)) -> raw_address base delta = x ->
  access_res m x cap 8 Read 8 = Some ok ->
  local_path ge lo [d] l (cursor f last locals cs b rest j m fuel).
Proof.
  intros lo pm i l Effects Skip Member Unique Address Lower Value Input Exact Pass.
  set (ptr := WPtr (mkPtr (load_bytes m x 8) (aux_at m x))).
  eapply rt_trans; [|exact (local_locations ge lo [d] f last locals cs b locs rest j m fuel Skip)].
  apply rt_step. split; [|split; [reflexivity|split; [reflexivity|auto]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
    (c':=mkConfig (Semantics.mkFrame f (put d ptr (view pm st)) locals None (Exec b (locs ++ rest) j))
      (callers_of lo cs) m fuel); try apply loses_same; try reflexivity.
  - apply step_next. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
      lc_frame lc_mem lf_at lf_doomed]. unfold i.
    match goal with |- context [inst_step ge ?fr ?mem ?op] =>
      pose proof (pointer_result ge fr mem q base delta x cap d es Effects Input Exact Pass) as Eval;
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
Lemma pointer_moves {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) hs ge lo cut rep c l pc u rc entry d r off :
  let run := segment FileCall.owned result a hs ge lo cut rep c in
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

(** Only the first move depends on where the address lives. Neither
    destination changes RCX, which holds the [[lower]] for the second move. *)
Lemma save_address {rt code} (a : addresses rt code) c lo l pm rc entry st mid u d base :
  output_home pm rc entry u d -> temp_is_w rc d = false -> within c entry -> body pm rc entry st u ->
  changes st mid (pm_home pm d) -> mid (pm_home pm d) = CWord (WInt base) ->
  get_reg S64 RAX u = base -> wrap S64 base = base ->
  exists v, moves a c lo l u (rstore_key rc "rax" (KTmp d)) v /\ body pm rc entry mid v /\
    mapped v = mapped u /\ local_bytes entry u v /\ get_reg S64 RCX v = get_reg S64 RCX u /\
    forall e, HSlot e <> pm_home pm d -> e mod 8 = 0 -> contents entry v e = contents entry u e.
Proof.
  unfold output_home,rstore_key. intros Out Wide Bounds Body Address Word X Range.
  destruct (nm_find d _) as [r|].
  - destruct Out as [Home Saved]. rewrite Home in Address,Word. rewrite Wide.
    exists (set_reg S64 (home_register r) base u). split.
    + eapply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
        [auto|destruct r; reflexivity|intros; discriminate|intro; now rewrite <- X].
    + split; [apply register_write with st; try assumption; now rewrite Word,Range|].
      split; [reflexivity|]. split; [unfold local_bytes; intros; reflexivity|]. split; [apply get_set_reg_other; destruct r; discriminate|intros; reflexivity].
  - destruct Out as (e & Slot & Home & Good). rewrite Home in Address,Word |- *. unfold slot_store,with_slot. rewrite Slot.
    pose proof (body_frame _ _ _ _ _ Body) as Frame.
    pose proof (save_slot a c lo l entry Bounds rc u e "rax" RAX eq_refl Good (proj1 Frame)) as Move. rewrite X in Move.
    eexists. split; [exact Move|]. split.
    + apply (spill pm rc entry st u mid e base Body Address); [now rewrite Word,Range|exact (slot_range _ _ _ _ Good)|
        exact (slot_align _ _ _ _ Good)|exact (slot_clear _ _ _ _ Good)].
    + split; [reflexivity|]. split; [exact (private_slot _ _ _ _ base Good Frame)|]. split; [reflexivity|].
      intros y Ne Al. apply spill_other; [congruence|assumption|exact (slot_align _ _ _ _ Good)].
Qed.

(** The processor saves the address from RAX before it saves the
    lower from RCX. If the address goes to a slot, that slot now
    holds an integer, so no pointer can read it as a lower. *)
Lemma save_pair_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc u pm rc entry
    st mid out d off cap :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let lw := get_reg S64 RCX u in
  In (d,P) (pm_temps pm) -> pm_lower pm d = HSlot off ->
  output_home pm rc entry u d -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some off ->
  within c entry -> slot_ok rc entry u off -> body pm rc entry st u ->
  changes st mid (pm_home pm d) -> mid (pm_home pm d) = CWord (WInt (get_reg S64 RAX u)) ->
  changes mid out (HSlot off) -> out (HSlot off) = CCap cap ->
  placed_at code pc (rflight_store rc d) -> cut (S pc) = false ->
  (forall v, body pm rc entry out v -> mapped v = mapped u -> local_bytes entry u v ->
    lower_update rc entry u v st out off lw cap -> untouched_words pm entry u v ->
    exists next, lreachable ge lo l next /\ run (cut (S (S pc))) next (S (S pc)) v) -> run false l pc u.
Proof.
  intros run lw Member Lower Home Wide Slot Bounds Good Body Address Word Root Cell Tail Open Exit.
  destruct (save_address a c lo l pm rc entry st mid u d _ Home Wide Bounds Body Address Word eq_refl
    (wrap_small _ _ (get_reg_range _ _ _))) as (v & (op & suf & args & Line & Permit & Step) & Rep & Map & Private & Keep & Same).
  unfold rflight_store,slot_store,with_slot in Tail. rewrite Line,Slot in Tail. cbn [app] in Tail.
  destruct (placed_cons _ _ _ _ Tail) as [First Rest]. destruct (placed_cons _ _ _ _ Rest) as [Second _].
  eapply routed_line; [exact First| |exact Permit|].
  { apply ordinary_here. unfold rstore_key in Line. unfold output_home in Home. destruct (nm_find d (rc_reg rc)).
    - now injection Line as <- <- <-.
    - destruct Home as (e & Key & _). unfold slot_store,with_slot in Line. rewrite Key in Line. now injection Line as <- <- <-. }
  intro h. rewrite Step. exists l. split; [apply rt_refl|]. rewrite Open.
  assert (Still : slot_ok rc entry v off) by (destruct Good; constructor; try assumption; unfold accessible; now rewrite Map).
  pose proof (body_frame _ _ _ _ _ Rep) as Frame.
  pose proof (save_slot a c lo l entry Bounds rc v off "rcx" RCX eq_refl Still (proj1 Frame)) as Save.
  rewrite Keep in Save. fold lw in Save. destruct Save as (op' & suf' & args' & Line' & Permit' & Step'). injection Line' as <- <- <-.
  eapply routed_line; [exact Second|apply ordinary_here; discriminate|exact Permit'|]. intro h'. rewrite Step'. apply Exit; [|exact Map| | |].
  - refine (spill pm rc entry mid v out off lw Rep Root _ (slot_range _ _ _ _ Still)
      (slot_align _ _ _ _ Still) (slot_clear _ _ _ _ Still)). rewrite Cell. exact I.
  - intros p Outside. rewrite (SelectStack.frame_top _ _ _ (body_frame _ _ _ _ _ Body)) in Outside.
    rewrite (private_slot _ _ _ _ lw Still Frame p), (Private p); [reflexivity|now rewrite (SelectStack.frame_top _ _ _ (body_frame _ _ _ _ _ Body))|now rewrite (SelectStack.frame_top _ _ _ Frame)].
  - split; [unfold contents; cbn [set_bytes bytes]; rewrite read_write_at_same; apply wrap_small,get_reg_range|]. split; [exact Cell|].
    split.
    { intros e Ne Al Away. rewrite (spill_other entry v off lw e Ne Al (slot_align _ _ _ _ Good)).
      apply Same; [|exact Al]. unfold output_home in Home. destruct (nm_find d _); [rewrite (proj1 Home); discriminate|].
      destruct Home as (i & Key & Eq & _). rewrite Eq. intros E. injection E as ->. now apply (Away d). }
    intros e k Ne Al Read. rewrite Root in Read by congruence.
    assert (Diff : HSlot e <> pm_home pm d) by congruence. rewrite Address in Read by assumption.
    split; [exact Read|]. rewrite (spill_other entry v off lw e Ne Al (slot_align _ _ _ _ Good)). exact (Same e Diff Al).
  - intros e Al Away. specialize (Away d P Member).
    assert (Ne : e <> off) by (intros ->; apply Away; right; auto).
    rewrite (spill_other entry v off lw e Ne Al (slot_align _ _ _ _ Good)).
    apply Same; [intros Eq; apply Away; now left|exact Al].
Qed.

Definition save_pair {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) hs :=
  @save_pair_by OutsideStep result rt code a (FileRun a hs).

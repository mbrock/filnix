(** A program can copy a pointer to a global in one instruction.
    The processor saves the [[lower|lower bound]] on the stack. It
    saves the address in a register or in a separate stack slot. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64File Amd64Checks Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation SelectRep SelectFile SelectRoutes SelectFragment SelectCompare
  SelectMoves SelectLet SelectPointerWrite SelectPointerDemand SelectDriver SelectWindows Fuse Gimso SelectRuntimePoll SelectAccessStep SelectLiveness.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma getter_bind md ge f st t mid last locals cs b locs rest j m fuel d n p :
  let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d P Copy [Global n] in
  let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] -> In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  changes (after_poll st t) mid (pm_home pm d) -> changes mid last (pm_lower pm d) ->
  read_temp pm last d P = Some (WPtr p) -> lookup n (ge_globals ge) = Some p ->
  local_path ge lo [d] l (cursor f last locals cs b rest j m fuel).
Proof.
  intros lo pm i l Skip Member Unique Address Lower Value Input.
  eapply rt_trans; [|exact (local_locations ge lo [d] f last locals cs b locs rest j m fuel Skip)].
  apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros x _ Def _ _; exact Def]]].
  eapply lstep_local with (s0:=st) (s1:=after_poll st t) (s2:=last)
    (c':=mkConfig (Semantics.mkFrame f (put d (WPtr p) (view pm st)) locals None (Exec b (locs ++ rest) j))
      (callers_of lo cs) m fuel); try apply loses_same; try reflexivity.
  - apply step_next. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
      lc_frame lc_mem lf_at lf_doomed i inst_step op_arg_classes map2_option value_x].
    now rewrite Input.
  - intros h Keep. apply (poll_loses (Abi.module_symbols md) f st t). intro Scratch. apply Keep.
    split; [discriminate|exact Scratch].
  - change (writes pm [d] (view pm st) (put d (WPtr p) (view pm st)) (after_poll st t) last). split.
    + intros x k InT Write. rewrite lookup_put_name in *.
      destruct (name_eqb x d) eqn:Eq.
      * apply name_eqb_true in Eq. subst x. now rewrite (Unique k InT).
      * apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
    + intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
      unfold occupies in Free. rewrite Lower,Address by tauto. reflexivity.
Qed.

(** The getter returns the lower bound in RDX. The ordinary pointer
    moves expect it in RCX, so the caller copies it there first. *)
Theorem getter_moves {OutsideStep : OpenIR.effect} {functions : FileCall.table} md {rt code} (a : addresses rt code) hs ge cut rep c entry f pl rc st
    locals cs b lead locs rest j m fuel t d n off pc x cap :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b (lead ++ Let d P Copy [Global n] :: locs ++ rest) j m fuel in
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  output_home pm rc entry t d -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some off ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d <> HSlot off -> pm_lower pm d = HSlot off ->
  within c entry -> slot_ok rc entry t off -> body pm rc entry (after_poll st t) t ->
  prepared_insts lead = [] -> prepared_insts locs = [] -> lookup n (ge_globals ge) = Some (mkPtr x cap) ->
  get_reg S64 RAX t = x -> get_reg S64 RDX t = x ->
  placed_at code pc (ins "mov" "q" [reg "rdx";reg "rcx"] :: rflight_store rc d) ->
  cut (S pc) = false -> cut (S (S pc)) = false ->
  (forall out v, let next := cursor f out locals cs b rest j m fuel in
    local_path ge lo [d] l next -> active md entry next v -> mapped v = mapped t ->
    local_bytes entry t v -> lower_update rc entry t v (after_poll st t) out off x cap ->
    untouched_words pm entry t v ->
    run (cut (S (S (S pc)))) next (S (S (S pc))) v) -> run false l pc t.
Proof.
  intros lo pm l run Plan Ctx Home Wide Slot Member Unique Sep Lower Bounds Good Body Lead Skip GlobalAt Addr Low Here Open More Exit.
  destruct (placed_cons _ _ _ _ Here) as [First Tail].
  set (u := set_reg S64 RCX (get_reg S64 RDX t) t).
  assert (Move : moves a c lo l t [ins "mov" "q" [reg "rdx";reg "rcx"]] u).
  { eapply decoded_move with (i:=IMov S64 (SReg RDX) RCX); [auto|reflexivity|intros; discriminate|reflexivity]. }
  destruct Move as (op & suf & args & Line & Permit & Step). injection Line as <- <- <-.
  eapply line_rule; [exact First|exact Permit|]. intro h. rewrite Step. exists l. split; [apply rt_refl|]. rewrite Open.
  assert (Current : body pm rc entry (after_poll st t) u) by (apply scratch_body; auto).
  assert (Still : slot_ok rc entry u off) by (destruct Good; constructor; assumption).
  assert (X : get_reg S64 RAX u = x) by (unfold u; rewrite get_set_reg_other by discriminate; exact Addr).
  assert (Y : get_reg S64 RCX u = x).
  { unfold u. rewrite get_set_reg_same by lia. rewrite wrap_small by apply get_reg_range. exact Low. }
  assert (Out : output_home pm rc entry u d).
  { unfold output_home in *. destruct (nm_find d _); [exact Home|]. destruct Home as (e & Slt & At & Valid).
    exists e. split; [exact Slt|]. split; [exact At|destruct Valid; constructor; assumption]. }
  destruct (replace_cell (after_poll st t) (pm_home pm d) (CWord (WInt x))) as (mid & Address & Word).
  destruct (replace_cell mid (HSlot off) (CCap cap)) as (out & Root & Cell).
  set (next := cursor f out locals cs b rest j m fuel).
  assert (Reach : local_path ge lo [d] l next).
  { eapply rt_trans; [exact (local_locations ge lo [d] f st locals cs b lead _ j m fuel Lead)|].
    refine (getter_bind md ge f st t mid out locals cs b locs rest j m fuel d n _ Skip Member Unique _ _ _ GlobalAt).
    - exact Address.
    - now rewrite <- Lower in Root.
    - fold lo pm. unfold read_temp. now rewrite Lower,Cell,Root,Word by assumption. }
  refine (save_pair a hs ge lo cut rep c l _ u pm rc entry _ mid out d off cap
    Member Lower Out Wide Slot Bounds Still Current Address _ Root Cell Tail More _); [now rewrite X|].
  intros v Rep Map Private Update Words. rewrite Y in Update. exists next. split; [exact (local_run _ _ _ _ _ Reach)|].
  apply Exit; [exact Reach| |exact Map|exact Private|exact Update|exact Words]. exists pl,rc. auto.
Qed.

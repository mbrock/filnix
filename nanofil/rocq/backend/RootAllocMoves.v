(** The allocator returns a header address. The private body adds
    sixteen bytes and saves the pointer and its [[lower]]. The public
    IR step must use that same address even after collection. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64File Amd64Checks Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation LocatedNeed SelectRep SelectFile SelectRoutes SelectFragment SelectCompare SelectRouting
  SelectMoves SelectLet SelectPointerDemand SelectDriver SelectWindows Fuse Gimso SelectRuntimePoll SelectAccessStep SelectLiveness SelectInv.
From Backend Require SelectRuntime LocatedReplay SelectPointerWrite RootLocalReturn OpenReplay OpenLocated PacketTransfer.
From Backend Require Import SelectAllocResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma grant_path md ge c f st out locals cs b lead locs rest j m fuel d al arg n base :
  let lo := layout_of md in let q := heap_req al n in let mem' := allocated m q base in
  let i := Let d P (Alloc al) [arg] in let ins := lead ++ i :: locs ++ rest in
  let l := cursor f st locals cs b ins j m fuel in let next := cursor f out locals cs b rest j mem' fuel in
  program_ok md ge -> In (IFunc (call_function c)) md -> reached md ge c l -> LocatedReplay.replay md ge c l ->
  prepared_insts lead = [] -> prepared_insts locs = [] -> 0 <= n -> fresh m q base -> base + req_extent q <= 2^48 ->
  lstep ge lo (cursor f st locals cs b (i :: locs ++ rest) j m fuel) (cursor f out locals cs b (locs ++ rest) j mem' fuel) ->
  lreachable ge lo l next /\ reached md ge c next /\ LocatedReplay.replay md ge c next /\
  forall y e, In (y,P) (function_temps f) -> needed f (Exec b rest j) y ->
    pm_lower (lo_place lo f) y = HSlot e -> y <> d -> needed f (Exec b ins j) y.
Proof.
  intros lo q mem' i ins l next Program Ready Path Replay Lead Skip Nonneg Grant End Step.
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (local_locations ge lo [] f st locals cs b lead (i :: locs ++ rest) j m fuel Lead) as Before.
  pose proof (local_locations ge lo [] f out locals cs b locs rest j mem' fuel Skip) as After.
  destruct (carry_path_member md ge c _ _ _ Valid Plain Reads Env Ready Path Before) as (At & _ & A).
  destruct (carry_pointer_member md ge c _ _ Valid Plain Reads Env Ready At Step eq_refl) as [_ B].
  assert (Past : reached md ge c (cursor f out locals cs b (locs ++ rest) j mem' fuel)).
  { destruct At as (ticks & init & first & Neg & Init & Run). exists ticks,init,first.
    split; [exact Neg|]. split; [exact Init|]. eapply append_core; [exact Run|now apply rt_step]. }
  destruct (carry_path_member md ge c _ _ _ Valid Plain Reads Env Ready Past After) as (Last & _ & C).
  split.
  - eapply rt_trans; [exact (local_run _ _ _ _ _ Before)|].
    eapply rt_trans; [apply rt_step; exact Step|exact (local_run _ _ _ _ _ After)].
  - split; [exact Last|]. split.
    + pose proof (RootLocalReturn.replay_steps _ _ _ _ _ Program Ready Replay Before) as Old.
      assert (Size : 0 <= req_extent q).
      { cbn [q heap_req req_extent]. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
      destruct (OpenIR.grant_bounds m q base (conj (proj1 Old) (proj1 (proj2 Old))) Grant ltac:(lia) End) as [Fit Empty].
      refine (RootLocalReturn.replay_steps _ _ _ _ _ Program Ready _ After).
      exact (OpenReplay.open_replay_member _ _ _ _ _ _ Valid Plain Reads Env Ready Old
        (OpenLocated.located_core _ _ _ _ _ Step) (Identity.allocated_persists m q base) Fit Empty).
    + intros y e Member Need Slot Other.
      pose proof (proj1 (C y Need Member ltac:(auto) e Slot)) as Tail.
      pose proof (proj1 (B y Tail Member ltac:(intros [Eq|[]]; exact (Other (eq_sym Eq))))) as Head.
      exact (proj1 (A y Head Member ltac:(auto) e Slot)).
Qed.

(** The first two instructions turn the header into a pair of equal
    payload addresses. The next two put the pair in its final homes. *)
Theorem alloc_moves_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c entry f pl rc st
    locals cs b lead locs rest j m fuel t d al arg n off pc (post : lconfig -> Prop) :
  let lo := layout_of md in let pm := lo_place lo f in let base := get_reg S64 RAX t + 16 in
  let q := heap_req al n in let mem' := allocated m q base in
  let body_ir := lead ++ Let d P (Alloc al) [arg] :: locs ++ rest in let l := cursor f st locals cs b body_ir j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep (PacketTransfer.physical c) in
  (forall out, lstep ge lo (cursor f st locals cs b (Let d P (Alloc al) [arg] :: locs ++ rest) j m fuel)
    (cursor f out locals cs b (locs ++ rest) j mem' fuel) ->
    let next := cursor f out locals cs b rest j mem' fuel in lreachable ge lo l next /\ post next) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  output_home pm rc entry t d -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some off ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d <> HSlot off -> pm_lower pm d = HSlot off ->
  within (PacketTransfer.physical c) entry -> slot_ok rc entry t off -> body pm rc entry (after_poll st t) t ->
  prepared_insts lead = [] -> prepared_insts locs = [] -> value_x ge (view pm st) L arg = Some (WInt n) ->
  0 <= n <= max_allocation_size ->
  fresh m q base -> base + req_extent q <= 2^48 ->
  placed_at code pc (ins "lea" "q" [Layout.mem 16 "rax";reg "rax"] :: ins "mov" "q" [reg "rax";reg "rcx"] :: rflight_store rc d) ->
  cut (S pc) = false -> cut (S (S pc)) = false -> cut (S (S (S pc))) = false ->
  (forall out v, let next := cursor f out locals cs b rest j mem' fuel in
    lreachable ge lo l next -> post next ->
    active md entry next v -> mapped v = mapped t -> local_bytes entry t v -> lower_update rc entry t v st out off base (Obj (new_id m base)) ->
    untouched_words pm entry t v ->
    run (cut (S (S (S (S pc))))) next (S (S (S (S pc)))) v) -> run false l pc t.
Proof.
  intros lo pm base q mem' body_ir l run GrantPath Plan Ctx Home Wide Slot Member Unique Sep Lower
    Bounds Good Body Lead Skip Eval [Nonneg Size] Grant End Here Open More Last Exit.
  destruct (placed_cons _ _ _ _ Here) as [First Rest]. destruct (placed_cons _ _ _ _ Rest) as [Second Tail].
  assert (Range : wrap S64 base = base) by (apply wrap_small; pose proof (proj1 Grant); change (0 <= base < 2^64); lia).
  set (addr := set_reg S64 RAX (wrap S64 base) t). set (u := set_reg S64 RCX (get_reg S64 RAX addr) addr).
  eapply routed_line; [exact First|apply ordinary_here; discriminate| |].
  - exists (Basic (Lea (mkAddress RAX 16) RAX)). split; [reflexivity|].
    intros p len need E. rewrite file_attempted_basic in E. discriminate.
  - intro h. change (exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) addr).
    exists l. split; [apply rt_refl|]. rewrite Open.
    assert (Move : moves a (PacketTransfer.physical c) lo l addr [ins "mov" "q" [reg "rax";reg "rcx"]] u).
    { eapply decoded_move with (i:=IMov S64 (SReg RAX) RCX); [auto|reflexivity|intros; discriminate|reflexivity]. }
    destruct Move as (op & suf & args & Line & Permit & Step). injection Line as <- <- <-.
    eapply routed_line; [exact Second|apply ordinary_here; discriminate|exact Permit|]. intro h'. rewrite Step. exists l. split; [apply rt_refl|]. rewrite More.
    assert (Current : body pm rc entry (after_poll st t) u) by (apply scratch_body; [apply scratch_body; auto|auto]).
    assert (X : get_reg S64 RAX addr = base) by (unfold addr; rewrite get_set_reg_same by easy; now rewrite !Range).
    assert (Y : get_reg S64 RCX u = base) by (unfold u; rewrite get_set_reg_same by easy; now rewrite X,Range).
    destruct (replace_cell (after_poll st t) (pm_home pm d) (CWord (WInt base))) as (mid & Address & Word).
    destruct (replace_cell mid (HSlot off) (CCap (Obj (new_id m base)))) as (out & Root & Cell).
    set (next := cursor f out locals cs b rest j mem' fuel).
    assert (StepIR : lstep ge lo (cursor f st locals cs b (Let d P (Alloc al) [arg] :: locs ++ rest) j m fuel)
        (cursor f out locals cs b (locs ++ rest) j mem' fuel)).
    { refine (grant_step md ge f st t mid out locals cs b _ j m fuel d al arg n base Eval Size Grant Member Unique _ _ _).
      - exact Address.
      - now rewrite <- Lower in Root.
      - fold lo pm. unfold read_temp. now rewrite Lower,Cell,Root,Word by assumption. }
    destruct (GrantPath out StepIR) as [Run Replayed].
    assert (Out : output_home pm rc entry u d).
    { unfold output_home in *. destruct (nm_find d _); [exact Home|]. destruct Home as (e & Slt & At & Valid).
      exists e. split; [exact Slt|]. split; [exact At|destruct Valid; constructor; assumption]. }
    assert (Still : slot_ok rc entry u off) by (destruct Good; constructor; assumption).
    refine (SelectPointerWrite.save_pair_by a mode ge lo cut rep (PacketTransfer.physical c) l _ u pm rc entry _ mid out d off (Obj (new_id m base))
      Member Lower Out Wide Slot Bounds Still Current Address _ Root Cell Tail Last _).
    + unfold u. now rewrite get_set_reg_other, X by discriminate.
    + intros v Rep Map Private Update Words. rewrite Y in Update. exists next. split; [exact Run|].
      apply Exit; [exact Run|exact Replayed| |exact Map|exact Private|exact Update|exact Words].
      exists pl,rc. auto.
Qed.
Theorem alloc_moves {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c entry f pl rc st
    locals cs b lead locs rest j m fuel t d al arg n off pc :
  let lo := layout_of md in let pm := lo_place lo f in let base := get_reg S64 RAX t + 16 in
  let q := heap_req al n in let mem' := allocated m q base in
  let body_ir := lead ++ Let d P (Alloc al) [arg] :: locs ++ rest in let l := cursor f st locals cs b body_ir j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep (PacketTransfer.physical c) in
  program_ok md ge -> In (IFunc (call_function c)) md -> reached md ge c l -> LocatedReplay.replay md ge c l ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  output_home pm rc entry t d -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some off ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d <> HSlot off -> pm_lower pm d = HSlot off ->
  within (PacketTransfer.physical c) entry -> slot_ok rc entry t off -> body pm rc entry (after_poll st t) t ->
  prepared_insts lead = [] -> prepared_insts locs = [] -> value_x ge (view pm st) L arg = Some (WInt n) ->
  0 <= n <= max_allocation_size ->
  fresh m q base -> base + req_extent q <= 2^48 ->
  placed_at code pc (ins "lea" "q" [Layout.mem 16 "rax";reg "rax"] :: ins "mov" "q" [reg "rax";reg "rcx"] :: rflight_store rc d) ->
  cut (S pc) = false -> cut (S (S pc)) = false -> cut (S (S (S pc))) = false ->
  (forall out v, let next := cursor f out locals cs b rest j mem' fuel in
    lreachable ge lo l next -> reached md ge c next -> LocatedReplay.replay md ge c next ->
    (forall y e, In (y,P) (function_temps f) -> needed f (Exec b rest j) y -> pm_lower pm y = HSlot e -> y <> d -> needed f (Exec b body_ir j) y) ->
    active md entry next v -> mapped v = mapped t -> local_bytes entry t v -> lower_update rc entry t v st out off base (Obj (new_id m base)) ->
    untouched_words pm entry t v ->
    run (cut (S (S (S (S pc))))) next (S (S (S (S pc)))) v) -> run false l pc t.
Proof.
  intros lo pm base q mem' body_ir l run Program Ready Path Replay Plan Ctx Home Wide Slot Member Unique Sep Lower
    Bounds Good Body Lead Skip Eval Size Grant End Here Open More Last Exit.
  refine (alloc_moves_by md a mode ge cut rep c entry f pl rc st locals cs b lead locs rest j m fuel t d al arg n off pc
    (fun next => reached md ge c next /\ LocatedReplay.replay md ge c next /\
      forall y e, In (y,P) (function_temps f) -> needed f (Exec b rest j) y -> pm_lower pm y = HSlot e -> y <> d -> needed f (Exec b body_ir j) y)
    _ Plan Ctx Home Wide Slot Member Unique Sep Lower Bounds Good Body Lead Skip Eval Size Grant End Here Open More Last _).
  - intros out Step. exact (grant_path md ge c f st out locals cs b lead locs rest j m fuel d al arg n base
      Program Ready Path Replay Lead Skip (proj1 Size) Grant End Step).
  - intros out v next Run (Reach & Old & Prior). exact (Exit out v Run Reach Old Prior).
Qed.

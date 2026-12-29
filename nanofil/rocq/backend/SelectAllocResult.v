(** The allocator chooses a fresh address. We use that same address
    for the IR step and for both halves of the pointer the processor
    saves. The next check can then use the new object's bounds. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64File Amd64Checks Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation LocatedNeed SelectRep SelectFile SelectRoutes SelectFragment SelectCompare
  SelectMoves SelectLet SelectPointerDemand SelectDriver SelectWindows Fuse Gimso SelectRuntimePoll SelectAccessStep SelectLiveness SelectInv.
From Backend Require SelectRuntime LocatedReplay SelectStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma grant_step md ge f st t mid last locals cs b rest j m fuel d al arg n base :
  let lo := layout_of md in let pm := lo_place lo f in let q := heap_req al n in
  let i := Let d P (Alloc al) [arg] in
  value_x ge (view pm st) L arg = Some (WInt n) -> n <= max_allocation_size -> fresh m q base ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  changes (after_poll st t) mid (pm_home pm d) -> changes mid last (pm_lower pm d) ->
  read_temp pm last d P = Some (WPtr (mkPtr base (Obj base))) ->
  lstep ge lo (cursor f st locals cs b (i :: rest) j m fuel) (cursor f last locals cs b rest j (allocated m q base) fuel).
Proof.
  intros lo pm q i Eval Size Grant Member Unique Address Lower Value.
  set (result := fun x => mkConfig (Semantics.mkFrame f (put d (WPtr (mkPtr x (Obj x))) (view pm st)) locals None (Exec b rest j))
      (callers_of lo cs) (allocated m q x) fuel).
  eapply lstep_local with (s0:=st) (s1:=after_poll st t) (s2:=last) (c':=result base); try apply loses_same; try reflexivity.
  - apply (step_fresh ge _ q result base); [|exact Grant].
    cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem lc_frame lc_mem lf_at lf_doomed
      i inst_step op_arg_classes map2_option lf_fn lf_store fr_env].
    fold pm. rewrite Eval. cbn [op_res op_res_int]. apply Z.ltb_ge in Size. now rewrite Size.
  - intros h Keep. apply (poll_loses (Abi.module_symbols md) f st t). intro Scratch. apply Keep. split; [discriminate|exact Scratch].
  - change (writes pm [d] (view pm st) (put d (WPtr (mkPtr base (Obj base))) (view pm st)) (after_poll st t) last). split.
    + intros x k InT Write. rewrite lookup_put_name in *. destruct (name_eqb x d) eqn:Eq.
      * apply name_eqb_true in Eq. subst x. now rewrite (Unique k InT).
      * apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
    + intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
      unfold occupies in Free. rewrite Lower,Address by tauto. reflexivity.
Qed.

(** Source locations on either side of the allocation leave the
    region list alone. The middle step adds one region, so it needs
    the address limit that the runtime promises on a successful call. *)
Lemma grant_path w md ge c f st out locals cs b lead locs rest j m fuel d al arg n base :
  let lo := layout_of md in let q := heap_req al n in let mem' := allocated m q base in
  let i := Let d P (Alloc al) [arg] in let ins := lead ++ i :: locs ++ rest in
  let l := cursor f st locals cs b ins j m fuel in let next := cursor f out locals cs b rest j mem' fuel in
  program_ok md ge -> SelectRuntime.ready w md c -> reached md ge c l -> LocatedReplay.replay md ge c l ->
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
  destruct (carry_path w md ge c _ _ _ Valid Plain Reads Env Ready Path Before) as (At & _ & A).
  destruct (carry_pointer w md ge c _ _ Valid Plain Reads Env Ready At Step eq_refl) as [_ B].
  assert (Past : reached md ge c (cursor f out locals cs b (locs ++ rest) j mem' fuel)).
  { destruct At as (ticks & init & first & Neg & Init & Run). exists ticks,init,first.
    split; [exact Neg|]. split; [exact Init|]. eapply rt_trans; [exact Run|now apply rt_step]. }
  destruct (carry_path w md ge c _ _ _ Valid Plain Reads Env Ready Past After) as (Last & _ & C).
  split.
  - eapply rt_trans; [exact (local_run _ _ _ _ _ Before)|].
    eapply rt_trans; [apply rt_step; exact Step|exact (local_run _ _ _ _ _ After)].
  - split; [exact Last|]. split.
    + pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Before) as Old.
      assert (Size : 0 <= req_extent q).
      { cbn [q heap_req req_extent]. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
      destruct (LocatedReplay.replay_grant _ _ _ _ _ _ q base Valid Plain Reads Env Ready Old Step Grant Size End eq_refl) as [Mid _].
      exact (replay_local _ _ _ _ _ _ _ Program Ready Mid After).
    + intros y e Member Need Slot Other.
      pose proof (proj1 (C y Need Member ltac:(auto) e Slot)) as Tail.
      pose proof (proj1 (B y Tail Member ltac:(intros [Eq|[]]; exact (Other (eq_sym Eq))))) as Head.
      exact (proj1 (A y Head Member ltac:(auto) e Slot)).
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

(** The first two instructions turn the header into a pair of equal
    payload addresses. The next two put the pair in its final homes. *)
Theorem alloc_moves {functions : FileCall.table} w md {rt code} (a : addresses rt code) hs ge cut rep c entry f pl rc st
    locals cs b lead locs rest j m fuel t d al arg n off pc :
  let lo := layout_of md in let pm := lo_place lo f in let base := get_reg S64 RAX t + 16 in
  let q := heap_req al n in let mem' := allocated m q base in
  let body_ir := lead ++ Let d P (Alloc al) [arg] :: locs ++ rest in let l := cursor f st locals cs b body_ir j m fuel in
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  program_ok md ge -> SelectRuntime.ready w md c -> reached md ge c l -> LocatedReplay.replay md ge c l ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  output_home pm rc entry t d -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some off ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d <> HSlot off -> pm_lower pm d = HSlot off ->
  within c entry -> slot_ok rc entry t off -> body pm rc entry (after_poll st t) t ->
  prepared_insts lead = [] -> prepared_insts locs = [] -> value_x ge (view pm st) L arg = Some (WInt n) ->
  0 <= n <= max_allocation_size ->
  fresh m q base -> base + req_extent q <= 2^48 ->
  placed_at code pc (ins "lea" "q" [Layout.mem 16 "rax";reg "rax"] :: ins "mov" "q" [reg "rax";reg "rcx"] :: rflight_store rc d) ->
  cut (S pc) = false -> cut (S (S pc)) = false -> cut (S (S (S pc))) = false ->
  (forall out v, let next := cursor f out locals cs b rest j mem' fuel in
    reached md ge c next -> LocatedReplay.replay md ge c next ->
    (forall y e, In (y,P) (function_temps f) -> needed f (Exec b rest j) y -> pm_lower pm y = HSlot e -> y <> d -> needed f (Exec b body_ir j) y) ->
    active md entry next v -> mapped v = mapped t -> local_bytes entry t v -> lower_update entry t v st out off base (Obj base) ->
    run (cut (S (S (S (S pc))))) next (S (S (S (S pc)))) v) -> run false l pc t.
Proof.
  intros lo pm base q mem' body_ir l run Program Ready Path Replay Plan Ctx Home Wide Slot Member Unique Sep Lower
    Bounds Good Body Lead Skip Eval [Nonneg Size] Grant End Here Open More Last Exit.
  destruct (placed_cons _ _ _ _ Here) as [First Rest]. destruct (placed_cons _ _ _ _ Rest) as [Second Tail].
  assert (Range : wrap S64 base = base) by (apply wrap_small; pose proof (proj1 Grant); change (0 <= base < 2^64); lia).
  set (addr := set_reg S64 RAX (wrap S64 base) t). set (u := set_reg S64 RCX (get_reg S64 RAX addr) addr).
  eapply line_rule; [exact First| |].
  - exists (Basic (Lea (mkAddress RAX 16) RAX)). split; [reflexivity|].
    intros p len need E. rewrite file_attempted_basic in E. discriminate.
  - intro h. change (exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) addr).
    exists l. split; [apply rt_refl|]. rewrite Open.
    assert (Move : moves a c lo l addr [ins "mov" "q" [reg "rax";reg "rcx"]] u).
    { eapply decoded_move with (i:=IMov S64 (SReg RAX) RCX); [auto|reflexivity|intros; discriminate|reflexivity]. }
    destruct Move as (op & suf & args & Line & Permit & Step). injection Line as <- <- <-.
    eapply line_rule; [exact Second|exact Permit|]. intro h'. rewrite Step. exists l. split; [apply rt_refl|]. rewrite More.
    assert (Current : body pm rc entry (after_poll st t) u) by (apply scratch_body; [apply scratch_body; auto|auto]).
    assert (X : get_reg S64 RAX addr = base) by (unfold addr; rewrite get_set_reg_same by easy; now rewrite !Range).
    assert (Y : get_reg S64 RCX u = base) by (unfold u; rewrite get_set_reg_same by easy; now rewrite X,Range).
    destruct (replace_cell (after_poll st t) (pm_home pm d) (CWord (WInt base))) as (mid & Address & Word).
    destruct (replace_cell mid (HSlot off) (CCap (Obj base))) as (out & Root & Cell).
    set (next := cursor f out locals cs b rest j mem' fuel).
    assert (StepIR : lstep ge lo (cursor f st locals cs b (Let d P (Alloc al) [arg] :: locs ++ rest) j m fuel)
        (cursor f out locals cs b (locs ++ rest) j mem' fuel)).
    { refine (grant_step md ge f st t mid out locals cs b _ j m fuel d al arg n base Eval Size Grant Member Unique _ _ _).
      - exact Address.
      - now rewrite <- Lower in Root.
      - fold lo pm. unfold read_temp. now rewrite Lower,Cell,Root,Word by assumption. }
    destruct (grant_path w md ge c f st out locals cs b lead locs rest j m fuel d al arg n base Program Ready Path Replay Lead Skip Nonneg Grant End StepIR)
      as (Run & Reach & Replay' & Prior).
    assert (Out : output_home pm rc entry u d).
    { unfold output_home in *. destruct (nm_find d _); [exact Home|]. destruct Home as (e & Slt & At & Valid).
      exists e. split; [exact Slt|]. split; [exact At|destruct Valid; constructor; assumption]. }
    destruct (save_address a c lo l pm rc entry _ mid u d base Out Wide Bounds Current Address Word
      ltac:(unfold u; now rewrite get_set_reg_other by discriminate) Range)
      as (v & (op1 & suf1 & args1 & L1 & Permit1 & Step1) & Rep & Map & Private & Keep & Same).
    unfold rflight_store,slot_store,with_slot in Tail. rewrite L1,Slot in Tail. cbn [app] in Tail.
    destruct (placed_cons _ _ _ _ Tail) as [Save Rest']. destruct (placed_cons _ _ _ _ Rest') as [Store _].
    eapply line_rule; [exact Save|exact Permit1|]. intro h1. rewrite Step1. exists l. split; [apply rt_refl|]. rewrite Last.
    assert (Still : slot_ok rc entry v off) by (destruct Good; constructor; try assumption; unfold accessible; now rewrite Map).
    pose proof (body_frame _ _ _ _ _ Rep) as Frame.
    pose proof (save_slot a c lo l entry Bounds rc v off "rcx" RCX eq_refl Still (proj1 Frame)) as SaveLower.
    rewrite Keep,Y in SaveLower. destruct SaveLower as (op2 & suf2 & args2 & L2 & Permit2 & Step2). injection L2 as <- <- <-.
    eapply line_rule; [exact Store|exact Permit2|]. intro h2. rewrite Step2.
    exists next. split; [exact Run|]. apply Exit; [exact Reach|exact Replay'|exact Prior| |exact Map| |].
    + exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      refine (spill pm rc entry mid v out off base Rep Root _ (slot_range _ _ _ _ Still)
        (slot_align _ _ _ _ Still) (slot_clear _ _ _ _ Still)). rewrite Cell. exact I.
    + intros p Outside. rewrite (SelectStack.frame_top _ _ _ (body_frame _ _ _ _ _ Body)) in Outside.
      rewrite (private_slot _ _ _ _ base Still Frame p), (Private p); [reflexivity|now rewrite (SelectStack.frame_top _ _ _ (body_frame _ _ _ _ _ Current))|now rewrite (SelectStack.frame_top _ _ _ Frame)].
    + split; [unfold contents; cbn [set_bytes bytes]; now rewrite read_write_at_same,Range|]. split; [exact Cell|].
      intros e k Ne Al Read. rewrite Root in Read by congruence.
      assert (Diff : HSlot e <> pm_home pm d) by congruence. rewrite Address in Read by assumption.
      split; [exact Read|]. rewrite (spill_other entry v off base e Ne Al (slot_align _ _ _ _ Good)). exact (Same e Diff Al).
Qed.

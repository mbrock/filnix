(** Before a [[poll]], the machine loads the thread pointer and the
    current [[origin]] into argument registers. We use that state to
    identify the objects the collector must keep. The thread test may
    leave flags undefined, but no root depends on those flags. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Located LocatedAllocation LocatedNeed Gimso SelectRep SelectStack SelectReturn
  SelectRetained SelectRuntime SelectRuntimePoll SelectPoll SelectCollect.
From Backend Require BufferedAccess BufferedBase FixedSender BufferedPins BufferedScan SelectPollFrame SelectSuspended.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectPollRoots.
From Backend Require Import Amd64AuditWorld.

(** The argument moves leave the collector's view of the caller's roots intact. *)
Theorem prepare_poll w md rt c inner l s u ls loc which pl rc K ro arrays :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let sy := Abi.module_symbols md in
  let pm := function_placement sy f in let m := lc_mem l in
  let arg := fun h => set_reg S64 RSI loc (tested u (tls outer) h) in
  validated md -> plain_module md -> no_dropped_reads md -> BufferedAccess.setup w md c inner -> honest w rt -> FixedSender.backed c u ->
  chain md (call_machine inner) (lc_callers l) s u ls -> Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> exit_area rc s u -> body pm rc s (lf_store lf) u -> stack s mod 16 = 8 ->
  In which ["n";"c"] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some loc -> 0 <= loc < size_modulus S64 ->
  retained_on w md c l u K ro arrays -> demands w md K m ro u lf (get_reg S64 RBP u) [] ->
  SelectMap.mapped_slots w outer K m u -> waiting_all w md K m ro u (lc_callers l) ls ->
  let small := scanned w K (arg (fun _ => false)) loc m in
    retained_on w md c l u small ro arrays /\
    demands w md small m ro u lf (get_reg S64 RBP u) [] /\ waiting_all w md small m ro u (lc_callers l) ls /\
    forall h, let v := arg h in let p := top v + 8 in
    limit outer <= stack v <= stack outer /\ stack v mod 16 = 0 /\ protected pm rc s v /\
    rc_framed rc = true /\ top v <> 0 /\
    rooted w small v (reg64_at v RSI) m /\ effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) v = p /\
    stack v <= p /\ p + 8 <= stack s /\ (stack outer + 8 <= tls outer \/ tls outer + 24 <= stack v) /\ accessible S64 p outer = true.
Proof.
  intros outer lf f sy pm m arg Valid Plain Reads Setup Honest Map Chain Parents Fn Plan Ctx Test Area Body Align Kind Symbol Range Keep Active Scanned Wait.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  destruct (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
  fold outer in Below,T,Lim,Top,Apart.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  set (v := arg (fun _ => false)).
  assert (Frame : forall h, body pm rc s (lf_store lf) (arg h)).
  { intro h. destruct Body as [Homes Saved]. destruct (setup_frame _ _ _ _ _ h (tls outer) loc Homes Saved) as (_ & _ & A & B). now constructor. }
  assert (Thread : tls v = tls s).
  { rewrite TLS,T. change (get_reg S64 RDI (set_reg S64 RDI (tls outer) u) = tls outer).
    rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  assert (Exit : exit_area rc s v) by (destruct Area; now constructor).
  destruct (SelectPollFrame.slow_frame_by outer pm rc s _ v Apart
    (fun p => BufferedScan.stack_word_access _ _ _ outer p Ready ltac:(intros x X; reflexivity))
    Test Exit (Frame _) ltac:(lia) ltac:(lia) ltac:(lia) Align Thread)
    as (Bounds & Aligned & Protect & NZ & Addr & Low & Hi & Sep & Access).
  pose proof (chain_bytes _ _ _ _ _ _ v Chain eq_refl) as Later.
  assert (All : Forall2 (SelectSuspended.caller md rt v) (lc_callers l) ls).
  { eapply SelectSuspended.keep_callers; [exact Chain|exact Parents|intros; reflexivity]. }
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Test; rewrite !andb_true_iff in Test; tauto).
  pose proof (proj2 (proj2 (SelectMapLocal.same_words w K m outer u v eq_refl eq_refl Scanned))) as Arrays.
  assert (Saved : top (call_machine inner) = top outer).
  { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
  assert (Frozen : forall i, pins (registered_frame w) i -> frozen (private (registered_frame w)) outer (addr i)).
  { exact (BufferedPins.frozen_at_access _ _ _ Ready). }
  destruct (collect_frame_by w md rt c inner l s v ls loc which pl rc K ro arrays (lf_store lf)
    Valid Plain Reads Preserve Honest Frozen (BufferedScan.frozen_handles_access _ _ _ Ready)
    ltac:(intros p Low' Up; apply (BufferedScan.stack_word_access _ _ _ u p Ready Map); fold outer; lia)
    T Saved Later All
    ltac:(lia) Thread NZ Fn Plan Ctx Framed (Frame _) Kind Symbol
    (retained_change_by _ _ _ _ _ v _ _ _ Preserve Keep eq_refl ltac:(intros; split; reflexivity))
    (same_demands _ _ _ _ _ u v _ eq_refl eq_refl eq_refl Active) Arrays
    (waiting_change _ _ _ _ _ u _ _ _ _ v m Chain Wait eq_refl (same_rows _ _) ltac:(intros; split; reflexivity) ltac:(intros; reflexivity)))
    as (Kept & Roots & Now & Older).
  split; [exact (retained_change_by _ _ _ _ _ u _ _ _ Preserve Kept eq_refl ltac:(intros; split; reflexivity))|].
  split; [exact (same_demands _ _ _ _ _ v u _ eq_refl eq_refl eq_refl Now)|].
  split; [exact (waiting_change _ _ _ _ _ v _ _ _ _ u m Later Older eq_refl (same_rows _ _) ltac:(intros; split; reflexivity) ltac:(intros; reflexivity))|].
  intros h t p. split; [change (limit outer <= stack v <= stack outer); fold outer in Bounds; lia|].
  split; [exact Aligned|]. split; [exact Protect|]. split; [exact Framed|]. split; [exact NZ|].
  split; [|exact (conj Addr (conj Low (conj Hi (conj Sep Access))))].
  assert (Loc : reg64_at t RSI = loc) by (unfold reg64_at,t,arg; rewrite get_set_reg_same by easy; now apply wrap_small).
  rewrite Loc. exact (same_roots _ _ v t _ _ eq_refl eq_refl eq_refl Roots).
Qed.

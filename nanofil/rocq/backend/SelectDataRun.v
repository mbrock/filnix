(** The return instruction reads its pointer before it makes a decision.
    The machine can skip the helper, call it, or branch to the failed
    check reporter. The IR decides between the same three paths. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File
  Amd64Checks Amd64AllocatedHome Located Gimso SelectRep SelectReturn SelectInv SelectScalar
  SelectRuntime SelectRetained SelectFile SelectRouting SelectDataFrame SelectDataExit SelectDataTest
  SelectDataDecision SelectDataCall SelectDataSetup SelectDataGuard.
From Backend Require SelectRoutes SelectPair SelectGenericSend SelectAccessSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma linked w rt K m ro u b cap : honest w rt -> home_lower w K m ro u b cap -> linked_lower rt ro b cap.
Proof.
  intros H Root. destruct (home_evidence _ _ _ _ _ _ _ Root) as [_ Named]. split.
  - intros base Eq Ne. rewrite (Named base Eq Ne). exact (linked_singleton _ _ H).
  - intros n Eq. rewrite Eq in Root. destruct Root as [[[Data _]|(base & obj & _ & _ & _ & Bad & _)]|[(g & E & Pin & _)|[(d & Bad & _)|(k & i & Bad & _)]]]; try discriminate.
    + inversion Data; subst. unfold object_cap in *. destruct (ro _); congruence.
    + destruct (ro base); discriminate.
    + injection E as <-. exact (proj1 (linked_functions _ _ H _ _ Pin)).
Qed.

Section Run.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
  (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop) (w : world) (md : Syntax.module)
  (c : function_call) (l : lconfig) (rc : rctx) (K : SelectFootprint.tracked) (ro : oid -> bool) (arr : oid -> Z).
Let s := call_machine c.
Let m := lc_mem l.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.
Hypothesis Ready : ready w md c.
Hypothesis Outside : returns_outside a c /\ services mode w md c.
Hypothesis Sig : fn_ret (call_function c) = RData.
Hypothesis Report : forall u xs, returning w md c l rc K ro arr u ->
  reports (function_lower w) result ge lo c l u K ro (RetData xs) (get_reg S64 RCX u).

Lemma dispatch pc v u x b cap d empty done fail :
  let lines := prefix empty fail ++ setup d ++ suffix empty done rc in
  compiles_to_amd64 md code -> honest w rt -> rc_framed rc = true -> objects_fit (m_regions m) ->
  returning w md c l rc K ro arr v -> scan w c v -> stack v mod 16 = 0 ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc -> home_lower w K m ro v b cap ->
  SelectTerms.guard_operand lo l b cap -> SelectGenericSend.loaded v x b u ->
  (forall xs, returned_data m (WPtr (mkPtr x cap)) = Some (inl xs) -> lfinal ge lo l (RetData xs)) ->
  (forall t why, returning w md c l rc K ro arr t -> bytes t = bytes v -> mapped t = mapped v ->
    get_reg S64 RAX t = x -> get_reg S64 RCX t = b -> returned_data m (WPtr (mkPtr x cap)) = Some (inr why) ->
    exists j, label_pc code fail = Some j /\ run (cut j) l j t) ->
  placed_at code pc lines -> (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  reaches mode c pc u -> run false l pc u.
Proof.
  intros lines Built H Framed Fit State Scan Align Slot D Root Operand ([Map Saved] & Bytes & A & C) Final Bad Here Inside Reach.
  pose proof (heap _ _ _ _ _ _ _ _ _ State) as Heap.
  pose proof (proj1 (home_evidence _ _ _ _ _ _ _ Root)) as Lower.
  pose proof (agrees _ _ _ _ _ x _ _ (retained_heap _ _ _ _ _ _ _ _ Heap) Lower) as Answer.
  refine (guarded a mode ge lo cut rep c l w md v K ro arr b cap u x pc empty fail (setup d ++ suffix empty done rc)
    Heap Lower (linked _ _ _ _ _ _ _ _ H Root) Operand Bytes Map A C ltac:(discriminate) _ Here Inside Reach).
  intros t B M R. assert (Same : forall r, get_reg S64 r t = get_reg S64 r u) by (intro; unfold get_reg; now rewrite R).
  rewrite Bytes in B. rewrite Map in M.
  assert (SP : stack t = stack v) by (unfold stack; rewrite Same; apply Saved; discriminate).
  assert (New : returning w md c l rc K ro arr t).
  { refine (moved _ _ _ _ _ _ _ _ v t Ready State B M SP _ _).
    - rewrite Same. apply Saved; discriminate.
    - intros r. rewrite Same. destruct r; apply Saved; discriminate. }
  unfold explains in Answer. cbn zeta in Answer. destruct (decide v x b) eqn:Dec.
  - destruct Built as (os & Build & Eq & Unique).
    destruct (SelectRoutes.placed_split _ _ _ _ Here) as [_ Setup].
    destruct (SelectRoutes.placed_split _ _ _ _ Setup) as [_ Tail].
    destruct (SelectRoutes.placed_cons _ _ _ _ Tail) as [_ R1].
    destruct (SelectRoutes.placed_cons _ _ _ _ R1) as [_ R2].
    destruct (SelectRoutes.placed_cons _ _ _ _ R2) as [_ R3].
    destruct (SelectRoutes.placed_cons _ _ _ _ R3) as [Label R4].
    destruct (SelectRoutes.placed_cons _ _ _ _ R4) as [Clear R5].
    destruct (SelectRoutes.placed_cons _ _ _ _ R5) as [End Rest].
    eexists. split; [exact (SelectRoutes.local_target _ _ _ Unique Label)|].
    unfold lines in Inside. rewrite !length_app in Inside. change (List.length (prefix empty fail)) with 14%nat in *.
    change (List.length (setup d)) with 4%nat in *. cbn [suffix app List.length] in Inside.
    rewrite Inside by lia. refine (SelectDataCall.empty a mode ge lo cut rep w md c l rc K ro arr Ready Outside Sig Report
      _ t New (Final _ Answer) Clear done End Rest _). intros; apply Inside; lia.
  - destruct Answer as [why Err]. exact (Bad t why New B M (eq_trans (Same RAX) A) (eq_trans (Same RCX) C) Err).
  - destruct Answer as (i & obj & -> & Member & Found & LiveObj & Range & Al & Good).
    refine (send a mode ge lo cut rep w md c l rc K ro arr Ready _ t d x i obj empty done Outside Sig Report Built H Framed Fit
      New (same_scan _ _ _ _ _ _ B M SP (pages _ _ _ _ _ _ _ _ _ State) Scan) (eq_trans (f_equal (fun z => z mod 16) SP) Align)
      Slot D (eq_trans (Same RAX) A) (eq_trans (Same RCX) C) _ Member Found LiveObj Range Al (Final _ Good)).
    unfold decide. now rewrite B.
Qed.

Theorem execute first pc v src addr b cap from :
  let lines := rejump_lines rc from None (EJumpPlain (PReturnData src)) in
  compiles_to_amd64 md code -> honest w rt -> rc_framed rc = true -> objects_fit (m_regions m) ->
  returning w md c l rc K ro arr v -> scan w c v -> stack v mod 16 = 0 ->
  pair_input rc s v src addr b -> wrap S64 b = b -> home_lower w K m ro v b cap ->
  SelectTerms.guard_operand lo l b cap ->
  let x := wrap S64 addr in
  (forall xs, returned_data m (WPtr (mkPtr x cap)) = Some (inl xs) -> lfinal ge lo l (RetData xs)) ->
  (forall t why, returning w md c l rc K ro arr t -> bytes t = bytes v -> mapped t = mapped v ->
    get_reg S64 RAX t = x -> get_reg S64 RCX t = b -> returned_data m (WPtr (mkPtr x cap)) = Some (inr why) ->
    exists j, label_pc code (check_fail_label (rc_cx rc) (mkKind 8 false 8)) = Some j /\ run (cut j) l j t) ->
  lreachable ge lo first l -> placed_at code pc lines -> (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  reaches mode c pc v -> run false first pc v.
Proof.
  intros lines Built H Framed Fit State Scan Align Pair Fits Root Operand x Final Bad Path Here Inside Reach.
  pose proof (area _ _ _ _ _ _ _ _ _ State) as Area. pose proof (registers _ _ _ _ _ _ _ _ _ State) as Frame.
  destruct (exit_link _ _ _ Area Framed) as [_ (d & Slot & D)].
  set (empty := local_label (rc_cx rc) from "ret" "empty"). set (done := local_label (rc_cx rc) from "ret" "done").
  set (fail := check_fail_label (rc_cx rc) (mkKind 8 false 8)).
  assert (Lines : lines = rflight_load rc src ++ (prefix empty fail ++ setup d ++ suffix empty done rc)).
  { unfold lines,rejump_lines,rpjump_lines,return_data_tail,slot_load,with_slot. rewrite Slot. reflexivity. }
  rewrite Lines in Here,Inside. rewrite length_app in Inside.
  destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Loads Rest].
  pose proof (SelectGenericSend.load_pointer a c lo first rc v Area Frame c (conj (Z.le_refl _) eq_refl) eq_refl
    (initial_cc _ _ _ Ready) v src addr b ltac:(repeat split; reflexivity) Pair Fits) as Trace.
  refine (SelectPair.finish_trace_by a mode ge lo cut rep c first pc v (rflight_load rc src) _ _ _ Trace Loads _ _).
  - intros line Member t. apply in_app_or in Member. destruct Member as [Left|Right].
    + exact (SelectAccessSetup.word_load_stays a mode _ _ _ _ Left t).
    + exact (SelectAccessSetup.lower_stays a mode _ _ _ _ Right t).
  - intro E. apply app_eq_nil in E as [_ E]. destruct src as [n|z|]; [|discriminate|contradiction].
    destruct Pair as [_ (off & Slt & _)]. unfold rlower_load,lower_load,slot_load,with_slot in E. rewrite Slt in E. discriminate.
  - intros. apply Inside. cbn [prefix app List.length] in Inside |- *. lia.
  - intros u Loaded Step. exists l. split; [exact Path|].
    refine (dispatch _ v u x b cap d empty done fail Built H Framed Fit State Scan Align Slot D Root Operand Loaded Final Bad Rest _ (Step Reach)).
    intros. apply Inside. lia.
Qed.
End Run.

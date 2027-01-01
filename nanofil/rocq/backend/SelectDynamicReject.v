(** A failed function check can read the header of a freed object.
    The caller loads both words from its own frame. The retained
    [[lower]] justifies the header read even in a nested call. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64StaticUsesLines Amd64AuditCompiler
  Amd64Compiled Amd64Labels Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn
  SelectPacket SelectALU SelectSpill SelectDriver SelectInv SelectCall SelectInvoke SelectRetained
  SelectRejected SelectNotFunction SelectFastSetup SelectRoutes.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma reject_run {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) {OutsideStep : OpenIR.effect} w md os x {rt} (a : addresses rt (output_lines os)) ge hs c s l next u p addr lw cap K ro arrays pc after (NotOpaque : forall b, cap <> OpaqueFn b) :
  let rc := context x in let lo := layout_of md in let loads := rflight_load rc (Tmp p) in
  let check := function_check (special_label (rc_cx rc) "notfn") in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> has_dispatch (pl_blocks (lowered x)) = true ->
  SelectRuntime.honest w rt -> SelectRuntime.ready w md c -> active_frame w md os a c s l u ->
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 ->
  limit (call_machine c) <= stack u <= stack (call_machine c) -> pair_input rc s u (Tmp p) addr lw ->
  retained_on w md c next u K ro arrays -> SelectRuntime.home_lower w K (lc_mem next) ro u lw cap ->
  SelectTerms.guard_operand lo next lw cap ->
  (forall n, cap = Fn n -> function_pointer ge n = Some (mkPtr lw (Fn n))) ->
  function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) ->
  lreachable ge lo l next -> lfinal ge lo next (Semantics.Trap NotAFunction) ->
  placed_at (output_lines os) pc (loads ++ check) ->
  (forall j, (pc < j < pc + List.length (loads ++ check))%nat -> cuts os md j = false) ->
  segment FileCall.owned result a hs ge lo (cuts os md) after c false l pc u.
Proof.
  intros rc lo loads check Built Unique X Has Honest Ready State Area BP Bounds Pair Heap Root Current Global Bad Steps Final Here Inside.
  assert (Small : wrap S64 addr = addr).
  { destruct Pair as [A _]. destruct (nm_find _ _) in A.
    - rewrite A. apply wrap_wrap.
    - destruct A as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  assert (Fits : wrap S64 lw = lw).
  { destruct Pair as [_ (d & _ & _ & ->)]. apply wrap_small,read_at_range. }
  assert (Nonempty : loads <> []).
  { destruct Pair as [_ (d & Slot & _)]. unfold loads,rflight_load,rlower_load,lower_load,slot_load,with_slot.
    rewrite Slot. intro E. apply app_eq_nil in E as [_ E]. discriminate. }
  set (v := set_reg S64 RAX addr u). set (z := set_reg S64 RCX lw v).
  set (post := fun dest l' t => dest = (@None target) /\ l' = next /\ t = z).
  destruct (current_call w md os a c s _ _ (SelectInv.continuation _ _ _ _ _ _ _ _ State)) as (parent & Eq & Borrow).
  assert (Run : fragment result a parent ge lo post loads pc l u).
  { eapply trace_fragment with (post:=eq z); [exact Nonempty| |intros t <-; exists next; now split].
    rewrite Eq in Area,BP,Pair.
    pose proof (load_arg a parent lo l rc u Area BP u ("a",RAX) false (Tmp p) addr
      (or_intror (or_introl eq_refl)) ltac:(repeat split; reflexivity) (proj1 Pair)) as Address.
    cbn [width] in Address. rewrite Small in Address.
    pose proof (load_lower a parent lo l rc u Area BP v ("c",RCX) (Tmp p) addr lw
      (or_intror (or_intror (or_intror (or_introl eq_refl))))
      ltac:(repeat split; try reflexivity; intros g; destruct g; reflexivity) Pair) as Lower.
    unfold loads,rflight_load. eapply trace_app with (mid:=eq v); [eapply trace_move; [exact Address|reflexivity]|].
    intros t <-. eapply trace_move; [exact Lower|reflexivity]. }
  assert (Outer : fragment result a c ge lo post loads pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|].
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _). rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct (placed_split _ _ _ _ Here) as [Load Check]. rewrite length_app in Inside.
  assert (Open : cuts os md (pc + List.length loads)%nat = false).
  { apply Inside. destruct loads; [contradiction|]. cbn [check function_check List.length]. lia. }
  destruct loads; [contradiction|].
  refine (placed_continuation FileCall.owned result a hs c ge lo (cuts os md) after _ _ l _ _ _ _ _
    (rt_refl _ _ _) Load eq_refl ltac:(intros; apply Inside; lia) Outer).
  intros dest l' t j _ (-> & -> & ->) To. cbn [destination] in To. rewrite To,Open.
  refine (rejected_call md os x a hs c ge lo next z _ after Built Unique X Has
    (SelectRuntime.ready_file _ _ _ Ready) Bounds Check ltac:(intros; apply Inside; unfold check,rc; lia) Final _).
  destruct (home_evidence _ _ _ _ _ _ _ Root) as [Live Named].
  pose proof (rejected_operand a w md c ge lo next u K ro arrays z cap NotOpaque) as Fail.
  cbn zeta in Fail. unfold z,v in Fail. rewrite get_set_reg_same in Fail by reflexivity.
  rewrite get_set_reg_other in Fail by discriminate.
  rewrite !get_set_reg_same in Fail by reflexivity. rewrite Fits,Small in Fail.
  apply Fail; try assumption; try reflexivity. split.
  - intros b E Ne. rewrite (Named b E Ne). exact (SelectRuntime.linked_singleton _ _ Honest).
  - intros n E. subst cap. exact (proj1 (SelectRuntime.linked_functions _ _ Honest _ _ (pinned_function _ _ _ _ _ _ _ Root))).
Qed.

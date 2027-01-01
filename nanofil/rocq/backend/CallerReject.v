(** A failed function check can read the header of a freed object.
    The caller loads both words from its own frame. The retained
    [[lower]] justifies the header read even in a nested call. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Maps Syntax Values Memory Semantics.
From Backend Require Import SelectTerms Plan Layout Regs EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AuditCompiler Amd64Compiled Amd64Labels Located
  SelectRep SelectFragment SelectMoves SelectReturn SelectPacket SelectSpill SelectDriver SelectInv
  SelectCall SelectInvoke SelectRetained SelectRejected SelectNotFunction SelectRoutes SelectRouting
  SelectExternal.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma reject_run {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) {OutsideStep : OpenIR.effect} w md os x {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c s l next u p addr lw cap K ro arrays pc after (NotOpaque : forall b, cap <> OpaqueFn b) :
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
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) after c false l pc u.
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
  assert (Stay : stays_on route loads).
  { intros x0 X0 t. unfold loads,rflight_load in X0. apply in_app_iff in X0 as [First|Second].
    - unfold rload,with_slot in First. destruct (nm_find p (rc_reg rc)); [|destruct (slot (rc_cx rc) (KTmp p))];
        destruct First as [<-|[]]; apply ordinary_here; discriminate.
    - unfold rlower_load,lower_load,slot_load,with_slot in Second. destruct (slot (rc_cx rc) (KLower (KTmp p)));
        destruct Second as [<-|[]]; apply ordinary_here; discriminate. }
  destruct loads; [contradiction|].
  refine (placed_local route c ge lo (cuts os md) after _ _ l _ _ _ _ _ Stay
    (rt_refl _ _ _) Load eq_refl ltac:(intros; apply Inside; lia) Outer).
  intros dest l' t j _ (-> & -> & ->) To. cbn [destination] in To. rewrite To,Open.
  enough (BadOperand : rejected a c lo next z).
  { destruct (handler md os x Built Unique X Has) as (dst & Target & Place & Interior).
    set (fail := special_label (rc_cx (context x)) "notfn") in *.
    refine (placed_local route c ge lo (cuts os md) after (guard_exit next fail z) _ next _ check _ next z _
      (rt_refl _ _ _) Check eq_refl ltac:(intros; apply Inside; lia)
      (reject a c ge lo next fail dst Target z _ BadOperand)).
    - intros dst0 cfg0 v0 j0 _ (-> & -> & SP) At. change (label_pc (output_lines os) fail = Some j0) in At.
      rewrite Target in At. injection At as <-. rewrite Interior by (cbn [reporter List.length]; lia).
      refine (placed_local route c ge lo (cuts os md) after (fun _ _ _ => False) _ next _ reporter dst next v0 _
        (rt_refl _ _ _) Place eq_refl _ _).
      + intros until j0. contradiction.
      + intros line H t. destruct H as [<-|[<-|[<-|[]]]]; try (apply ordinary_here; discriminate).
        eapply runtime_here; [exact (Place 2%nat _ eq_refl)|now apply (runtime_external md _ _ Built)|reflexivity].
      + intros j0 J. apply Interior. lia.
      + eapply report_run; [exact (SelectRuntime.ready_file _ _ _ Ready)|now rewrite SP|now apply (runtime_external md _ _ Built)|exact Final].
    - intros line H t. repeat destruct H as [<-|H]; try contradiction; apply ordinary_here; discriminate. }
  destruct (home_evidence _ _ _ _ _ _ _ Root) as [Live Named].
  pose proof (rejected_operand a w md c ge lo next u K ro arrays z cap NotOpaque) as Fail.
  cbn zeta in Fail. unfold z,v in Fail. rewrite get_set_reg_same in Fail by reflexivity.
  rewrite get_set_reg_other in Fail by discriminate.
  rewrite !get_set_reg_same in Fail by reflexivity. rewrite Fits,Small in Fail.
  apply Fail; try assumption; try reflexivity. split.
  - intros b E Ne. rewrite (Named b E Ne). exact (SelectRuntime.linked_singleton _ _ Honest).
  - intros n E. subst cap. exact (proj1 (SelectRuntime.linked_functions _ _ Honest _ _ (pinned_function _ _ _ _ _ _ _ Root))).
Qed.

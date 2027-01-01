(** The machine can reject a function pointer after reading a word of
    the object's header. The caller's packet gives it permission to
    read that word even when it cannot read the payload. *)
From Backend Require Import SelectScalar SelectNotFunction Amd64Flow Amd64Procedure Amd64Step Amd64Asm Amd64AuditDecode Amd64StaticUsesLines.
From Backend Require BufferedBase BufferEntry RootSegment.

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

Lemma packet_header c m u a n : header_read m u a n -> BufferEntry.owned c m u a n Read.
Proof. intro H. right. right. right. left. now split. Qed.
Lemma report_packet {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc l u :
  0 <= limit (call_machine c) - stack_slack -> limit (call_machine c) <= stack u <= stack (call_machine c) ->
  label_pc code "filc_check_function_call_fail" = None -> lfinal ge lo l (Semantics.Trap NotAFunction) ->
  fragment_with BufferEntry.owned result a c ge lo (fun _ _ _ => False) reporter pc l u.
Proof.
  intros Low Range External Final. unfold reporter. cbn [fragment_with].
  do 2 (split; [eexists; split; [reflexivity|intros; discriminate]|];
    intro; exists l; split; [apply rt_refl|]; left; split; [reflexivity|]).
  assert (D : file_decode code (ins0 "call" [plt "filc_check_function_call_fail"]) = Some (Extra (Report (Semantics.Trap NotAFunction)))).
  { unfold file_decode. cbn [local_call helper_form ins0 plt]. now rewrite External. }
  split.
  { eexists. split; [exact D|]. intros addr n need Touch. injection Touch as <- <- <-. left.
    left. unfold stack_slack in *. pose proof (get_reg_range S64 RSP u) as Bound. fold (stack u) in Bound.
    rewrite !get_set_reg_other by discriminate. fold (stack u).
    rewrite wrap_small by lia. lia. }
  intro last. rewrite (reporter_stop a last _ _ _ _ D). exists l. split; [apply rt_refl|exact Final].
Qed.
Lemma reject_run {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os x {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c s l next u p addr lw cap K ro arrays pc after (NotOpaque : forall b, cap <> OpaqueFn b) :
  let rc := context x in let lo := layout_of md in let loads := rflight_load rc (Tmp p) in
  let check := function_check (special_label (rc_cx rc) "notfn") in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> has_dispatch (pl_blocks (lowered x)) = true ->
  SelectRuntime.honest w rt -> BufferedBase.ready w md c ->
  fragment_with BufferEntry.owned result a c ge lo (fun dest l' t => dest = (@None target) /\ l' = next /\ t = set_reg S64 RCX lw (set_reg S64 RAX addr u)) loads pc l u ->
  limit (call_machine c) <= stack u <= stack (call_machine c) -> pair_input rc s u (Tmp p) addr lw ->
  retained_on w md c next u K ro arrays -> SelectRuntime.home_lower w K (lc_mem next) ro u lw cap ->
  SelectTerms.guard_operand lo next lw cap ->
  (forall n, cap = Fn n -> function_pointer ge n = Some (mkPtr lw (Fn n))) ->
  function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) ->
  lreachable ge lo l next -> lfinal ge lo next (Semantics.Trap NotAFunction) ->
  placed_at (output_lines os) pc (loads ++ check) ->
  (forall j, (pc < j < pc + List.length (loads ++ check))%nat -> cuts os md j = false) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md) after c false l pc u.
Proof.
  intros rc lo loads check Built Unique X Has Honest Ready Outer Bounds Pair Heap Root Current Global Bad Steps Final Here Inside.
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
  refine (RootSegment.placed_local route c ge lo (cuts os md) after _ _ l _ _ _ _ _ Stay
    (rt_refl _ _ _) Load eq_refl ltac:(intros; apply Inside; lia) Outer).
  intros dest l' t j _ (-> & -> & ->) To. cbn [destination] in To. rewrite To,Open.
  enough (BadOperand : rejected_with a c lo next BufferEntry.owned z).
  { destruct (handler md os x Built Unique X Has) as (dst & Target & Place & Interior).
    set (fail := special_label (rc_cx (context x)) "notfn") in *.
    refine (RootSegment.placed_local route c ge lo (cuts os md) after (guard_exit next fail z) _ next _ check _ next z _
      (rt_refl _ _ _) Check eq_refl ltac:(intros; apply Inside; lia)
      (reject_with a c ge lo next fail dst Target BufferEntry.owned z _ BadOperand)).
    - intros dst0 cfg0 v0 j0 _ (-> & -> & SP) At. change (label_pc (output_lines os) fail = Some j0) in At.
      rewrite Target in At. injection At as <-. rewrite Interior by (cbn [reporter List.length]; lia).
      refine (RootSegment.placed_local route c ge lo (cuts os md) after (fun _ _ _ => False) _ next _ reporter dst next v0 _
        (rt_refl _ _ _) Place eq_refl _ _).
      + intros until j0. contradiction.
      + intros line H t. destruct H as [<-|[<-|[<-|[]]]]; try (apply ordinary_here; discriminate).
        eapply runtime_here; [exact (Place 2%nat _ eq_refl)|now apply (runtime_external md _ _ Built)|reflexivity].
      + intros j0 J. apply Interior. lia.
      + eapply report_packet; [exact (proj1 (BufferedBase.limits _ _ _ Ready))|now rewrite SP|now apply (runtime_external md _ _ Built)|exact Final].
    - intros line H t. repeat destruct H as [<-|H]; try contradiction; apply ordinary_here; discriminate. }
  destruct (home_evidence _ _ _ _ _ _ _ Root) as [Live Named].
  pose proof (rejected_operand_with BufferEntry.owned packet_header a w md c ge lo next u K ro arrays z cap NotOpaque) as Fail.
  cbn zeta in Fail. unfold z,v in Fail. rewrite get_set_reg_same in Fail by reflexivity.
  rewrite get_set_reg_other in Fail by discriminate.
  rewrite !get_set_reg_same in Fail by reflexivity. rewrite Fits,Small in Fail.
  apply Fail; try assumption; try reflexivity. split.
  - intros b E Ne. rewrite (Named b E Ne). exact (SelectRuntime.linked_singleton _ _ Honest).
  - intros n E. subst cap. exact (proj1 (SelectRuntime.linked_functions _ _ Honest _ _ (pinned_function _ _ _ _ _ _ _ Root))).
Qed.

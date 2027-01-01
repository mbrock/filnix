(** A runtime helper borrows the physical stack of a buffered call.
    The public call still determines the path to the helper and owns
    the IR state when the helper returns or reports a [[trap]]. *)
From Backend Require BufferedAccess BufferedBase FixedSender BufferedScan BufferedPins.
From Backend Require BufferedOrigin.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Checks
  Amd64AuditCompiler Amd64NativeHeap Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectRouting.
From Backend Require SelectExternal RootKind PacketRoot PacketTransfer BufferEntry ImageOrigin ColdOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem invoke_access {E : OpenIR.effect} {result : FileCall.exit_contract} w md {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) ge lo cut rep c l pc v name :
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c in
  let d := PacketTransfer.physical c in
  BufferedAccess.ready w md c -> honest w rt ->
  reaches mode c pc v -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  stays mode (ins0 "call" [plt name]) v -> label_pc (output_lines os) name = None ->
  name <> "_setjmp" -> ~ reporter name -> limit (call_machine c)-1072 <= stack v <= stack (call_machine c) ->
  checked_input w name v -> borrows w d name v ->
  (forall why, allowed_stop w name v why -> finished result ge lo c l (RuntimeStop name why) v) ->
  (forall t, valid_call w name v -> borrows w d name v -> call_helper rt name v = Some t ->
    borrowed_storage w d name v t -> reaches mode c (S pc) t ->
    exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) t) -> run false l pc v.
Proof.
  intros run d Ready H Reach Here Local External Native Ordinary Range Valid Loan Stop Return.
  assert (Other : name <> "filc_optimized_access_check_fail") by (intro Bad; apply Ordinary; subst; unfold reporter; simpl; auto).
  assert (No : reporter_reason name = None).
  { unfold reporter_reason. repeat match goal with |- context [if String.eqb name ?s then _ else _] =>
      destruct (String.eqb_spec name s); [subst; exfalso; apply Ordinary; unfold reporter; simpl; auto 9|] end.
    reflexivity. }
  eapply routed_line; [exact Here|exact Local| |].
  - exists (Basic (Invoke name)). split.
    2: { intros p n r Touch. injection Touch as <- <- <-. left. left.
         pose proof (proj1 (BufferedAccess.limits _ _ _ Ready)) as Low.
         pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound.
         change (0 <= limit (call_machine c) - stack_slack) in Low.
         fold (stack v). unfold stack_slack in *. rewrite wrap_small by lia. lia. }
    unfold file_decode. change (local_call _ _) with (label_pc (output_lines os) name). rewrite External.
    change (extra_decode _) with (match reporter_reason name with
      | Some why => Some (Report why) | None => if String.eqb name "_setjmp" then Some Capture else None end).
    rewrite No. apply String.eqb_neq in Native. rewrite Native.
    change (audit_decode _) with (Some (if String.eqb name "filc_optimized_access_check_fail" then Fail else Invoke name)).
    apply String.eqb_neq in Other. now rewrite Other.
  - intro h. pose proof (external_plt a h pc name v External Other Native) as Step.
    rewrite No in Step. unfold ins0 in Step. unfold helper_result in Step. destruct (call_helper rt name v) as [t|] eqn:Call.
    + rewrite Step. apply (Return t (checked_valid w name v Valid) Loan eq_refl (borrowed_ok _ _ H d name v t Valid Loan Call)).
      eapply reach_step; [exact Reach|exact Here|exact Local|exact Step].
    + destruct (total _ _ H name v Valid Ordinary Call) as [why Halt].
      unfold without_return,runtime_stop in Step. rewrite Halt in Step. rewrite Step. apply Stop. eapply stop_ok; eassumption.
Qed.

(** A compiled runtime call stays in this file. The service rule checks
    the instruction at the reached PC before it grants the loan. *)
Lemma grant_access w md {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) c l pc v name :
  let d := PacketTransfer.physical c in
  BufferedAccess.ready w md c -> honest w rt -> compiles_to_amd64 md (output_lines os) ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  reaches mode c pc v -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  SelectExternal.runtime_name name = true -> name <> "filc_prepare_to_return_with_data" ->
  ~ reporter name -> SelectRuntime.site (call_machine c) name v ->
  represents_memory w v (lc_mem l) -> coherent v (lock_state w (bytes v) (tls (call_machine c))) ->
  helper_input w (call_machine c) name v ->
  checked_input w name v /\ borrows w d name v.
Proof.
  intros d Ready H Comp [Out Sites] Reach Here Runtime Other Ordinary Site Hist Lock Guard.
  pose proof (SelectExternal.compiled_external _ _ _ Comp Runtime) as External.
  pose proof (runtime_here mode pc name v Here External Runtime) as Local.
  pose proof (service_here mode w c pc v _ Reach Here Local
    (ex_intro _ name (conj Here (conj Ordinary (or_introl Runtime))))) as Service.
  unfold BufferedBase.support,BufferedOrigin.lender in Sites.
  rewrite (proj1 Ready) in Sites.
  destruct (Sites pc _ name v _ H Comp Out Service Here (or_introl (conj External eq_refl))
    Hist (or_introl Site) Lock Guard) as [Valid Loan].
  assert (Input : checked_input w name v) by (unfold checked_input; now rewrite (proj2 (String.eqb_neq _ _) Other)).
  now split.
Qed.

Theorem line_access {E : OpenIR.effect} {result : FileCall.exit_contract} w md {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) ge lo cut rep c l pc v name :
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c in
  let d := PacketTransfer.physical c in
  BufferedAccess.ready w md c -> honest w rt -> compiles_to_amd64 md (output_lines os) ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  reaches mode c pc v -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  SelectExternal.runtime_name name = true -> name <> "filc_prepare_to_return_with_data" ->
  ~ reporter name -> SelectRuntime.site (call_machine c) name v ->
  represents_memory w v (lc_mem l) -> coherent v (lock_state w (bytes v) (tls (call_machine c))) ->
  helper_input w (call_machine c) name v ->
  (forall why, allowed_stop w name v why -> finished result ge lo c l (RuntimeStop name why) v) ->
  (forall t, valid_call w name v -> borrows w d name v -> call_helper rt name v = Some t ->
    borrowed_storage w d name v t -> reaches mode c (S pc) t ->
    exists next, lreachable ge lo l next /\ run (cut (S pc)) next (S pc) t) -> run false l pc v.
Proof.
  intros run d Ready H Comp Out Reach Here Runtime Other Ordinary Site Hist Lock Guard.
  assert (Native : name <> "_setjmp").
  { intro Eq. subst name. destruct Site as (_ & _ & _ & Listed). unfold compiler_call,reporter,partial,partial_helpers,site_helpers in Listed.
    simpl in Listed. intuition discriminate. }
  pose proof (SelectExternal.compiled_external _ _ _ Comp Runtime) as External.
  pose proof (runtime_here mode pc name v Here External Runtime) as Local.
  destruct (grant_access w md a mode c l pc v name Ready H Comp Out Reach Here Runtime Other Ordinary Site Hist Lock Guard) as [Input Loan].
  refine (invoke_access w md a mode ge lo cut rep c l pc v name Ready H Reach Here Local External Native Ordinary _ Input Loan).
  destruct Site as [Range _]. destruct (_ || _)%bool in Range; [lia|].
  destruct (String.eqb _ _) in Range; [lia|]. destruct (String.eqb _ _) in Range; lia.
Qed.

Definition invoke {E result} w md {rt os} a mode ge lo cut rep c l pc v name R :=
  @invoke_access E result w md rt os a mode ge lo cut rep c l pc v name (BufferedAccess.ordinary _ _ _ R).
Definition grant w md {rt os} a mode c l pc v name R :=
  @grant_access w md rt os a mode c l pc v name (BufferedAccess.ordinary _ _ _ R).
Definition line {E result} w md {rt os} a mode ge lo cut rep c l pc v name R :=
  @line_access E result w md rt os a mode ge lo cut rep c l pc v name (BufferedAccess.ordinary _ _ _ R).

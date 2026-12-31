(** We check the generic path before the linker chooses an entry.
    A call with doubles needs this check even if the linker later
    selects the fast path. Single and extended precision arguments
    and floating-point results still require a fast entry. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs EmitObject Amd64Word Amd64Machine Amd64File
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Gimso SelectRep SelectReturn SelectDriver
  SelectOutsideForm SelectImportSegment SelectImportPacket SelectNamedSpan SelectThunkRead SelectLibrary SelectImportResult.
From Backend Require SelectNamedSend SelectStubPrefix SelectResult SelectThunkExit EmitThunk EmitInst SelectThunkPacket.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A compiled callee returns exactly one cell. The same [[thunk]]
    also accepts a library reply with more space after that cell. *)
Lemma compiled_reply {w K m ro c v r o} :
  SelectIndirectLink.buffer_payload w K m ro c v r o o ->
  exists body, SelectIndirectLink.library_payload w K m ro c v r body o.
Proof.
  intros [Size Cell]. exists o. split; [now apply SelectIndirectLink.exact_space|exact Cell].
Qed.

(** The compiler puts the generic label after the fast call's jump.
    No allocation separates that label from the first copy when all
    the arguments fit in the thread buffer. *)
Lemma emitted sy md n sig d args t :
  let ks := map Validate.arg_class args in let label := (prefix_name n sig ++ ".generic")%string in
  generic_capable d args = true ->
  Abi.lower_thunk sy md (mkThunkCall n (SigNumber sig) (Abi.result_ret d) ks) = Some t ->
  exists res srcs before after, Abi.adapter_return (Abi.result_ret d) = Some res /\
    channel_offsets (ar_copies res) = Some srcs /\
    EmitThunk.thunk_lines t = before ++ [Layout.label label] ++ SelectNamedSend.lines args ++
      returning n sig d res srcs ++ after.
Proof.
  intros ks label. unfold generic_capable. destruct (Abi.call_symbol_signature _ _) as [[tag|]|]; try discriminate.
  assert (Shape : forall r, (match Abi.result_ret r with RVoid | RClass (W | L | P) => true | _ => false end) = true ->
    exists res srcs zeros rs, Abi.adapter_return (Abi.result_ret r) = Some res /\
      Abi.ret_kinds (Abi.result_ret r) = Some rs /\ ar_return res = Registers /\
      channel_offsets (ar_copies res) = Some srcs /\ channel_offsets (ar_zeros res) = Some zeros /\
      8 * Zlength rs = fst (Abi.generic_result r)).
  { intros [|x k|xs]; try destruct k; try discriminate; intros; do 4 eexists; repeat split; reflexivity. }
  intro Ok.
  destruct (Shape d ltac:(destruct (Abi.result_ret d) as [k| | |]; try destruct k; easy))
    as (res & srcs & zeros & rs & Res & Ret & Form & Copies & Zeros & Need).
  assert (Size : 8 * Zlength ks <= EmitInst.inline_bytes).
  { unfold ks. rewrite Zlength_correct,length_map. apply Z.leb_le.
    destruct (Abi.result_ret d) as [k| | |]; try destruct k; try discriminate;
      apply andb_true_iff in Ok as [Ok _]; now apply andb_true_iff in Ok as [_ Ok]. }
  unfold Abi.lower_thunk. cbn [tc_name tc_sig tc_ret tc_classes]. rewrite Res,Ret. intros [= <-].
  exists res,srcs. unfold EmitThunk.thunk_lines. cbn [th_name th_sig th_words th_result th_cells th_args_size th_need].
  rewrite Form,Copies,Zeros. destruct (typed_locations _ _) as [[ls ns] rest].
  match goal with |- context [EmitThunk.thunk_generic_return _ _ ?size _ _ _ _] => change size with (8 * Zlength rs) end.
  match goal with |- context [EmitThunk.thunk_outline_ensure ?size _] => change size with (8 * Zlength ks) end.
  unfold EmitThunk.thunk_outline_ensure. rewrite Z.gtb_ltb, (proj2 (Z.ltb_ge _ _) Size).
  rewrite Need. replace (Zlength ks) with (Z.of_nat (List.length args)) by (unfold ks; now rewrite Zlength_correct,length_map).
  repeat rewrite app_assoc. rewrite app_nil_r.
  match goal with |- context [((((?before ++ [?jmp;?lab]) ++ _) ++ _) ++ _) ++ ?after] =>
    exists (before ++ [jmp]),after end.
  split; [reflexivity|]. split; [reflexivity|].
  unfold SelectNamedSend.lines, SelectThunkPacket.setup, SelectThunkPacket.send, returning, returning_at, label, prefix_name, SelectOutsideForm.target.
  repeat rewrite <- app_assoc. reflexivity.
Qed.

From Backend Require Import Amd64Memory Amd64Step Amd64Flow Amd64Procedure Amd64AllocatedHome Amd64Labels
  Located SelectFile SelectImportLane SelectIndirectLink SelectFramed SelectCall SelectRuntime.
From Backend Require SelectRetained SelectInline SelectLibraryMachine.

Definition symbol_for n tag := entry_symbol tag (name_text n).
Definition stem n tag := (".L" ++ symbol_for n tag)%string.
Definition start_lines n tag args := let p := stem n tag in
  SelectLibraryMachine.adapter_prefix (Abi.fast_args args) (import_alloc args) n (p ++ ".fail") tag (p ++ ".generic").
Definition send_pc code n tag args entry := match tag with
  | SigNumber _ => label_pc code (stem n tag ++ ".generic")
  | SigNever _ _ => Some (entry + List.length (start_lines n tag args))%nat end.
Definition capable tag := match tag with SigNumber _ => generic_capable | SigNever _ _ => long_capable end.

(** The compiler emits a separate copy of each thunk. We check the
    copy in this file so that no other instruction can start a new
    proof halfway through the transfer. *)
Definition check_for os md n tag args rc d :=
  if capable tag (binding_of rc d) args then
    match d,Abi.adapter_return (type_of rc d) with
    | General dest, Some res => spans_for os md (symbol_for n tag) (stem n tag) (start_lines n tag args)
        (send_pc (output_lines os) n tag args) args rc dest res
    | _,_ => false end
  else true.

Definition check os md n sig := check_for os md n (SigNumber sig).

(** Two long calls can have the same signature word and still need
    different amounts of stack space. We check both codes in the
    label before we follow the call into the thunk. *)
Definition long_check os md n r k args rc d :=
  let res := binding_of rc d in let tag := SigNever r k in
  match Abi.call_symbol_signature res args with
  | Some (SigNever rv av) => (r =? rv) && (k =? av) && long_capable res args &&
      SelectStubGetter.external md (output_lines os) RefStrong n &&
      negb (variadic_thunk md (ins0 "call" [sym (symbol_for n tag)])) &&
      check_for os md n tag args rc d
  | _ => false end.

Lemma long_spec os md n r k args rc d :
  let res := binding_of rc d in let tag := SigNever r k in let code := output_lines os in
  long_check os md n r k args rc d = true ->
  Abi.call_symbol_signature res args = Some tag /\ Abi.call_signature res args = Some Abi.never_signature /\
  long_capable res args = true /\ check_for os md n tag args rc d = true /\
  SelectStubGetter.external md code RefStrong n = true /\ exists entry,
  label_pc code (symbol_for n tag) = Some entry /\
  (entry_at os md entry || variadic_thunk md (ins0 "call" [sym (symbol_for n tag)])) = false.
Proof.
  intros res tag code. unfold long_check. fold res.
  destruct (Abi.call_symbol_signature res args) as [[|rv av]|] eqn:Name; try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq,negb_true_iff. intros [[[[[<- <-] Long] Getter] Var] Test].
  split; [reflexivity|]. split.
  { unfold Abi.call_symbol_signature in Name. destruct (Abi.call_signature _ _) as [sg|]; [|discriminate].
    cbn iota in Name. destruct (sg =? Abi.never_signature) eqn:E; [|discriminate].
    f_equal. exact (proj1 (Z.eqb_eq _ _) E). }
  split; [exact Long|]. split; [exact Test|]. split; [exact Getter|].
  unfold check_for in Test. cbn [capable] in Test. fold res in Test. rewrite Long in Test.
  destruct d; try discriminate. destruct (Abi.adapter_return _) as [adapter|]; [|discriminate].
  unfold spans_for in Test. fold tag code in Test.
  destruct (label_pc code (symbol_for n tag)) as [entry|] eqn:At; [|discriminate].
  destruct (send_pc code n tag args entry); [|discriminate].
  destruct (label_pc code (stem n tag ++ ".out")); [|discriminate].
  destruct (channel_offsets (ar_copies adapter)); [|discriminate].
  apply andb_true_iff in Test as [Both _]. apply andb_true_iff in Both as [Start _].
  exists entry. split; [reflexivity|]. apply orb_false_iff. split; [|exact Var].
  apply not_entry,(proj2 (span_spec _ _ _ _ Start)). split; [lia|]. apply Nat.lt_add_pos_r. apply Nat.lt_0_succ.
Qed.

Local Open Scope nat_scope.
Lemma checked os md n tag args rc d :
  let code := output_lines os in let lines := SelectNamedSend.lines args in
  capable tag (binding_of rc d) args = true -> check_for os md n tag args rc d = true ->
  exists dest entry send exit res srcs, d = General dest /\
    Abi.adapter_return (SelectResult.result_type rc dest) = Some res /\ channel_offsets (ar_copies res) = Some srcs /\
    label_pc code (symbol_for n tag) = Some entry /\ straight md os entry (start_lines n tag args) /\
    send_pc code n tag args entry = Some send /\ straight md os send lines /\
    send + List.length lines < List.length code /\
    straight md os (send + List.length lines) (returning_at (stem n tag) (binding_of rc d) res srcs) /\
    label_pc code (stem n tag ++ ".out") = Some exit /\ straight md os exit SelectThunkExit.epilogue.
Proof.
  intros code lines Ok. unfold check_for. rewrite Ok. destruct d as [dest| |]; try discriminate.
  cbn [type_of]. destruct (Abi.adapter_return _) as [res|] eqn:Result; [|discriminate].
  unfold spans_for. fold code. destruct (label_pc code (symbol_for n tag)) as [entry|] eqn:Label; [|discriminate].
  destruct (send_pc code n tag args entry) as [send|] eqn:SendPC; [|discriminate].
  destruct (label_pc code (stem n tag ++ ".out")) as [exit|]; [|discriminate].
  destruct (channel_offsets _) as [srcs|] eqn:Copies; [|discriminate].
  rewrite !andb_true_iff. intros [[Start Both] End]. apply span_spec in Start,Both,End.
  destruct (split_span _ _ _ _ _ Both) as [Send Tail].
  assert (Bound : send + List.length lines < List.length code).
  { pose proof (proj1 Tail 0%nat _ eq_refl) as At. rewrite Nat.add_0_r in At. fold code lines in At.
    apply nth_error_Some. rewrite At. discriminate. }
  exists dest,entry,send,exit,res,srcs. cbn [binding_of]. repeat (split; [first [reflexivity|assumption]|]). exact End.
Qed.

(** A pointer uses two registers on return. We prove that the lower
    in RCX still names the object that the library returned. *)
Theorem receive {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : SelectRouting.routing a) c ge rep l pc v exit (label : string) rc d res srcs inner K m ro o k :
  let cut := cuts os md in let run := SelectRouting.run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) cut rep c in
  Abi.adapter_return (SelectResult.result_type rc d) = Some res -> channel_offsets (ar_copies res) = Some srcs ->
  unique_labels (output_lines os) = true -> label_pc (output_lines os) (label ++ ".out") = Some exit ->
  straight md os pc (returning_at label (SelectResult.result_binding rc d) res srcs) ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls (call_machine c) ->
  tls (call_machine inner) = tls (call_machine c) -> fn_ret (call_function inner) = SelectResult.result_type rc d ->
  Z.land (get_reg S8 RAX v) 1 = 0%Z ->
  (exists body, library_payload w K m ro inner v (SelectResult.result_binding rc d) body o) ->
  (forall t, bytes t = bytes v -> mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
    (forall r, In r [R13;R14;R15;RBX;R12] -> get_reg S64 r t = get_reg S64 r v) ->
    caller_registers m t K ro (SelectResult.result_type rc d) k o ->
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX t) (ptr_cap p)) ->
    run (cut exit) l exit t) -> run (cut pc) l pc v.
Proof.
  intros cut run Res Off Unique Exit [Here Inside] Space Back BX TLS Kind
    Clear (body & Size & x & low & cap & [Data Shadow] & Root & Raw & Value) Done.
  rewrite TLS in Data,Shadow.
  refine (thunk_result a mode c ge (layout_of md) cut rep l pc v (label ++ ".out")%string (label ++ ".retok")%string
    (label ++ ".exc")%string exit rc d res srcs x low Res Off Unique Here Inside Space Back BX Exit Clear Size Data Shadow _).
  intros t Bytes Map BP Regs Zero Words.
  assert (Home : home_lower w K m ro t low cap).
  { eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|]. intros p _. now rewrite Bytes,Map. }
  assert (X : wrap S64 x = x) by (rewrite <- Data; apply wrap_small,read_at_range).
  assert (Lw : wrap S64 low = low) by (rewrite <- Shadow; apply wrap_small,read_at_range).
  destruct d as [[q|]|q]; cbn [SelectResult.result_binding destination_result] in Value; subst o;
    apply (Done t Bytes Map BP Regs).
  - cbn [SelectResult.result_type destination_type]. destruct (temp_is_w rc q).
    + right. split; [reflexivity|]. split; [exact Zero|]. rewrite X in Words. rewrite <- Words.
      cbn [SelectAdapterStep.receive]. unfold get_reg. now rewrite wrap_narrower by (cbn; lia).
    + left. exact (conj Zero Words).
  - intros p. destruct (temp_is_w rc q); discriminate.
  - now left.
  - discriminate.
  - rewrite X,Lw in Words. destruct Words as [A B]. rewrite <- B in Home.
    left. exact (conj Zero (conj A (proj1 (SelectRetained.home_evidence _ _ _ _ _ _ _ Home)))).
  - intros p [= <-]. rewrite Lw in Words. now rewrite (proj2 Words).
Qed.

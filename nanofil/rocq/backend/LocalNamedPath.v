(** The [[thunk]] calls a getter in its own file to find the function
    object. We follow that call and its return while the public adapter
    still owns the argument buffer. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64Labels
  Amd64AuditCompiler Amd64AuditTransfer Amd64AuditRegisters Amd64Compiled Located Gimso SelectRep SelectRuntime SelectFile SelectFragment SelectStack
  SelectDriver SelectCall SelectReturn SelectGetter SelectGetterCall SelectFunctionGet SelectRoutes
  SelectStubGuard SelectMismatch SelectSpanGuard SelectImport SelectStubPrefix SelectSpill SelectPacket SelectWire SelectReservation
  SelectMixed SelectMixedWire.
From Backend Require Import SelectRouting SelectLayout.
From Backend Require SelectInv SelectImportRun ImageLibraryLines.
From Backend Require RootLibraryPrefix RootSaved SelectNamedGetter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require BufferEntry BufferedBase BufferedSegment RootSegment LocalSave.
Section PublicPath.
Context {rt code} (a : addresses rt code) (ge : genv) (lo : layout) (c : function_call) {result : FileCall.exit_contract}.
Lemma follows_by (mode : routing a) post lines pc l u last :
  stays_on mode lines -> placed_at code pc lines -> (pc + List.length lines)%nat = last -> reaches mode c pc u ->
  fragment_with BufferEntry.owned result a c ge lo post lines pc l u ->
  fragment_with BufferEntry.owned result a c ge lo (fun dst next v => post dst next v /\
    forall j, SelectFragment.destination code last dst j -> reaches mode c j v) lines pc l u.
Proof.
  revert pc l u. induction lines as [|line lines IH]; intros pc l u Local Here Len Reach Run.
  - split; [exact Run|]. intros j Eq. change (j = last) in Eq. cbn in Len. now replace j with pc by lia.
  - destruct (placed_cons _ _ _ _ Here) as [At Tail]. cbn [List.length] in Len.
    specialize (IH (S pc)). assert (Rest : stays_on mode lines) by (intros x X; apply Local; now right).
    destruct line as [[|name]| |op suf args|]; try contradiction.
    + apply IH; [exact Rest|exact Tail|lia|exact (reach_label mode c pc u name Reach At)|exact Run].
    + destruct Run as [Safe Step]. split; [exact Safe|]. intro h. specialize (Step h).
      destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|] eqn:Go; [|exact Step|contradiction].
      pose proof (reach_step mode c pc u op suf args h j v Reach At (Local _ (or_introl eq_refl) u) Go) as Next.
      destruct Step as (next & Path & [[-> More]|(dst & D & Done)]).
      * exists next. split; [exact Path|]. left. split; [reflexivity|]. apply IH; [exact Rest|exact Tail|lia|exact Next|exact More].
      * exists next. split; [exact Path|]. right. exists dst. split; [exact D|]. split; [exact Done|].
        intros k E. replace k with j; [exact Next|]. destruct dst; cbn [SelectFragment.destination] in *; congruence.
Qed.
End PublicPath.
Theorem getter_call_by {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) c ge lo (mode : routing a) cut rep result l pc name dst u target (HereRoute : stays mode (ins0 "call" [target]) u) :
  let s := call_machine c in let resume := S pc in let v := push_address u (address_of a resume) in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  (target = sym name \/ target = plt name) -> nth_error code pc = Some (ins0 "call" [target]) ->
  label_pc code name = Some dst -> (resume < List.length code)%nat -> reaches mode c pc u ->
  8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 -> accessible S64 (stack u - 8) u = true ->
  (reaches mode c dst v -> caller_pc v = address_of a resume -> run (cut dst) l dst v) ->
  run false l pc u.
Proof.
  intros s resume v run Target Here Label Bound Reach Range Low Map Next.
  assert (Local : local_call code (ins0 "call" [target]) = Some dst) by (destruct Target as [->| ->]; exact Label).
  assert (SP : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  eapply routed_line; [exact Here|exact HereRoute| |].
  - exists (Direct dst). split; [unfold file_decode; unfold ins0 in Local; rewrite Local; reflexivity|].
    intros p n r Touch. rewrite file_attempted_direct in Touch.
    change (Some (wrap S64 (stack u - 8),8,Write) = Some (p,n,r)) in Touch.
    rewrite SP in Touch. injection Touch as <- <- <-. left. left. fold s. intuition lia.
  - intro h. assert (Go : file_step a h pc (ins0 "call" [target]) u = Some (Go dst,v)).
    { unfold file_step. rewrite Local. fold (stack u). unfold resume in Bound. apply Nat.ltb_lt in Bound.
      unfold v, push_address. rewrite Bound, SP, Map. reflexivity. }
    unfold ins0 in Go. rewrite Go. exists l. split; [apply rt_refl|]. apply Next; [eapply reach_step; [eassumption|eassumption|exact HereRoute|eassumption]|now apply saved_address].
Qed.
Theorem named_getter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep l pc u n b inner resume :
  let lo := layout_of md in let code := output_lines os in let cut := cuts os md in let s := call_machine inner in
  let run := run_by mode BufferEntry.owned result ge lo cut rep c in
  local_exit result -> BufferedBase.root c inner -> line_at a (caller_pc s) = Some resume ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  honest w rt -> function_lower w n = Some b -> function_ok md n = true -> represents_memory w u (lc_mem l) ->
  reaches mode c pc u -> nth_error code pc = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  (S pc < List.length code)%nat -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  accessible S64 (stack u-8) u = true ->
  (forall state, stays mode (ins0 "call" [plt (getter_symbol (name_text n))]) state) ->
  (forall t, reaches mode c (S pc) t -> mapped t = mapped u ->
    (forall x, x < stack u-8 \/ stack u <= x -> bytes t x = bytes u x) -> kept_regs u t caller_saved ->
    get_reg S64 RAX t = b -> get_reg S64 RDX t = b -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros lo code cut s run Exit Root Return Built Unique H Pin Test Hist Reach Here Bound Range Floor Map Getter Next.
  destruct (function_position _ _ _ Built Unique (local_definition _ _ Test)) as (dst & Label & Lines & Interior).
  destruct (linked_functions _ _ H n b Pin) as [Symbol Header].
  assert (Small : wrap S64 b = b) by (apply wrap_small; change (0 <= b < 2^64); pose proof (proj1 (Header _ _ Hist)); lia).
  eapply (getter_call_by a c ge lo mode cut rep result l pc _ dst u _ (Getter u) (or_intror eq_refl) Here Label Bound Reach ltac:(pose proof (proj1 Root); unfold s in *; lia) ltac:(pose proof (proj1 (proj2 (proj2 (proj2 Root)))); unfold s in *; lia) Map).
  set (v := push_address u (address_of a (S pc))). intros Arrive Word. fold cut in Interior. rewrite Interior by lia.
  set (y := set_reg S64 RDX b (set_reg S64 RAX b v)).
  set (t := set_reg S64 RSP (stack v+8) y).
  set (post := fun d next z => d = Some (Resume (S pc)) /\ next = l /\ z = t).
  assert (SP : stack v = stack u-8) by (apply pushed_stack; lia).
  assert (Steps : fragment_with BufferEntry.owned result a c ge lo post (getter_lines n) dst l v).
  { refine (BufferedSegment.adapter_fragment Exit c inner a ge lo post _ _ _ _ resume Root Return _). eapply local_pair; [exact Symbol|exact Small|].
    eapply return_inside with (entry:=v) (resume:=S pc) (next:=l);
      [change (line_at a (caller_pc v) = Some (S pc)); rewrite Word; exact (Amd64File.returns_to _ _ a _ _ _ Here Bound)| |reflexivity|fold s; lia|apply rt_refl|now repeat split].
    change (accessible S64 (stack v) v = true). rewrite SP. exact Map. }
  assert (Stay : stays_on mode (getter_lines n)) by (apply ImageLibraryLines.plain; reflexivity).
  refine (RootSegment.placed_local mode c ge lo cut rep _ (dst+3)%nat l _ (getter_lines n) dst l v
    Stay (rt_refl _ _ _) Lines eq_refl ltac:(intros; apply Interior; lia) (follows_by a ge lo c (result:=result) mode post _ _ _ _ _ Stay Lines eq_refl Arrive Steps)).
  intros d next z j _ [[-> [-> ->]] Reached] Eq. change (j = S pc) in Eq. subst j.
  apply Next; [now apply Reached|reflexivity| | | |].
  - intros x Away. change (write_at S64 (bytes u) (wrap S64 (stack u-8)) (address_of a (S pc)) x = bytes u x).
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia). apply write_bytes_outside; cbn; lia.
  - intros r Safe. unfold t. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality. destruct Dec as [->|Ne].
    + rewrite get_set_reg_same by reflexivity. rewrite SP,Z.sub_add. apply wrap_small,get_reg_range.
    + unfold y,v,push_address. rewrite !get_set_reg_other by (intro E; subst r; simpl in Safe; tauto). reflexivity.
  - unfold t,y. rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. exact Small.
  - unfold t,y. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. exact Small.
Qed.

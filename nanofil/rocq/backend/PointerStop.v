(** The adapter compares the supplied byte count with the space its
    parameters need. If the packet is short, the branch leads to the
    reporter before the adapter reads any arguments. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Machine Amd64Memory Amd64Step Amd64Asm
 Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Amd64AuditEffect Amd64AuditDecodeProof
 Amd64LoopGuard Gimso SelectRep SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews
 SelectGenericEntry SelectStubFrame SelectRoutes PointerPath.
From Backend Require Refusal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable rel : id -> string -> option Z.
Variable j : id.
Variable c : function_call.
Let B := files j.
Let s := call_machine c.
Let safe := path files locate rel j c.
Lemma access pc u op suf args e : nth_error (code B) pc = Some (Ins op suf args) ->
  file_decode (code B) (Ins op suf args) = Some e ->
  (forall p n r, file_attempted (addr B) e u p n r -> r = Write /\ limit s - stack_slack <= p /\ p+n <= stack s) ->
  Refusal.stack_writes files j c pc u.
Proof.
  intros At Dec OK a (o & t & xs & effect & E & D & Touch).
  injection (eq_trans (eq_sym At) E) as <- <- <-. injection (eq_trans (eq_sym Dec) D) as <-. now apply OK.
Qed.
Lemma write u : 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  forall p n r, push_access u = Some (p,n,r) -> r = Write /\ limit s - stack_slack <= p /\ p+n <= stack s.
Proof.
  intros Range Floor p n r Touch. change (Some (wrap S64 (stack u-8),8,Write) = Some (p,n,r)) in Touch.
  rewrite wrap_small in Touch by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
  injection Touch as <- <- <-. auto with zarith.
Qed.
Lemma basic pc u op suf args e : nth_error (code B) pc = Some (Ins op suf args) ->
  file_decode (code B) (Ins op suf args) = Some (Basic e) ->
  (foreign files locate rel j (Ins op suf args) u = None /\ routed_line files locate rel j (Ins op suf args) = Ins op suf args) -> attempted (Basic e) u = None ->
  (forall h, exists q v, file_step (addr B) h pc (Ins op suf args) u = Some (Go q,v) /\ safe q v) -> safe pc u.
Proof.
  intros At Dec NoneHere Touch Next. eapply silent; [exact At|exact Dec| |].
  - eapply access; [exact At|exact Dec|]. intros p n r H. rewrite file_attempted_basic,Touch in H. discriminate.
  - intro h. destruct (Next h) as (q & v & Step & OK). exists q,v. split; [|exact OK].
    unfold FunctionImage.step. rewrite (proj1 NoneHere),(proj2 NoneHere). cbn zeta. fold B. now rewrite Step.
Qed.
Lemma tail pc u fail need : placed_at (code B) pc (tl (short_args fail need)) ->
  0 <= need < 2147483648 -> 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 ->
  label_pc (code B) "filc_cc_args_check_failure" = None ->
  (forall r v, nth_error (code B) r = Some Refusal.reporter -> foreign files locate rel j Refusal.reporter v = None) -> safe pc u.
Proof.
  intros Lines Small Range Floor External Stay.
  cbn [short_args tl] in Lines. destruct (placed_cons _ _ _ _ Lines) as [Mov Lines1].
  destruct (placed_cons _ _ _ _ Lines1) as [Imm Lines2]. destruct (placed_cons _ _ _ _ Lines2) as [Zero Lines3].
  destruct (placed_cons _ _ _ _ Lines3) as [Call _].
  set (t := set_reg S64 RDI (get_reg S64 RDX u) u).
  set (v := set_reg S32 RSI (wrap S32 need) t).
  assert (Fits : immediate_fits S32 need = true).
  { unfold immediate_fits. apply Bool.andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; cbn; lia. }
  eapply basic; [exact Mov|reflexivity|split;reflexivity|reflexivity|]. intro h. exists (S pc),t. split; [reflexivity|].
  assert (Dec : audit_decode (ins "mov" "l" [imm need;reg "esi"]) = Some (Ordinary (IMov S32 (SImm need) RSI))).
  { lazy -[immediate_fits]. now rewrite Fits. }
  unfold ins in Dec. eapply basic with (e:=Ordinary (IMov S32 (SImm need) RSI)); [exact Imm| | |reflexivity|].
  - unfold file_decode. cbn [local_call helper_form extra_decode ins]. now rewrite Dec.
  - unfold foreign,destination. fold B. unfold file_decode. cbn [helper_form local_call extra_decode ins]. rewrite Dec. now split.
  - intro h1. exists (S (S pc)),v. split.
    { unfold file_step. cbn [ins local_call extra_decode helper_form is_ret]. rewrite (audit_decode_sound _ _ _ _ _ Dec). reflexivity. }
    eapply basic; [exact Zero|reflexivity|split;reflexivity|reflexivity|]. intro h2.
    eexists _,_. split; [reflexivity|]. apply stop; [exact Call| |eapply Stay;exact Call| |exact External].
    + assert (D : file_decode (code B) Refusal.reporter = Some (Extra (Report (Semantics.Trap ArgumentSize)))).
      { unfold Refusal.reporter,file_decode. cbn [local_call helper_form ins0 plt]. now rewrite External. }
      eapply access; [exact Call|exact D|]. apply write; assumption.
    + unfold routed_line,outside_call,Refusal.reporter. cbn [helper_form ins0 plt]. fold B. now rewrite External.
Qed.
Theorem short pc u name need ws res :
  placed_at (code B) pc (tl (tl (generic_entry name need ws res))) -> Amd64Labels.unique_labels (code B) = true ->
  0 <= need < 2147483648 -> get_reg S64 RDX u < need -> 16 <= stack u <= stack s ->
  limit s - stack_slack <= stack u - 16 -> accessible S64 (stack u-8) u = true ->
  label_pc (code B) "filc_cc_args_check_failure" = None ->
  (forall r v, nth_error (code B) r = Some Refusal.reporter -> foreign files locate rel j Refusal.reporter v = None) -> safe pc u.
Proof.
  intros Lines Unique Small Few Range Floor Map External Stay.
  set (fail := (name ++ ".short")%string).
  assert (Split : exists mid, tl (tl (generic_entry name need ws res)) = (SelectGenericEntry.start fail need ++ mid) ++ short_args fail need).
  { unfold generic_entry. cbn zeta. destruct (typed_locations _ _) as [[ls ns] nx].
    rewrite !app_assoc. cbn [tl app SelectGenericEntry.start]. unfold fail. repeat rewrite app_comm_cons. eexists; reflexivity. }
  destruct Split as [mid Split]. rewrite Split in Lines. destruct (placed_split _ _ _ _ Lines) as [Head Report].
  destruct (placed_cons _ _ _ _ Report) as [Mark End]. pose proof (local_target _ _ _ Unique Mark) as Label.
  cbn [SelectGenericEntry.start app] in Head. destruct (placed_cons _ _ _ _ Head) as [Push T].
  destruct (placed_cons _ _ _ _ T) as [Cmp T1]. destruct (placed_cons _ _ _ _ T1) as [Branch _].
  assert (D : file_decode (code B) (ins "push" "q" [reg "rbx"]) = Some (Extra (PushReg RBX))) by reflexivity.
  eapply silent; [exact Push|exact D|eapply access; [exact Push|exact D|apply write;lia]|].
  intro h. exists (S pc),(saved u). split.
  { unfold FunctionImage.step. change (foreign _ _ _ _ _ _) with (@None (id * nat)). cbn zeta. fold B.
    change (routed_line _ _ _ _ _) with (ins "push" "q" [reg "rbx"]). rewrite (extra_decoded _ _ _ _ _ _ D).
    cbn [extra_step]. fold (stack u). rewrite wrap_small by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
    now rewrite Map. }
  assert (Fits : fits_signed S32 need = true) by (apply fits_signed_iff; change (-2147483648 <= need < 2147483648);lia).
  assert (Dec : audit_decode (ins "cmp" "q" [imm need;reg "rdx"]) = Some (Ordinary (IBinary BCmp S64 (SImm need) RDX))).
  { lazy -[fits_signed]. now rewrite Fits. }
  unfold ins in Dec. eapply basic with (e:=Ordinary (IBinary BCmp S64 (SImm need) RDX)); [exact Cmp| | |reflexivity|].
  - unfold file_decode. cbn [local_call helper_form extra_decode ins]. now rewrite Dec.
  - unfold foreign,destination. fold B. unfold file_decode. cbn [helper_form local_call extra_decode ins]. rewrite Dec. now split.
  - intro h1. exists (S (S pc)),(compared u need h1). split.
    { unfold file_step. cbn [ins local_call extra_decode helper_form is_ret]. rewrite (audit_decode_sound _ _ _ _ _ Dec).
      cbn [audit_step Amd64Step.step source_value]. now rewrite (wrap_small S64 need ltac:(change (0 <= need < 2^64); lia)). }
    eapply basic; [exact Branch|reflexivity|split;reflexivity|reflexivity|]. intro h2.
    set (dst := S (pc + List.length (SelectGenericEntry.start fail need ++ mid))%nat). fold dst in End,Label.
    exists dst,(compared u need h1). split.
    + change (option_map (fun z => (Go z,compared u need h1)) (resume_pc (code B) (S (S (S pc))) (if get_reg S64 RDX u <? need then Some fail else None)) = Some (Go dst,compared u need h1)). unfold resume_pc.
      rewrite (proj2 (Z.ltb_lt _ _) Few),Label. reflexivity.
    + assert (SP : stack (compared u need h1) = stack u - 8).
      { change (wrap S64 (wrap S64 (stack u - 8)) = stack u - 8). rewrite wrap_wrap.
        apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
      eapply (tail _ _ fail need); [exact End|exact Small|lia|lia|exact External|exact Stay].
Qed.
End Image.

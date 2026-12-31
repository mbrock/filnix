(** When a [[check]] fails inside an adapter, the reporter must show
    which access trapped. The private body borrows the public stack
    but has no incoming stack arguments of its own. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks Located SelectRep SelectFile Gimso EmitInst
  SelectRetained SelectScalar SelectFootprint SelectFragment Emit Amd64Compiled Amd64StaticUsesLines Amd64Survives
  Amd64Labels Amd64AuditCompiler Amd64EmitListing SelectLayout SelectDriver SelectWindows SelectExternal
  SelectPanic SelectReturn.
From Backend Require SelectHomes SelectRuntime SelectInv.
From Backend Require Import SelectRouting SelectReport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The call pushes one word inside the reserved stack margin. *)
Lemma push c m v : (0 <= limit (call_machine c) - stack_slack)%Z ->
  (limit (call_machine c) <= stack v <= stack (call_machine c))%Z ->
  FileCall.owned c m v (wrap S64 (stack v - 8)) 8 Write.
Proof.
  intros Low Range. left. unfold stack_slack in *.
  pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound.
  rewrite wrap_small by lia. lia.
Qed.

Lemma report_run {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc l u origin address :
  (0 <= limit (call_machine c) - stack_slack)%Z -> (limit (call_machine c) <= stack u <= stack (call_machine c))%Z ->
  label_pc code "filc_optimized_access_check_fail" = None ->
  symbol_address rt origin = Some address ->
  (forall t, bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RDI t = get_reg S64 RAX u -> get_reg S64 RSI t = get_reg S64 RCX u ->
    finished result ge lo c l (Procedure AccessFailure) t) ->
  fragment result a c ge lo (fun _ _ _ => False) (report_lines origin) pc l u.
Proof.
  intros Ready Bounds External Link End. unfold report_lines. cbn [fragment_with].
  split; [eexists; split; [reflexivity|intros; discriminate]|].
  intro h. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [eexists; split; [reflexivity|intros; discriminate]|].
  intro h'. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [eexists; split; [reflexivity|intros; discriminate]|].
  intro h''. assert (Lea : forall t j, file_step a h'' j (ins "lea" "q" [rip origin; reg "rdx"]) t =
      Some (Go (S j),set_reg S64 RDX address t)).
  { intros t j. lazy -[symbol_address set_reg]. now rewrite Link. }
  rewrite Lea. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split.
  - exists (Basic Fail). split; [unfold file_decode; cbn [local_call helper_form ins0 plt]; now rewrite External|].
    intros p n r Touch. injection Touch as <- <- <-. left. now apply push.
  - intro h3. unfold file_step. cbn [local_call helper_form ins0 plt]. rewrite External.
    apply End; try reflexivity; rewrite ?get_set_reg_other, get_set_reg_same, wrap_small
      by (try discriminate; apply get_reg_range); reflexivity.
Qed.

Definition accepts (result : FileCall.exit_contract) := forall c v o m,
  SelectRep.result AccessFailure v o m -> result c AccessFailure v o m.

Theorem failure_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge lo rep
    w c l last v u K ro arrays cap n r al why entry :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> link_ok (context x) = true ->
  let k := mkKind n (rights_write r) al in In k (access_check_kinds (pl_blocks (lowered x))) ->
  preservation w md c /\ (0 <= limit (call_machine c) - stack_slack)%Z -> within c entry -> tls entry = tls (call_machine c) ->
  frame (context x) entry u -> exit_area (context x) entry u ->
  retained_on w md c l v K ro arrays -> mapped u = mapped v -> bytes u = bytes v ->
  SelectRuntime.home_lower w K (lc_mem l) ro v (get_reg S64 RCX u) cap ->
  supported_check n al ->
  access_res (lc_mem l) (get_reg S64 RAX u) cap n r al = Some (RTrap why) ->
  lreachable ge lo l last -> lc_mem last = lc_mem l -> lfinal ge lo last (Semantics.Trap why) ->
  exists pc, label_pc (output_lines os) (check_fail_label (rc_cx (context x)) k) = Some pc /\
    run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) rep c (cuts os md pc) l pc u.
Proof.
  intros Built Unique X Link k Kind [Ready Low] Bounds TLS Frame Area H Map Same Root Check Fail Path Mem Final.
  destruct (report_position os md x Built X k Unique Kind) as (pc & d & Target & Label & Here & No).
  destruct (item_facts _ _ X) as (At & Plain & Plan & Ctx & _). apply nth_error_In in At.
  assert (Origin : exists p, symbol_address rt (origin_label (cx_name (rc_cx (context x))) "c") = Some p).
  { apply (SelectHomes.linked_tail _ _ _ a _ _ _ Built At Plain Plan Ctx).
    unfold allocated_tail,origins. cbn zeta. rewrite !symbolic_labels_app.
    do 7 (apply in_or_app; right). apply in_or_app. left. apply in_or_app. right.
    apply in_or_app. left. right. now left. }
  destruct Origin as [p Origin].
  set (lines := rpanic_link (context x) ++ report_lines (check_origin_label (cx_name (rc_cx (context x))) k)) in *.
  assert (Len : 0 < List.length lines) by (unfold lines; rewrite length_app; cbn [report_lines List.length]; lia).
  exists pc. split; [exact Target|]. rewrite (No pc ltac:(lia)).
  replace false with (match lines with [] => cuts os md pc | _ => false end) by (destruct lines; [inversion Len|reflexivity]).
  pose proof (linked _ _ a _ _ Label) as Addr.
  refine (SelectInv.segment_local mode c ge lo (cuts os md) rep
    (fun _ _ _ => False) _ l _ _ _ _ _ _ (rt_refl _ _ _) Here eq_refl _ _).
  - intros until j. contradiction.
  - intros line Member y. apply in_app_iff in Member as [Prefix|Report].
    + unfold rpanic_link,slot_load,with_slot in Prefix. destruct (rc_framed _); [contradiction|].
      destruct (slot _ _); repeat (destruct Prefix as [<-|Prefix]; [apply ordinary_here; discriminate|]); contradiction.
    + destruct Report as [<-|[<-|[<-|[<-|[]]]]]; try (apply ordinary_here; discriminate).
      eapply runtime_here; [|now apply (runtime_external md _ _ Built)|reflexivity].
      apply (Here (List.length (rpanic_link (context x)) + 3)).
      unfold lines. rewrite nth_error_app2 by lia. now rewrite Nat.add_comm,Nat.add_sub.
  - intros j Range. apply No. lia.
  - eapply link_run; [exact Link|exact Frame|exact Area|exact Bounds|exact TLS|exact Origin|].
    intros j z SP A0 B0 Mapping Private.
    eapply report_run; [exact Low| |now apply (runtime_external md _ _ Built)|exact Addr|].
    { rewrite SP. exact (frame_stack _ _ _ _ Bounds Frame Area). }
    intros t Bytes M A B.
    assert (Change : private_change (call_machine c) v z).
    { intros y Out. destruct (Private y Out). split; congruence. }
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Ready H (eq_trans Mapping Map) Change) as Heap.
    assert (Meta : SelectRuntime.metadata_kept w v z).
    { exact (SelectRetained.private_metadata_by _ _ _ _ _ Ready Change). }
    pose proof (home_change w K K _ _ ro ro _ _ _ _ Root eq_refl ltac:(auto) ltac:(auto) ltac:(auto) Meta) as Kept.
    exists last,(Semantics.Trap why). split; [exact Path|]. split; [exact Final|]. split; [exact I|].
    rewrite Mem. apply Failure. exists K,ro,arrays. split.
    + apply (objects_at _ _ _ _ _ _ _ _ Heap t M). intros y _. now rewrite Bytes,M.
    + exists cap,n,r,al. rewrite A,B,A0,B0. split; [|auto].
      eapply SelectStoreHeap.lower_same; [reflexivity|exact M|now rewrite Bytes|exact (proj1 (home_evidence _ _ _ _ _ _ _ Kept))].
Qed.

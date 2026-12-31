(** When a [[check]] fails, the machine branches to a shared block.
    That block passes the address, lower and source location to the
    reporter. The reporter must stop with the trap the IR predicted. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks Located SelectRep SelectFile Gimso EmitInst
  SelectRetained SelectScalar SelectFootprint SelectFragment Emit Amd64Compiled Amd64StaticUsesLines Amd64Survives
  Amd64Labels Amd64AuditCompiler Amd64EmitListing SelectLayout SelectDriver SelectWindows SelectExternal
  SelectPanic SelectReturn.
From Backend Require SelectHomes SelectRuntime SelectInv.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition report_lines origin :=
  [ins "mov" "q" [reg "rax"; reg "rdi"];
   ins "mov" "q" [reg "rcx"; reg "rsi"];
   ins "lea" "q" [rip origin; reg "rdx"];
   ins0 "call" [plt "filc_optimized_access_check_fail"]].

(** A leaf function links its [[frame]] only on failure. The reporter
    stops before the processor reaches the invalid opcode. *)
Lemma failure_block rc k :
  rcheck_fail_block rc k = label (check_fail_label (rc_cx rc) k) ::
    rpanic_link rc ++ report_lines (check_origin_label (cx_name (rc_cx rc)) k) ++ [ins0 "ud2" []].
Proof. reflexivity. Qed.

Lemma report_run {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc l u origin address md :
  FileCall.admitted md c -> (limit (call_machine c) <= stack u <= stack (call_machine c))%Z ->
  label_pc code "filc_optimized_access_check_fail" = None ->
  symbol_address rt origin = Some address ->
  (forall t, bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RDI t = get_reg S64 RAX u -> get_reg S64 RSI t = get_reg S64 RCX u ->
    finished result ge lo c l (Procedure AccessFailure) t) ->
  fragment result a c ge lo (fun _ _ _ => False) (report_lines origin) pc l u.
Proof.
  intros [table Ready] Bounds External Link End. unfold report_lines. cbn [fragment_with].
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
    intros p n r Touch. injection Touch as <- <- <-. left. eapply return_slot; [exact Ready|].
    change (limit (call_machine c) - 1072 <= stack u <= stack (call_machine c))%Z. lia.
  - intro h3. unfold file_step. cbn [local_call helper_form ins0 plt]. rewrite External.
    apply End; try reflexivity; rewrite ?get_set_reg_other, get_set_reg_same, wrap_small
      by (try discriminate; apply get_reg_range); reflexivity.
Qed.

(** The reporter sits after the last block and before the next
    function. No instruction or return point starts inside this gap. *)
Section Tail.
Context (os : list (list (list line))) (md : Syntax.module) (x : plan_item).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Member : In x (items md).
Let i := index x.
Let prefix := head os i (fn x) (lowered x) (context x) ++
  reblocks_lines_acc (context x) (allocated_blocks (lowered x)) [].
Let tail := allocated_tail (fn x) (lowered x) (context x).

Lemma tail_listing : (exists post, output_lines os = prefix ++ tail ++ post) /\
  file_offset os (S i) = List.length prefix + List.length tail.
Proof.
  destruct (item_facts _ _ Member) as (At & Plain & Plan & Ctx & _).
  destruct (function_piece _ _ _ _ Built At Plain) as (p & ls & P & Emit & Piece).
  rewrite Plan in P. injection P as <-. rewrite allocation_listing,Ctx in Emit. injection Emit as <-.
  destruct (nth_error_split _ _ Piece) as (pre & post & E & Len).
  unfold file_offset,prefix,head,tail,i,output_lines. rewrite E, <- Len, !firstn_app,
    firstn_all, (firstn_all2 (n:=S (List.length pre)) pre) by lia. rewrite Nat.sub_diag, Nat.sub_succ_l by lia.
  rewrite Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, !concat_app. cbn [List.concat app].
  unfold allocated_listing. split; [exists (output_lines post); now rewrite <- !app_assoc|].
  rewrite !app_nil_r.
  rewrite !length_app. lia.
Qed.

Lemma tail_interior pc : List.length prefix < pc < List.length prefix + List.length tail ->
  cuts os md pc = false.
Proof.
  intros Range. destruct (cuts os md pc) eqn:Cut; [|reflexivity].
  apply existsb_exists in Cut as (y & Y & Here). apply existsb_exists in Here as (j & Pt & Eq).
  apply Nat.eqb_eq in Eq. subst j. apply item_origin in Y as (k & f & p & r & At & Plain & Plan & Ctx & Y).
  assert (Inside : start os y <= pc <= finish os y).
  { destruct Pt as [<-|Resume]; [unfold finish; lia|pose proof (resume_bound os md _ _ Resume); lia]. }
  destruct (file_bound os _ _ _ _ _ _ Built At Plain Plan Ctx Y) as [Low High].
  destruct (Nat.lt_trichotomy i k) as [Lt|[Eq|Gt]].
  - pose proof (file_mono os (S i) k Lt). pose proof (proj2 tail_listing). lia.
  - subst k. destruct (item_facts _ _ Member) as (F & _ & P & R & _).
    unfold i in *. rewrite F in At. injection At as <-. rewrite P in Plan. injection Plan as <-.
    rewrite R in Ctx. injection Ctx as <-. pose proof (proj1 (function_partition os _ _ _ _) _ Y).
    unfold prefix,i in Range. rewrite length_app in Range. lia.
  - pose proof (file_mono os (S k) i Gt). unfold prefix,head in Range. rewrite !length_app in Range.
    unfold file_offset in *. lia.
Qed.

(** The same check kind selects the branch target and the descriptor
    whose address the reporter receives. Both labels belong to the
    function's own suffix, even if a different function checks the same size. *)
Lemma report_position k : unique_labels (output_lines os) = true ->
  In k (access_check_kinds (pl_blocks (lowered x))) ->
  let cx := rc_cx (context x) in let origin := check_origin_label (cx_name cx) k in
  let text := rpanic_link (context x) ++ report_lines origin in
  exists pc descriptor, label_pc (output_lines os) (check_fail_label cx k) = Some pc /\
    label_pc (output_lines os) origin = Some descriptor /\
    placed_at (output_lines os) pc text /\
    (forall j, pc <= j < pc + List.length text -> cuts os md j = false).
Proof.
  intros Unique Kind cx origin text.
  destruct (proj1 tail_listing) as [post File]. apply in_split in Kind as (before & after & Kinds).
  assert (Split : exists pre mid rest, tail = pre ++ label (check_fail_label cx k) ::
    text ++ mid ++ label origin :: rest).
  { unfold tail, allocated_tail, origins. cbn zeta. rewrite Kinds, !flat_map_app.
    cbn [flat_map]. rewrite failure_block.
    rewrite <- !app_assoc.
    match goal with |- exists _ _ _, (?a ++ ?b ++ ?d ++ _) = _ => exists (a ++ b ++ d) end.
    lazymatch goal with |- context [flat_map (rcheck_fail_block _) after ++ ?rest] =>
      set (suffix := flat_map (rcheck_fail_block (context x)) after ++ rest) end.
    assert (Here : In (label origin) suffix).
    { unfold suffix. repeat (apply in_or_app; first [left; right; left; reflexivity | right]). }
    apply in_split in Here as (mid & rest & E). exists (ins0 "ud2" [] :: mid),rest.
    unfold text. rewrite E, <- !app_assoc. cbn [app]. now rewrite <- !app_assoc. }
  destruct Split as (pre & mid & rest & Split).
  set (start := prefix ++ pre).
  set (descriptor := start ++ label (check_fail_label cx k) :: text ++ mid).
  exists (S (List.length start)),(S (List.length descriptor)).
  rewrite Split in File. rewrite <- !app_assoc in File. rewrite (app_assoc prefix pre) in File. fold start in File.
  cbn [app] in File. rewrite <- !app_assoc in File.
  split; [eapply label_pc_at; [exact Unique|exact File]|].
  split.
  - apply (label_pc_at _ descriptor _ (rest ++ post) Unique). unfold descriptor.
    rewrite File, <- !app_assoc. cbn [app]. now rewrite <- !app_assoc.
  - split.
    + rewrite File. replace (S (List.length start)) with (List.length (start ++ [label (check_fail_label cx k)]))
        by (rewrite length_app; cbn; lia).
      pose proof (placed_in_piece (start ++ [label (check_fail_label cx k)]) text (mid ++ label origin :: rest ++ post)) as Here.
      rewrite <- app_assoc in Here. exact Here.
    + intros j Range. apply tail_interior. rewrite Split. unfold start in Range.
      rewrite !length_app in Range |- *. cbn [List.length] in Range |- *. rewrite !length_app. lia.
Qed.
End Tail.

(** The failure branch stays inside the current segment until the
    reporter stops. The IR may have stepped past a [[flight]] to reach
    the failing check, but the check itself must produce this trap. *)
Theorem failure_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge lo rep
    w c l last v u K ro arrays cap n r al why entry :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> link_ok (context x) = true ->
  let k := mkKind n (rights_write r) al in In k (access_check_kinds (pl_blocks (lowered x))) ->
  SelectRuntime.ready w md c -> within c entry -> tls entry = tls (call_machine c) ->
  frame (context x) entry u -> exit_area (context x) entry u ->
  retained_on w md c l v K ro arrays -> mapped u = mapped v -> bytes u = bytes v ->
  SelectRuntime.home_lower w K (lc_mem l) ro v (get_reg S64 RCX u) cap ->
  supported_check n al ->
  (access_res (lc_mem l) (get_reg S64 RAX u) cap n r al = Some (RTrap why) \/
   returned_data (lc_mem l) (WPtr (mkPtr (get_reg S64 RAX u) cap)) = Some (inr why)) ->
  lreachable ge lo l last -> lc_mem last = lc_mem l -> lfinal ge lo last (Semantics.Trap why) ->
  exists pc, label_pc (output_lines os) (check_fail_label (rc_cx (context x)) k) = Some pc /\
    run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) rep c (cuts os md pc) l pc u.
Proof.
  intros Built Unique X Link k Kind Ready Bounds TLS Frame Area H Map Same Root Check Fail Path Mem Final.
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
    eapply report_run; [exact (SelectRuntime.ready_file _ _ _ Ready)| |now apply (runtime_external md _ _ Built)|exact Addr|].
    { rewrite SP. exact (frame_stack _ _ _ _ Bounds Frame Area). }
    intros t Bytes M A B.
    assert (Change : private_change (call_machine c) v z).
    { intros y Out. destruct (Private y Out). split; congruence. }
    pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready H (eq_trans Mapping Map) Change) as Heap.
    assert (Meta : SelectRuntime.metadata_kept w v z).
    { exact (SelectRetained.private_metadata _ _ _ _ _ Ready Change). }
    pose proof (home_change w K K _ _ ro ro _ _ _ _ Root eq_refl ltac:(auto) ltac:(auto) ltac:(auto) Meta) as Kept.
    exists last,(Semantics.Trap why). split; [exact Path|]. split; [exact Final|]. split; [exact I|].
    rewrite Mem. apply Failure. eapply (reported_failure (functions:=SelectRuntime.function_lower w)); [exact Heap|exact (proj1 (home_evidence _ _ _ _ _ _ _ Kept))|exact Check|exact Fail|exact M|exact Bytes|congruence|congruence].
Qed.

(** For one file every step follows the file schedule. *)
Definition failure_segment {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) os md x {rt} (a : addresses rt (output_lines os)) hs :=
  @failure_segment_by OutsideStep result Failure os md x rt a (FileRun a hs).

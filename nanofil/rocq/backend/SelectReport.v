(** When a [[check]] fails, the machine branches to a shared block.
    That block passes the address, lower and source location to the
    reporter. The reporter must stop with the trap the IR predicted. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks Located SelectRep SelectFile Gimso EmitInst
  SelectRetained SelectScalar SelectFootprint SelectFragment Emit Amd64Compiled Amd64StaticUsesLines Amd64Survives
  Amd64Labels Amd64AuditCompiler Amd64EmitListing SelectLayout SelectDriver SelectWindows SelectExternal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition report_lines origin :=
  [ins "mov" "q" [reg "rax"; reg "rdi"];
   ins "mov" "q" [reg "rcx"; reg "rsi"];
   ins "lea" "q" [rip origin; reg "rdx"];
   ins0 "call" [plt "filc_optimized_access_check_fail"]].

(** A framed function has already linked the frame. The reporter
    stops before the processor reaches the invalid opcode. *)
Lemma framed_report rc k : rc_framed rc = true ->
  rcheck_fail_block rc k = label (check_fail_label (rc_cx rc) k) ::
    report_lines (check_origin_label (cx_name (rc_cx rc)) k) ++ [ins0 "ud2" []].
Proof. intro Frame. unfold rcheck_fail_block, rpanic_link. now rewrite Frame. Qed.

Lemma report_run {functions : FileCall.table} {rt code} (a : addresses rt code) c ge lo pc l u origin address md :
  FileCall.ready md c -> (limit (call_machine c) <= stack u <= stack (call_machine c))%Z ->
  label_pc code "filc_optimized_access_check_fail" = None ->
  symbol_address rt origin = Some address ->
  (forall t, bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RDI t = get_reg S64 RAX u -> get_reg S64 RSI t = get_reg S64 RCX u ->
    finished (FileCall.result functions) ge lo c l (Procedure AccessFailure) t) ->
  fragment (FileCall.result functions) a c ge lo (fun _ _ _ => False) (report_lines origin) pc l u.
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
    change (limit (call_machine c) - 16 <= stack u <= stack (call_machine c))%Z. lia.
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
  rc_framed (context x) = true -> In k (access_check_kinds (pl_blocks (lowered x))) ->
  let cx := rc_cx (context x) in let origin := check_origin_label (cx_name cx) k in
  exists pc descriptor, label_pc (output_lines os) (check_fail_label cx k) = Some pc /\
    label_pc (output_lines os) origin = Some descriptor /\
    placed_at (output_lines os) pc (report_lines origin) /\
    (forall j, pc <= j < pc + List.length (report_lines origin) -> cuts os md j = false).
Proof.
  intros Unique Frame Kind cx origin.
  destruct (proj1 tail_listing) as [post File]. apply in_split in Kind as (before & after & Kinds).
  assert (Split : exists pre mid rest, tail = pre ++ label (check_fail_label cx k) ::
    report_lines origin ++ mid ++ label origin :: rest).
  { unfold tail, allocated_tail, origins. cbn zeta. rewrite Kinds, !flat_map_app.
    cbn [flat_map]. rewrite framed_report by exact Frame.
    rewrite <- !app_assoc.
    match goal with |- exists _ _ _, (?a ++ ?b ++ ?d ++ _) = _ => exists (a ++ b ++ d) end.
    lazymatch goal with |- context [flat_map (rcheck_fail_block _) after ++ ?rest] =>
      set (suffix := flat_map (rcheck_fail_block (context x)) after ++ rest) end.
    assert (Here : In (label origin) suffix).
    { unfold suffix. repeat (apply in_or_app; first [left; right; left; reflexivity | right]). }
    apply in_split in Here as (mid & rest & E). exists (ins0 "ud2" [] :: mid),rest.
    rewrite E, <- !app_assoc. reflexivity. }
  destruct Split as (pre & mid & rest & Split).
  set (start := prefix ++ pre). set (text := report_lines origin).
  set (descriptor := start ++ label (check_fail_label cx k) :: text ++ mid).
  exists (S (List.length start)),(S (List.length descriptor)).
  rewrite Split in File. rewrite <- !app_assoc in File. rewrite (app_assoc prefix pre) in File. fold start in File.
  cbn [app] in File. rewrite <- !app_assoc in File.
  split; [eapply label_pc_at; [exact Unique|exact File]|].
  split.
  - apply (label_pc_at _ descriptor _ (rest ++ post) Unique). unfold descriptor,text.
    rewrite File, <- !app_assoc. cbn [app]. now rewrite <- !app_assoc.
  - split.
    + rewrite File. replace (S (List.length start)) with (List.length (start ++ [label (check_fail_label cx k)]))
        by (rewrite length_app; cbn; lia).
      pose proof (placed_in_piece (start ++ [label (check_fail_label cx k)]) text (mid ++ label origin :: rest ++ post)) as Here.
      rewrite <- app_assoc in Here. exact Here.
    + intros j Range. apply tail_interior. rewrite Split. unfold start in Range.
      unfold text in Range. rewrite !length_app in Range |- *. cbn [List.length report_lines app] in Range |- *. lia.
Qed.
End Tail.

(** The failure branch stays inside the current segment until the
    reporter stops. The IR may have stepped past a [[flight]] to reach
    the failing check, but the check itself must produce this trap. *)
Theorem failure_segment {functions : FileCall.table} os md x {rt} (a : addresses rt (output_lines os)) hs ge lo rep
    w c l last v u K ro arrays cap n r al why :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> rc_framed (context x) = true ->
  let k := mkKind n (rights_write r) al in In k (access_check_kinds (pl_blocks (lowered x))) ->
  FileCall.ready md c -> (limit (call_machine c) <= stack u <= stack (call_machine c))%Z ->
  retained_on w md c l v K ro arrays -> mapped u = mapped v -> bytes u = bytes v ->
  lower_on K (lc_mem l) ro v (get_reg S64 RCX u) cap ->
  supported_check n al -> access_res (lc_mem l) (get_reg S64 RAX u) cap n r al = Some (RTrap why) ->
  lreachable ge lo l last -> lc_mem last = lc_mem l -> lfinal ge lo last (Semantics.Trap why) ->
  exists pc, label_pc (output_lines os) (check_fail_label (rc_cx (context x)) k) = Some pc /\
    segment FileCall.owned (FileCall.result functions) a hs ge lo (cuts os md) rep c (cuts os md pc) l pc u.
Proof.
  intros Built Unique X Frame k Kind Ready Range H Map Same Root Check Fail Path Mem Final.
  destruct (report_position os md x Built X k Unique Frame Kind) as (pc & d & Target & Label & Here & No).
  exists pc. split; [exact Target|]. rewrite (No pc ltac:(cbn [report_lines List.length]; lia)).
  pose proof (linked _ _ a _ _ Label) as Addr.
  refine (placed_segment FileCall.owned (FileCall.result functions) a hs c ge lo (cuts os md) rep
    (fun _ _ _ => False) _ l _ _ _ _ _ (rt_refl _ _ _) Here eq_refl _ _).
  - intros until j. contradiction.
  - intros j Bounds. apply No. lia.
  - eapply report_run; [exact Ready|exact Range|now apply (runtime_external md _ _ Built)|exact Addr|]. intros t Bytes M A B.
    exists last,(Semantics.Trap why). split; [exact Path|]. split; [exact Final|]. split; [exact I|].
    rewrite Mem. eapply reported_failure; [exact H|exact Root|exact Check|exact Fail|congruence|congruence|exact A|exact B].
Qed.

(** A short packet makes the adapter jump over the argument loads.
    The proof follows only the size check and the error reporter, so
    it needs no routing assumptions about the skipped calls. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Memory Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Layout Regs EmitObject Amd64Word Amd64Machine Amd64ProcedureLoop
  Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64Compiled Located SelectRep SelectDriver
  SelectFragment SelectGenericEntry SelectGenericShort SelectRoutes SelectExternal SelectRouting
  SelectInv.
From Backend Require SelectTrace SelectRuntime SelectVariadicSave SelectSpanGuard ImageLibraryLines.
From Backend Require BufferedBase BufferedBuffer BufferedSegment RootSegment BufferEntry.
From Backend Require Import SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** A short call skips every instruction between the size comparison
    and the error label. Even a function with many stack arguments
    needs space only for the saved registers and the reporter's call.
    A generic-only adapter saves three registers instead of one. *)
Lemma early_stop {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} public w md os {rt} (a : addresses rt (output_lines os)) c ge lo (mode:routing a) l u pc name need ws res
    (only : bool) (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let s := call_machine c in let code := output_lines os in let cut := cuts os md in
  let saved := if only then 24 else 8 in
  let body := if only then tl (tl (tl (variadic_adapter name (name ++ ".body")%string need ws res)))
              else tl (tl (generic_entry name need ws res)) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectCall.local_exit result -> (exists apc, line_at a (caller_pc s) = Some apc) -> BufferedBase.setup w md public c -> backed c u -> saved + 8 <= stack u <= stack s -> limit s - stack_slack <= stack u - (saved + 8) ->
  placed_at code pc body -> (forall j, (pc <= j < pc + List.length body)%nat -> cut j = false) ->
  0 <= need < 2147483648 -> get_reg S64 RDX u < need -> lfinal ge lo l (Semantics.Trap ArgumentSize) ->
  run_by mode BufferEntry.owned result ge lo cut after public (cut pc) l pc u.
Proof.
  intros s code cut saved body Built Unique Exit [apc Return] Ready Back Range Floor Body Inside Small Few Short.
  set (fail := (name ++ ".short")%string).
  set (head := if only then SelectVariadicSave.check fail need else start fail need).
  assert (Split : exists mid, body = (head ++ mid) ++ short_args fail need).
  { unfold body,head,variadic_adapter,generic_entry. cbn zeta. destruct (typed_locations _ _) as [[ls ns] nx].
    destruct only; rewrite !app_assoc; cbn [tl app SelectVariadicSave.check SelectVariadicSave.saves start];
      unfold fail; repeat rewrite app_comm_cons; eexists; reflexivity. }
  destruct Split as [mid Split]. set (lines := head ++ mid) in *.
  rewrite Split in Body,Inside. set (resume := (pc + List.length lines)%nat). set (dst := S resume).
  destruct (placed_split _ _ _ _ Body) as [Prefix Report]. fold resume in Report.
  destruct (placed_cons _ _ _ _ Report) as [Mark Reporter].
  pose proof (local_target _ _ _ Unique Mark) as Fail. fold dst in Fail,Reporter.
  rewrite length_app in Inside. cbn [short_args List.length] in Inside.
  rewrite Inside by lia.
  set (post := fun jump next v => jump = Some (Named fail) /\ next = l /\ stack v = stack u-saved).
  destruct (placed_split _ _ _ _ Prefix) as [Start _].
  assert (Len : (List.length head <= List.length lines)%nat) by (unfold lines; rewrite length_app; lia).
  assert (Run : fragment result a c ge lo post (head ++ []) pc l u).
  { unfold lines,head,post,saved in *. destruct only.
    { unfold SelectVariadicSave.check. rewrite <- app_assoc.
      eapply SelectSpanGuard.prefix_trace; [eapply SelectVariadicSave.save; [fold s; lia|fold s; lia|]|].
      - intros. apply (BufferedBuffer.word _ _ _ _ Ready _ _ Back); fold s; lia.
      - intros x ([SP _] & _ & Count). eapply compare_size; [exact Small|exact Fail|].
        intro h. cbn zeta. rewrite Count,(proj2 (Z.ltb_lt _ _) Few). now repeat split. }
    eapply size_test; [exact Small|fold s; lia|fold s; lia| |exact Fail|].
    - apply (BufferedBuffer.word _ _ _ _ Ready _ _ Back); fold s; lia.
    - intro h. rewrite (proj2 (Z.ltb_lt _ _) Few). split; [reflexivity|]. split; [reflexivity|].
      change (wrap S64 (wrap S64 (stack u - 8)) = stack u - 8). rewrite wrap_wrap.
      apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  rewrite app_nil_r in Run.
  replace false with (match head with [] => cut pc | _ => false end) by (now destruct only).
  refine (RootSegment.placed_local mode public ge lo cut after post (pc + List.length head)%nat l _ head pc l u
    _ (rt_refl _ _ _) Start eq_refl ltac:(intros; apply Inside; lia) (BufferedSegment.adapter_fragment Exit public c a ge lo post _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) Return Run)).
  2: destruct only; apply ImageLibraryLines.plain; reflexivity.
  intros jump next v j _ (-> & -> & SP) To. change (label_pc code fail = Some j) in To. rewrite Fail in To. injection To as <-.
  rewrite Inside by (unfold dst,resume; lia).
  refine (RootSegment.placed_local mode public ge lo cut after (fun _ _ _ => False) _ l _
    (tl (short_args fail need)) dst l v _ (rt_refl _ _ _) Reporter eq_refl _ _).
  - intros until j. contradiction.
  - intros line At y. cbn [tl short_args In] in At. destruct At as [<-|[<-|[<-|[<-|[<-|[]]]]]]; try (apply ordinary_here; discriminate).
    eapply runtime_here; [exact (Reporter 3%nat _ eq_refl)|now apply (runtime_external md _ _ Built)|reflexivity].
  - intros j J. apply Inside. unfold dst,resume in J. cbn [short_args tl List.length] in J. lia.
  - assert (0 <= saved) by (unfold saved; destruct only; lia).
    refine (BufferedSegment.adapter_fragment Exit public c a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) Return _).
    apply report_short; [exact Small|fold s; lia|fold s; lia|now apply (runtime_external md _ _ Built)|exact Short].
Qed.

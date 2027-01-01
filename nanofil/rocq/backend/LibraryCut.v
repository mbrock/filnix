(** A caller reclaims its stack arguments before reading a result.
    We attach the IR call to the last instruction before that read.
    This is the stack adjustment if there is one, or the thunk's
    return if all the arguments fit in registers. *)

From Stdlib Require Import String List Arith Relations Lia ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectLayout
  Amd64File SelectFile SelectFragment SelectDriver SelectInv SelectRoutes SelectResult SelectReservation
  OpenIR OpenLocated SelectImport SelectThunkExit SelectImportExit SelectImportResume SelectImportResult SelectOutsideCall SelectImportLane.
From Backend Require Import SelectRouting SelectImportSegment SelectTrack.
From Backend Require SelectRuntime SelectRetained SelectRun ReturnCut Lift ExitHistory.
From Backend Require LibraryReceipt LibraryRegistered.
Import ListNotations.
Local Open Scope nat_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Return.
Variable L : LinkedIR.links.
Variable OutsideStep : OpenIR.effect.
Local Abbreviation allow_locals := true.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Local Abbreviation result := (ReturnCut.result_by (Gimso.ir_runs OutsideStep) w ge).
Let lo := layout_of md.
Let cut := cuts os md.
Let routed mode := rep os md (Lift.recorded (extra:=extra) w L (inv_by w md os a ge allow_locals mode)).
Let run mode := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (routed mode) c.

Definition straight pc lines := placed_at (output_lines os) pc lines /\
  forall j, pc <= j < pc + length lines -> cut j = false.

(** Both routes leave through the same epilogue. The caller takes
    its IR step after it has reclaimed the outgoing stack words. *)
Theorem leave_effect mode parent rc dest pop resume l call exit z initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv_by w md os a ge allow_locals mode c initial start u -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue ->
  fragment result a c ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
    LibraryReceipt.back_at (ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c)) (OutsideStep:=OutsideStep) (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop resume l call t) epilogue exit l z ->
  run mode (cut exit) l exit z.
Proof.
  intros moves last [Ready Outside Origin _ _ _ _ _ Program] Reserve [Tail Quiet] [Cut Start] Site [End Clear] Ret.
  destruct (placed_split _ _ _ _ Tail) as [Pop Moves].
  rewrite length_app in Quiet. unfold last in Cut,Start,Site. rewrite length_app in Cut,Start,Site.
  assert (Local : stays_on mode epilogue).
  { intros line [<-|[<-|[<-|[<-|[<-|[]]]]]] v; apply ordinary_here; discriminate. }
  pose proof (result_stays mode rc pop dest) as Here. fold moves in Here.
  refine (before_result_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode epilogue exit l z _ Local _ End Clear Ret _).
  { unfold epilogue. repeat constructor. }
  intros dst mid r j (-> & -> & Back) At. change (j = resume) in At. subst j.
  pose proof (before_result_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode (release pop) resume l r _
    ltac:(intros line H; apply Here; apply in_or_app; now left)
    ltac:(unfold release; destruct (pop >? 0)%Z; repeat constructor) Pop ltac:(intros; apply Quiet; lia) Back) as Release.
  assert (Done : match release pop with [] => advance_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode l resume r
    | _ => run mode (cut resume) l resume r end).
  { apply Release. intros dst here t' j (-> & -> & m & Paid & Kept & st & Step & Reach & Replay & Frame & Read) At.
    change (j = resume + length (release pop)) in At. subst j. set (next := resume_at l call m st) in *.
    exists next. split; [now apply rt_step|].
    assert (Pos : 0 < length moves) by (unfold moves; destruct dest as [[[d|]|d]|p d|x' y']; cbn; lia).
    rewrite Quiet by lia. fold moves in Read.
    destruct moves as [|line tail]; [inversion Pos|].
    assert (Stay : stays_on mode (line::tail)).
    { intros x H v. apply Here. apply in_or_app. now right. }
    refine (segment_local (OutsideStep:=OutsideStep) (result:=result) mode c ge lo cut (routed mode) _ (resume + (length (release pop) + length (line::tail))) next
      _ (line::tail) _ next t' Stay (rt_refl _ _ _) Moves _ _ Read).
    2: lia. 2: intros; apply Quiet; lia.
    intros dst mid t'' j _ (-> & -> & Backed & State & Roots & Live) To. cbn [SelectFragment.destination] in To. subst j.
    split; [exact Cut|]. split; [apply Site|]. split; [exact Paid|]. constructor; try assumption. apply running; eauto.
    exact (Kept Reserve). }
  destruct (release pop); [exact Done|exists l; split; [apply rt_refl|exact Done]].
Qed.

Theorem import_effect mode parent rc dest pop resume l call out exit pc v initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  stays mode fast_line v -> inv_by w md os a ge allow_locals mode c initial start u -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue -> label_pc (output_lines os) out = Some exit ->
  straight pc [fast_line;ins0 "jmp" [sym out]] ->
  fragment result a c ge lo (LibraryRegistered.after_import (extra:=extra) (allow_locals:=allow_locals) (result:=result) L OutsideStep w md os a ge c parent rc dest pop resume l call out exit pc) [fast_line] pc l v ->
  open_reached OutsideStep md ge c l ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut
    (rep os md (tracking OutsideStep md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)))) c (cut pc) l pc v.
Proof.
  intros moves last Local Inv Reserve Tail Cut Site End Label [Pair No] [Safe Step] Actual.
  refine (track_by a mode ge (fun _ => True) _ c _ l pc v result result (fun _ _ _ _ _ H => H) _ I Actual).
  destruct (placed_split _ pc [fast_line] [ins0 "jmp" [sym out]] Pair) as [Fast Jump].
  rewrite Nat.add_1_r in Jump. rewrite No by (cbn; lia).
  specialize (Fast 0 _ eq_refl). rewrite Nat.add_0_r in Fast.
  eapply routed_line; [exact Fast|exact Local|exact Safe|]. intro h. specialize (Step h).
  destruct (file_step a h pc fast_line v) as [[[j|why] t]|] eqn:Go; unfold fast_line,ins in Go; rewrite Go; try exact Step.
  destruct Step as (mid & Path & [[-> (_ & -> & More)]|(dst & _ & Bad & _)]); [|discriminate].
  exists l. split; [exact Path|].
  rewrite No by (cbn; lia).
  refine (placed_local mode c ge lo cut (routed mode) _ (S (S pc)) l _ [ins0 "jmp" [sym out]] (S pc) l t
    ltac:(intros line [<-|[]] u'; apply ordinary_here; discriminate) (rt_refl _ _ _) Jump ltac:(cbn; lia) ltac:(intros; lia) More).
  intros dst mid z j _ (-> & -> & Ret) At. change (label_pc (output_lines os) out = Some j) in At.
  rewrite Label in At. injection At as <-.
  exact (leave_effect mode parent rc dest pop resume l call exit z initial start u Inv Reserve Tail Cut Site End Ret).
Qed.
End Return.
Definition leave_thunk_by L w md os {rt} (a : addresses rt (output_lines os)) :=
  leave_effect L (LinkedIR.E_link_roots extra L) w md os a.
End PrivateRoots.

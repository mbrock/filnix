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
From Backend Require Import SelectRouting.
From Backend Require SelectRuntime SelectRetained SelectRun.
Import ListNotations.
Local Open Scope nat_scope.

Section CallerMode.
Context {allow_locals : bool}.

Section Segment.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (hs : nat -> nat -> havoc) (c : function_call) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rel : function_call -> lconfig -> nat -> machine -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> Memory.mem -> Prop).

Definition advance_by (mode : routing a) l pc v := exists next, open_lreachable OutsideStep ge lo l next /\
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rel c (cut pc) next pc v.
Definition advance := advance_by (FileRun a hs).

Lemma before_result_by (mode : routing a) lines pc l v post : stays_on mode lines ->
  Forall (fun line => match line with Ins _ _ _ => True | _ => False end) lines ->
  placed_at code pc lines -> (forall j, pc <= j < pc + length lines -> cut j = false) ->
  fragment result a c ge lo post lines pc l v ->
  (forall dst here t j, post dst here t -> SelectFragment.destination code (pc + length lines) dst j -> advance_by mode here j t) ->
  match lines with [] => advance_by mode l pc v | _ => run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rel c (cut pc) l pc v end.
Proof.
  revert pc l v. induction lines as [|[| |op suf args|] tail IH]; intros pc l v Local Only At Inside Run End;
    inversion Only as [|? ? Kind More]; try contradiction.
  - exact (End None l v pc Run ltac:(cbn; lia)).
  - destruct (placed_cons _ _ _ _ At) as [Here Rest]. destruct Run as [Permit Step].
    rewrite Inside by (cbn; lia).
    apply as_tree. eapply SelectRun.local_step; [exact Here|now left|apply Local; now left| | |].
    + intros h j t _ Go. specialize (Step h). rewrite Go in Step.
      destruct Step as (mid & Path & [[-> Run]|(dst & Target & Done)]).
      * pose proof (IH (S pc) mid t ltac:(intros line InX; apply Local; now right) More Rest ltac:(intros; apply Inside; cbn; lia) Run
          ltac:(intros dst cfg machine' addr Post Jump; apply (End dst cfg machine' addr Post); rewrite Nat.add_succ_l in Jump;
            cbn [length]; now rewrite Nat.add_succ_r)) as Continue.
        destruct tail; [|exists mid; split; [now apply lift_run|now apply as_tree]].
        destruct Continue as (next & Reach & Next).
        exists next. split; [eapply rt_trans; [exact (lift_run _ _ _ _ _ Path)|exact Reach]|now apply as_tree].
      * destruct (End (Some dst) mid t j Done Target) as (next & Reach & Next).
        exists next. split; [eapply rt_trans; [exact (lift_run _ _ _ _ _ Path)|exact Reach]|now apply as_tree].
    + intros h why t _ Halt. specialize (Step h). now rewrite Halt in Step.
    + intros h _. specialize (Step h).
      destruct (file_step a h pc (Ins op suf args) v) as [[act t]|]; [now exists act,t|contradiction].
Qed.

Lemma before_result lines pc l v post :
  Forall (fun line => match line with Ins _ _ _ => True | _ => False end) lines ->
  placed_at code pc lines -> (forall j, pc <= j < pc + length lines -> cut j = false) ->
  fragment result a c ge lo post lines pc l v ->
  (forall dst here t j, post dst here t -> SelectFragment.destination code (pc + length lines) dst j -> advance here j t) ->
  match lines with [] => advance l pc v | _ => segment FileCall.owned result a hs ge lo cut rel c (cut pc) l pc v end.
Proof. exact (before_result_by (FileRun a hs) lines pc l v post (file_stays _ _ _)). Qed.
End Segment.

Section Return.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc) (c : function_call).
Context {result : FileCall.exit_contract}.
Let lo := layout_of md.
Let cut := cuts os md.
Let rel := rep os md (inv w md os a ge allow_locals).
Let routed mode := rep os md (inv_by w md os a ge allow_locals mode).
Let run mode := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (routed mode) c.

Definition straight pc lines := placed_at (output_lines os) pc lines /\
  forall j, pc <= j < pc + length lines -> cut j = false.

(** Both routes leave through the same epilogue. The caller takes
    its IR step after it has reclaimed the outgoing stack words. *)
Theorem leave_thunk_by mode parent rc dest pop resume l call exit z initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv_by w md os a ge allow_locals mode c initial start u -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue ->
  fragment result a c ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
    back_at (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop resume l call t) epilogue exit l z ->
  run mode (cut exit) l exit z.
Proof.
  intros moves last [Ready Outside Origin _ _ _ _ _ Program] Reserve [Tail Quiet] [Cut Start] Site [End Clear] Ret.
  destruct (placed_split _ _ _ _ Tail) as [Pop Moves].
  rewrite length_app in Quiet. unfold last in Cut,Start,Site. rewrite length_app in Cut,Start,Site.
  assert (Local : stays_on mode epilogue).
  { intros line [<-|[<-|[<-|[<-|[<-|[]]]]]] v; apply ordinary_here; discriminate. }
  pose proof (result_stays mode rc pop dest) as Here. fold moves in Here.
  refine (before_result_by a c ge lo cut (routed mode) result mode epilogue exit l z _ Local ltac:(repeat constructor) End Clear Ret _).
  intros dst mid r j (-> & -> & Back) At. change (j = resume) in At. subst j.
  pose proof (before_result_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode (release pop) resume l r _
    ltac:(intros line H; apply Here; apply in_or_app; now left)
    ltac:(unfold release; destruct (pop >? 0)%Z; repeat constructor) Pop ltac:(intros; apply Quiet; lia) Back) as Release.
  assert (Done : match release pop with [] => advance_by (OutsideStep:=OutsideStep) a c ge lo cut (routed mode) result mode l resume r
    | _ => run mode (cut resume) l resume r end).
  { apply Release. intros dst here t' j (-> & -> & m & Kept & st & Step & Reach & Replay & Frame & Read) At.
    change (j = resume + length (release pop)) in At. subst j. set (next := resume_at l call m st) in *.
    exists next. split; [now apply rt_step|].
    assert (Pos : 0 < length moves) by (unfold moves; destruct dest as [[[d|]|d]|p d|x' y']; cbn; lia).
    rewrite Quiet by lia. fold moves in Read.
    destruct moves as [|line tail]; [inversion Pos|].
    refine (segment_local mode c ge lo cut (routed mode) _ (resume + (length (release pop) + length (line::tail))) next
      _ (line::tail) _ next t' ltac:(intros x H; apply Here; apply in_or_app; now right) (rt_refl _ _ _) Moves ltac:(lia) ltac:(intros; apply Quiet; lia) Read).
    intros dst mid t'' j _ (-> & -> & Backed & State & Roots & Live) To. cbn [SelectFragment.destination] in To. subst j.
    split; [exact Cut|]. split; [apply Site|]. constructor; try assumption. apply running; eauto.
    exact (Kept Reserve). }
  destruct (release pop); [exact Done|exists l; split; [apply rt_refl|exact Done]].
Qed.

Theorem leave_thunk parent rc dest pop resume l call exit z initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv w md os a ge allow_locals c initial start u -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue ->
  fragment result a c ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
    back_at (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop resume l call t) epilogue exit l z ->
  segment FileCall.owned result a hs ge lo cut rel c (cut exit) l exit z.
Proof. exact (leave_thunk_by (FileRun a hs) parent rc dest pop resume l call exit z initial start u). Qed.

Theorem import_return_by mode parent rc dest pop resume l call out exit pc v initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  stays mode fast_line v -> inv_by w md os a ge allow_locals mode c initial start u -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue -> label_pc (output_lines os) out = Some exit ->
  straight pc [fast_line;ins0 "jmp" [sym out]] ->
  fragment result a c ge lo (after_import (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop resume l call out exit pc) [fast_line] pc l v ->
  run mode (cut pc) l pc v.
Proof.
  intros moves last Local Inv Reserve Tail Cut Site End Label [Pair No] [Safe Step].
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
  exact (leave_thunk_by mode parent rc dest pop resume l call exit z initial start u Inv Reserve Tail Cut Site End Ret).
Qed.

Theorem import_return parent rc dest pop resume l call out exit pc v initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv w md os a ge allow_locals c initial start u -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue -> label_pc (output_lines os) out = Some exit ->
  straight pc [fast_line;ins0 "jmp" [sym out]] ->
  fragment result a c ge lo (after_import (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop resume l call out exit pc) [fast_line] pc l v ->
  segment FileCall.owned result a hs ge lo cut rel c (cut pc) l pc v.
Proof. exact (import_return_by (FileRun a hs) parent rc dest pop resume l call out exit pc v initial start u eq_refl). Qed.
End Return.
End CallerMode.

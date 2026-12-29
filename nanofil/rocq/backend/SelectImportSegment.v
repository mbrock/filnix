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
From Backend Require SelectRuntime SelectRetained.
Import ListNotations.
Local Open Scope nat_scope.

Section Segment.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (hs : nat -> nat -> havoc) (c : function_call) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rel : function_call -> lconfig -> nat -> machine -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> Memory.mem -> Prop).

Definition advance l pc v := exists next, open_lreachable OutsideStep ge lo l next /\
  segment FileCall.owned result a hs ge lo cut rel c (cut pc) next pc v.

Lemma before_result lines pc l v post :
  Forall (fun line => match line with Ins _ _ _ => True | _ => False end) lines ->
  placed_at code pc lines -> (forall j, pc <= j < pc + length lines -> cut j = false) ->
  fragment result a c ge lo post lines pc l v ->
  (forall dst here t j, post dst here t -> SelectFragment.destination code (pc + length lines) dst j -> advance here j t) ->
  match lines with [] => advance l pc v | _ => segment FileCall.owned result a hs ge lo cut rel c (cut pc) l pc v end.
Proof.
  revert pc l v. induction lines as [|[| |op suf args|] tail IH]; intros pc l v Only At Inside Run End;
    inversion Only as [|? ? Kind More]; try contradiction.
  - exact (End None l v pc Run ltac:(cbn; lia)).
  - destruct (placed_cons _ _ _ _ At) as [Here Rest]. destruct Run as [Permit Step].
    rewrite Inside by (cbn; lia).
    eapply execute; [exact Here|now left| | |].
    + intros tick j t Go. specialize (Step (hs tick pc)). rewrite Go in Step.
      destruct Step as (mid & Path & [[-> Run]|(dst & Target & Done)]).
      * pose proof (IH (S pc) mid t More Rest ltac:(intros; apply Inside; cbn; lia) Run
          ltac:(intros dst cfg machine' addr Post Jump; apply (End dst cfg machine' addr Post); rewrite Nat.add_succ_l in Jump;
            cbn [length]; now rewrite Nat.add_succ_r)) as Continue.
        destruct tail; [|exists mid; split; [now apply lift_run|exact Continue]].
        destruct Continue as (next & Reach & Next).
        exists next. split; [eapply rt_trans; [exact (lift_run _ _ _ _ _ Path)|exact Reach]|exact Next].
      * destruct (End (Some dst) mid t j Done Target) as (next & Reach & Next).
        exists next. split; [eapply rt_trans; [exact (lift_run _ _ _ _ _ Path)|exact Reach]|exact Next].
    + intros tick why t Halt. specialize (Step (hs tick pc)). now rewrite Halt in Step.
    + intro tick. specialize (Step (hs tick pc)).
      destruct (file_step a (hs tick pc) pc (Ins op suf args) v) as [[act t]|]; [now exists act,t|contradiction].
Qed.
End Segment.

Section Return.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc) (c : function_call).
Context {result : FileCall.exit_contract}.
Let lo := layout_of md.
Let cut := cuts os md.
Let rel := rep os md (inv w md os a ge).

Definition straight pc lines := placed_at (output_lines os) pc lines /\
  forall j, pc <= j < pc + length lines -> cut j = false.

(** Both routes leave through the same epilogue. The caller takes
    its IR step after it has reclaimed the outgoing stack words. *)
Theorem leave_thunk parent rc dest pop resume l call exit z initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv w md os a ge c initial start u -> local_objects (lf_fn (lc_frame l)) = [] -> straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue ->
  fragment result a c ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
    back_at (result:=result) w md os a ge c parent rc dest pop resume l call t) epilogue exit l z ->
  segment FileCall.owned result a hs ge lo cut rel c (cut exit) l exit z.
Proof.
  intros moves last [Ready Outside Origin _ _ _ _ _ Program] Objects [Tail Quiet] [Cut Start] Site [End Clear] Ret.
  destruct (placed_split _ _ _ _ Tail) as [Pop Moves].
  rewrite length_app in Quiet. unfold last in Cut,Start,Site. rewrite length_app in Cut,Start,Site.
  refine (before_result a hs c ge lo cut rel result epilogue exit l z _ ltac:(repeat constructor) End Clear Ret _).
  intros dst mid r j (-> & -> & Back) At. change (j = resume) in At. subst j.
  pose proof (before_result a hs c ge lo cut rel result (release pop) resume l r _
    ltac:(unfold release; destruct (pop >? 0)%Z; repeat constructor) Pop ltac:(intros; apply Quiet; lia) Back) as Release.
  assert (Done : match release pop with [] => advance a hs c ge lo cut rel result l resume r
    | _ => segment FileCall.owned result a hs ge lo cut rel c (cut resume) l resume r end).
  { apply Release. intros dst here t' j (-> & -> & m & st & Step & Reach & Replay & Frame & Read) At.
    change (j = resume + length (release pop)) in At. subst j. set (next := resume_at l call m st) in *.
    exists next. split; [now apply rt_step|].
    assert (Pos : 0 < length moves) by (unfold moves; destruct dest as [[[d|]|d]|p d|x' y']; cbn; lia).
    rewrite Quiet by lia. fold moves in Read.
    destruct moves as [|line tail]; [inversion Pos|].
    refine (placed_segment FileCall.owned result a hs c ge lo cut rel _ (resume + (length (release pop) + length (line::tail))) next
      _ (line::tail) _ next t' (rt_refl _ _ _) Moves ltac:(lia) ltac:(intros; apply Quiet; lia) Read).
    intros dst mid t'' j _ (-> & -> & Backed & State & Roots) To. cbn [SelectFragment.destination] in To. subst j.
    split; [exact Cut|]. split; [apply Site|]. constructor; try assumption. apply running; eauto. intro Has. exact (False_rect _ (Has Objects)). }
  destruct (release pop); [exact Done|exists l; split; [apply rt_refl|exact Done]].
Qed.

Theorem import_return parent rc dest pop resume l call out exit pc v initial start u :
  let moves := rfast_result rc Registers (channels_of dest) in
  let last := resume + length (release pop ++ moves) in
  inv w md os a ge c initial start u -> local_objects (lf_fn (lc_frame l)) = [] -> straight resume (release pop ++ moves) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  straight exit epilogue -> label_pc (output_lines os) out = Some exit ->
  straight pc [fast_line;ins0 "jmp" [sym out]] ->
  fragment result a c ge lo (after_import (result:=result) w md os a ge c parent rc dest pop resume l call out exit pc) [fast_line] pc l v ->
  segment FileCall.owned result a hs ge lo cut rel c (cut pc) l pc v.
Proof.
  intros moves last Inv Objects Tail Cut Site End Label [Pair No] Run.
  destruct (placed_split _ pc [fast_line] [ins0 "jmp" [sym out]] Pair) as [Fast Jump].
  rewrite Nat.add_1_r in Jump. rewrite No by (cbn; lia).
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rel _ (S pc) l _ [fast_line] pc l v
    (rt_refl _ _ _) Fast ltac:(cbn; lia) ltac:(intros; lia) Run).
  intros dst mid t j _ (-> & -> & Go) At. change (j = S pc) in At. subst j.
  rewrite No by (cbn; lia).
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rel _ (S (S pc)) l _ [ins0 "jmp" [sym out]] (S pc) l t
    (rt_refl _ _ _) Jump ltac:(cbn; lia) ltac:(intros; lia) Go).
  intros dst mid z j _ (-> & -> & Ret) At. change (label_pc (output_lines os) out = Some j) in At.
  rewrite Label in At. injection At as <-.
  exact (leave_thunk parent rc dest pop resume l call exit z initial start u Inv Objects Tail Cut Site End Ret).
Qed.
End Return.

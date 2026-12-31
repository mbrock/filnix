(** A variadic [[frame]] starts with a private call and ends with a
    return into the adapter. The driver follows the public call through
    both pieces of code. It must not stop at an interior instruction. *)
From Stdlib Require Import List Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopGuard Amd64AuditCompiler Amd64File Located Gimso SelectTerms SelectRep
  SelectFile SelectFragment SelectRouting SelectDriver SelectRuntime.
From Backend Require OpenIR OpenLocated BufferEntry Ledger RootKind RootCut SelectRun.
Import ListNotations.
Local Open Scope nat_scope.

Section Position.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (result : FileCall.exit_contract).
Let lo := layout_of md.
Let cut := cuts os md.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut.

(** The same private call determines the bottom of the stack at every
    cut. The public call supplies the IR execution and the account of
    allocations since entry. *)
Definition body (test : PacketRoot.adapter c = true) allow_locals sites skip (origin : function_call) l pc u :=
  origin = c /\ (exists x, SelectDriver.site os md x l pc) /\
  RootCut.adapter_cut E w md os a ge c test allow_locals sites skip l pc u.

(** A local fragment may fall through to a label or jump back to the
    adapter. In either case the next instruction uses the file's cut
    test at the address that the machine actually reached. *)
Lemma segment rep post lines pc l u :
  lines <> [] -> placed_at (output_lines os) pc lines -> stays_on mode lines ->
  (forall j, pc < j < pc + length lines -> cut j = false) ->
  fragment_with BufferEntry.owned result a c ge lo post lines pc l u ->
  (forall dst m v j, post dst m v -> destination (output_lines os) (pc + length lines) dst j ->
    run rep c (cut j) m j v) -> run rep c false l pc u.
Proof.
  intros Nonempty Here Local Interior Fragment Exit. destruct lines; [contradiction|].
  refine (placed_by mode BufferEntry.owned result ge lo cut rep c post _ l _ _ pc l u
    (rt_refl _ _ _) Here eq_refl Interior _).
  - intros dst m v j _ End. exact (Exit dst m v j End).
  - apply SelectRun.local_fragment_lift; [apply Forall_forall; exact Local|exact Fragment].
Qed.

(** The prologue finishes immediately before the label of the first
    block. The label takes the IR step into that block. The driver
    then sees a running frame at the next cut. *)
Lemma enter inner test allow_locals sites skip (rep : function_call -> lconfig -> nat -> machine -> Prop)
    lines pc l u next label : let last := pc + length lines in
  let inv := RootCut.at_root E w md os a ge (o:=c) (RootKind.Adapter inner test) allow_locals sites skip in
  lines <> [] -> placed_at (output_lines os) pc lines -> stays_on mode lines ->
  (forall j, pc < j <= last -> cut j = false) ->
  nth_error (output_lines os) last = Some (Label (LSym label)) -> cut (S last) = true ->
  (exists x, SelectDriver.site os md x next (S last)) ->
  (forall v, body test allow_locals sites skip c next (S last) v -> rep c next (S last) v) ->
  fragment_with BufferEntry.owned result a c ge lo (fun dst here v => dst = None /\ here = l /\
    lreachable ge lo here next /\ inv next (S last) v /\ OpenLocated.open_reached E md ge c next /\
    Ledger.account w (call_memory c) (lc_mem next)) lines pc l u -> run rep c false l pc u.
Proof.
  intros last inv Nonempty Here Local Open At Cut Site Keep Fragment.
  refine (segment rep _ _ _ _ _ Nonempty Here Local ltac:(intros; apply Open; lia) Fragment _).
  intros dst m v j (-> & -> & Step & State) Target. change (j = last) in Target. subst j.
  rewrite Open by (unfold last; destruct lines; cbn; [contradiction|lia]).
  eapply routed_label; [exact At|exact Step|]. rewrite Cut. apply as_tree,SelectRun.leaf,Keep.
  split; [reflexivity|]. split; [exact Site|]. exists inner. exact State.
Qed.

(** The adapter's restore sequence belongs to the return instruction.
    It cannot serve as a fresh entry to the private body. *)
Lemma leave rep lines pc l u :
  lines <> [] -> placed_at (output_lines os) pc lines -> stays_on mode lines ->
  (forall j, pc < j < pc + length lines -> cut j = false) ->
  (exists resume, cut resume = false /\
    fragment_with BufferEntry.owned result a c ge lo (fun dst next v =>
      dst = Some (Resume resume) /\ next = l /\ run rep c false l resume v) lines pc l u) ->
  run rep c false l pc u.
Proof.
  intros Nonempty Here Local Open (resume & Uncut & Fragment).
  refine (segment rep _ _ _ _ _ Nonempty Here Local Open Fragment _).
  intros dst m v j (-> & -> & Finish) Target. change (j = resume) in Target.
  now rewrite Target,Uncut.
Qed.
End Position.

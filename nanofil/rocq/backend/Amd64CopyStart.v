(** The prologue saves the incoming registers,
    links the frame into the thread and puts the
    count in R12. The certificate remembers the
    pointer at the loop header. The proof follows
    the changing count separately. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_origin := ".Lcopy_loop..origin_c".
Definition copy_linked rt := exists origin, symbol_address rt copy_origin = Some origin.

Definition copy_save_ops :=
  [Ordinary (IStore S64 RBX (mkAddress RBP (-32)));
   Ordinary (IStore S64 R12 (mkAddress RBP (-40)));
   Ordinary (IStore S64 RDI (mkAddress RBP (-16)));
   Ordinary (ILoad S64 (mkAddress RDI 16) RAX);
   Ordinary (IStore S64 RAX (mkAddress RBP (-64)));
   Rip copy_origin RAX;
   Ordinary (IStore S64 RAX (mkAddress RBP (-56)));
   Lea (mkAddress RBP (-64)) RAX;
   Ordinary (IStore S64 RAX (mkAddress RDI 16));
   Ordinary (IMov S64 (SReg RDX) RBX);
   Ordinary (IStore S64 RCX (mkAddress RBP (-48)))].

Definition copy_reload_ops :=
  [Ordinary (IMov S64 (SReg RBX) RAX);
   Ordinary (ILoad S64 (mkAddress RBP (-48)) RCX)].

Definition copy_seen n ms w rt hs :=
  arrives rt hs copy_entry (copy_listing n ms) (initial w).

Lemma copy_begin n ms w rt hs :
  copy_seen n ms w rt hs 0 5 (initial w).
Proof. apply ArriveEntry. exact (proj1 (copy_at_front _ _)). Qed.

(** ## Reserving the frame and saving registers

    A longer prologue can reserve additional
    slots or initialize them. We only need
    the promise that these instructions use
    private memory and preserve the incoming
    count until it moves into R12. *)

Lemma counted_save a code save w rt hs :
  prepared_call a code copy_entry w rt ->
  arrives rt hs copy_entry code (initial w) 0 5 (initial w) ->
  24 <= stack_depth a ->
  decoded_range code 5 (enter_frame_ops (stack_depth a)) ->
  decoded_range code 10 save -> Forall (private_op rt) save -> untouched R8 save ->
  exists v, walk rt hs code 0 5 (initial w) [] (5 + List.length save) (10 + List.length save) v /\
    same_payload w v /\ get_reg S64 R8 v = copy_input w.
Proof.
  intros Call Seen Depth Open Save Private NoWrite.
  destruct (enter_frame_runs _ _ rt hs 5 (prepared_layout _ _ _ _ _ Call)
    (prepared_frame _ _ _ _ _ Call) Depth) as (u & Path & _).
  assert (Aux : Forall (fun op => auxiliary op = true) (enter_frame_ops (stack_depth a))).
  { repeat constructor. }
  destruct (prepared_walk _ _ _ _ _ _ _ _ _ _ _ Call Seen (decoded_range_at _ _ _ Open)
    Aux Path) as [First Keeps].
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ First Seen) as Opened.
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ Call Opened (decoded_range_at _ _ _ Save) Private)
    as (v & Last & Bytes & Regs).
  exists v. split; [exact (walk_before First Last)|].
  split; [exact (payload_then _ _ _ _ Keeps Bytes)|].
  rewrite (Regs R8 NoWrite). exact (run_untouched _ _ _ _ _ _ _ R8 Path eq_refl).
Qed.

Lemma counted_bind code w rt hs tick pc :
  (exists u, walk rt hs code 0 5 (initial w) [] tick pc u /\
    same_payload w u /\ get_reg S64 R8 u = copy_input w) ->
  nth_error code pc = Some (ins "mov" "q" [reg "r8";reg "r12"]) ->
  nth_error code (S pc) = Some (label ".Lcopy_loop.entry") ->
  nth_error code (S (S pc)) = Some (label copy_loop_target) ->
  exists v, walk rt hs code 0 5 (initial w) [] (S tick) (S (S (S pc))) v /\
    same_payload w v /\ get_reg S64 R12 v = copy_input w.
Proof.
  intros (u & Front & Same & Count) Move Entry Loop.
  set (v := set_reg S64 R12 (get_reg S64 R8 u) u).
  exists v. split.
  - refine (walk_before Front _).
    refine (walk_before (walk_silent rt hs code tick pc u _
      (Ordinary (IMov S64 (SReg R8) R12)) v Move eq_refl eq_refl eq_refl) _).
    eapply WalkLabel; [exact Entry|]. eapply WalkLabel; [exact Loop|constructor].
  - split; [exact Same|].
    unfold v. rewrite get_set_reg_same by reflexivity. now rewrite wrap_small by apply get_reg_range.
Qed.

(** ## The copy loop

    The copy loop saves its inputs and links
    the frame before reaching the loop header.
    On each visit to the header the load from
    the saved slot supplies the lower bound. *)

Lemma copy_save n ms w rt hs :
  checked_copy n ms w rt -> copy_linked rt ->
  exists v, walk rt hs (copy_listing n ms) 0 5 (initial w) [] 16 21 v /\
    same_payload w v /\ get_reg S64 R8 v = copy_input w.
Proof.
  intros Checked Linked.
  refine (counted_save _ _ copy_save_ops _ _ _ (copy_prepared _ _ _ _ Checked)
    (copy_begin n ms w rt hs) _ _ _ _ eq_refl).
  - change (24 <= 88). lia.
  - reflexivity.
  - reflexivity.
  - repeat constructor. exact Linked.
Qed.

Theorem copy_enter n ms w rt hs :
  checked_copy n ms w rt -> copy_linked rt ->
  exists v, walk rt hs (copy_listing n ms) 0 5 (initial w) [] 17 24 v /\
    same_payload w v /\ get_reg S64 R12 v = copy_input w.
Proof.
  intros Checked Linked.
  exact (counted_bind _ _ _ _ _ _ (copy_save _ _ _ _ hs Checked Linked)
    eq_refl eq_refl eq_refl).
Qed.

Lemma copy_reload n ms w rt hs tick v :
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick 24 v ->
  exists u, walk rt hs (copy_listing n ms) tick 24 v [] (tick + 2) 26 u /\
    keeps_payload w v u /\ get_reg S64 R12 u = get_reg S64 R12 v /\
    holds_all copy_bounds w copy_ready u.
Proof.
  intros Checked Seen.
  assert (Load : decoded_at (copy_listing n ms) 24 copy_reload_ops).
  { apply decoded_range_at. reflexivity. }
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ (copy_prepared _ _ _ _ Checked)
    Seen Load ltac:(repeat constructor)) as (u & Reload & Bytes & Regs).
  exists u. split; [exact Reload|]. split; [exact Bytes|]. split; [exact (Regs R12 eq_refl)|].
  exact (copy_known _ _ _ _ _ _ _ Checked (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Reload Seen)).
Qed.

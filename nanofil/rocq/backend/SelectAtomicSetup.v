(** The processor passes the checked address and its [[lower]] in the
    first two argument registers. It can then reuse the address register
    to record the [[origin]] of the call. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File
  Amd64Poll Amd64Checks Amd64AuditRegisters Amd64AuditTransfer Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectFile SelectDriver SelectRuntime SelectRuntimePoll SelectRetained SelectStack SelectPoll SelectRoutes.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition arguments u := set_reg S64 RSI (get_reg S64 RCX u) (set_reg S64 RDI (get_reg S64 RAX u) u).

Theorem setup_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc u cx b index d rc loc :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let arg := arguments u in let p := effective_address (mkAddress RBP (eight - cx_base cx)) arg in
  let v := restore cx arg loc in
  fits_signed S32 (eight - cx_base cx) = true ->
  symbol_address rt (origin_label (cx_name cx) "c") = Some loc ->
  FileCall.owned c (lc_mem l) (set_reg S64 RAX loc arg) p 8 Write -> accessible S64 p arg = true ->
  reaches mode c pc u -> placed_at code pc (pointer_load_effect cx b index AtomicRead ++ rflight_store rc d) ->
  (forall i, (pc < i <= pc + 4)%nat -> cut i = false) ->
  (forall j, j = (pc+4)%nat -> reaches mode c j v ->
    placed_at code j (ins0 "call" [plt "filc_load_ptr_atomic_with_manual_tracking_outline"] ::
      ins "mov" "q" [reg "rdx";reg "rcx"] :: rflight_store rc d) -> run false l j v) -> run false l pc u.
Proof.
  intros run arg p v Disp Symbol WriteOK Access Reach Here Inside Done.
  cbn [pointer_load_effect origin_store app] in Here.
  destruct (placed_cons _ _ _ _ Here) as [A H1]. destruct (placed_cons _ _ _ _ H1) as [B H2].
  destruct (placed_cons _ _ _ _ H2) as [C H3]. destruct (placed_cons _ _ _ _ H3) as [D Tail].
  eapply advance_by with (i:=Ordinary (IMov S64 (SReg RAX) RDI)); [exact Reach|exact A|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h. exists None,(S pc),(set_reg S64 RDI (get_reg S64 RAX u) u). split; [reflexivity|].
  split; [reflexivity|]. intro R1. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Ordinary (IMov S64 (SReg RCX) RSI)); [exact R1|exact B|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h2. exists None,(S (S pc)),arg. split; [reflexivity|].
  split; [reflexivity|]. intro R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Rip (origin_label (cx_name cx) "c") RAX); [exact R2|exact C|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
  intro h3. cbn [audit_step]. rewrite Symbol. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
  intro R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
  eapply advance_by with (i:=Ordinary (IStore S64 RAX (mkAddress RBP (eight - cx_base cx))));
    [exact R3|exact D|apply ordinary_here; discriminate| |reflexivity| |].
  { replace (eight - cx_base cx) with (- (cx_base cx - eight)) in * by lia.
    exact (f_equal (option_map Basic) (decode_stack_store _ "rax" RAX Disp eq_refl)). }
  { intros x n r Eq. injection Eq as <- <- <-. exact WriteOK. }
  intro h4. exists None,(S (S (S (S pc)))),v. split.
  { cbn [audit_step Amd64Step.step]. rewrite get_set_reg_same by easy.
    change (accessible _ _ _) with (accessible S64 p arg). rewrite Access. reflexivity. }
  split; [reflexivity|]. intro R4. exists l. split; [apply rt_refl|rewrite Inside by lia].
  apply Done; [lia|exact R4|exact Tail].
Qed.

(** For one file every step follows the file schedule. *)
Definition setup {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) hs :=
  @setup_by OutsideStep result rt code a (FileRun a hs).

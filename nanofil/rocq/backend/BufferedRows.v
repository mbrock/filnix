(** An instruction that only changes private registers and slots can use the same proof after either adapter entry.
    We group those instruction families here and pass each successor back to the public driver. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located LocatedAllocation Gimso SelectTerms SelectRuntime SelectDriver SelectRouting SelectRep Amd64Labels.
From Backend Require Dispatch BufferedOrigin PacketRoot BufferEntry OpenLocated Ledger BufferedSlots.
From Backend Require FixedAnchor FixedActivation BufferedFrame BufferedCut BufferedLet BufferedPositionRows BufferedPlain BufferedAdd BufferedCounts BufferedInteger BufferedMath BufferedReal BufferedSpan BufferedSplitConvert.
Import ListNotations.

Definition shared := firstn 21 (skipn 2 Dispatch.plain) ++ firstn 2 (skipn 32 Dispatch.plain) ++
  firstn 3 (skipn 38 Dispatch.plain).
Lemma count : length shared = 26. Proof. reflexivity. Qed.
Section Image.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (m : routing a) (result : FileCall.exit_contract).
Lemma rows : honest w rt -> validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  Forall (BufferedLet.handles (OutsideStep:=E) w md os a ge result m) shared.
Proof.
  intros Honest Valid Plain Keep Built Unique.
  constructor; [apply BufferedLet.ordinary, BufferedPositionRows.adjustment_row; assumption|].
  constructor; [apply BufferedLet.ordinary, BufferedPositionRows.address_row; assumption|].
  constructor; [apply BufferedLet.ordinary, BufferedInteger.run_compare_by; assumption|].
  constructor; [apply BufferedCounts.run_predicate_by; assumption|].
  constructor; [apply BufferedLet.ordinary, BufferedInteger.run_extend_by; assumption|].
  constructor; [apply BufferedCounts.run_widen_by; assumption|].
  constructor; [apply BufferedAdd.run_add_by; assumption|].
  constructor; [apply BufferedLet.ordinary, BufferedInteger.run_alu_by; assumption|].
  constructor; [apply BufferedCounts.run_shift_by; assumption|].
  constructor; [apply BufferedMath.run_spill_by; assumption|].
  constructor; [apply BufferedMath.run_three_by; assumption|].
  constructor; [apply BufferedMath.run_staged_by; assumption|].
  constructor; [apply BufferedMath.run_shortcut_by; assumption|].
  constructor; [apply BufferedCounts.run_divide_by; assumption|].
  constructor; [exact (BufferedSlots.run_let_homes_by w md os a ge m SelectChoice.accepts (SelectChoice.stays m)
    Valid Plain Keep Built (SelectChoice.form os md) (SelectChoice.local_step md a ge))|].
  constructor; [apply BufferedReal.run_float_by; assumption|].
  constructor; [apply BufferedReal.run_binary_float_by; assumption|].
  constructor; [apply BufferedReal.run_sign_by; assumption|].
  constructor; [apply BufferedReal.run_parity_by; assumption|].
  constructor; [apply BufferedReal.run_truncate_by; assumption|].
  constructor; [apply BufferedPlain.fence_row; assumption|].
  constructor; [apply BufferedLet.ordinary, BufferedPlain.flight; assumption|].
  constructor; [apply BufferedLet.ordinary, BufferedPlain.copy; assumption|].
  constructor; [apply BufferedSpan.run_span_by; assumption|].
  constructor; [apply BufferedSplitConvert.run_unsigned_by; assumption|].
  constructor; [apply BufferedSplitConvert.run_restore_by; assumption|].
  constructor.
Qed.

Context (how : BufferedOrigin.binding) (c inner : function_call) (sites : function_call -> Prop).
Let tail := FixedAnchor.tail w md os a how.
Let current := BufferedCut.current w md os a ge tail how true sites [] c inner.
Theorem run (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  honest w rt -> validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  BufferedOrigin.buffered c = true ->
  (forall next j v, (exists y, site os md y next j) -> current next j v ->
    OpenLocated.open_reached E md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v) ->
  forall x l pc u, existsb (fun fam => fam x) shared = true -> site os md x l pc -> cuts os md pc = true ->
  current l pc u -> OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  run_by m (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  intros H V P K B U Test Leaf x l pc u Ok Site At Now Path Bank.
  apply existsb_exists in Ok as (fam & Member & Accept).
  pose proof (rows H V P K B U) as All. apply Forall_forall with (x:=fam) in All; [|exact Member].
  exact (All (linked_origins _ _ H) tail how x c inner sites l pc u rep Test Accept Site At Now Path Bank Leaf).
Qed.
End Image.

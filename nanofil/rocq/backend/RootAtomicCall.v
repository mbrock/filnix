(** The processor calls the atomic load helper only after a successful
    [[check]]. We use the helper's return guarantee at that call site,
    so the proof needs no rule for a second failed check. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditRegisters Amd64AuditTransfer Amd64File
  Amd64Checks Located Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRetained
  SelectFootprint SelectPoll SelectAtomicRead.
From Backend Require SelectExternal RootKind PacketRoot RootHelper ColdOrigin RootAtomicRead BufferEntry.
From Backend Require Import Amd64AuditCompiler.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem invoke_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt os} (a : addresses rt (output_lines os)) (mode : routing a) ge lo cut rep c l pc u v K ro arrays base cap x :
  let code := output_lines os in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  let m := lc_mem l in let outer := call_machine c in
  PacketRoot.Generic.ready w md c -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ RootKind.support w md os a mode c ->
  retained_on w md c l u K ro arrays -> lower_on K m ro u base cap -> access_res m x cap 8 Read 8 = Some ok ->
  mapped v = mapped u -> private_change outer u v -> limit outer <= stack v <= stack outer -> stack v mod 16 = 0 ->
  reg64_at v RDI = x -> reg64_at v RSI = base ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt atomic_name]) ->
  (forall t (more : tracked) arr, kept_regs v t caller_saved -> mapped t = mapped v ->
    (forall y, ~ (limit outer - stack_slack <= y < stack v) -> bytes t y = bytes v y) ->
    reg64_at t RAX = atomic_addr m x -> (forall h, K h -> more h) -> (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) ->
    (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
    retained_on w md c l t more ro arr -> home_lower w more m ro t (reg64_at t RDX) (aux_at m x) ->
    run (cut (S pc)) l (S pc) t) -> run false l pc v.
Proof.
  intros code run m outer Ready H Comp Out Heap Root Pass Map Change Range Align Addr Base Reach Here Done.
  assert (Pres : preservation w md c) by (apply ColdOrigin.source_preservation,ColdOrigin.source_entry; now right).
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Pres Heap Map Change) as State.
  assert (Site : SelectRuntime.site outer atomic_name v).
  { split; [exact Range|]. split; [exact Align|]. split; [right; right; right; now left|right; left; exact atomic_partial]. }
  destruct (RootHelper.grant w md a mode c l pc v atomic_name Ready H Comp Out Reach Here eq_refl
    ltac:(discriminate) ltac:(unfold reporter;simpl;intuition discriminate) Site
    (history_at _ _ _ _ _ _ _ _ State) (locks_at _ _ _ _ _ _ _ _ State) ltac:(intros Bad; discriminate)) as [Valid Loan].
  destruct (RootAtomicRead.read_pair _ _ _ _ _ _ _ _ _ _ _ _ _ H Pres Heap Root Pass Map Change (proj2 Range) Addr Base (checked_valid _ _ _ Valid) Loan)
    as (t & more & arr & Call & Keep & Mapped & Bytes & AX & Grow & Handles & Old & Next & New).
  pose proof (SelectExternal.compiled_external md code atomic_name Comp eq_refl) as External.
  eapply routed_line; [exact Here|eapply runtime_here; [exact Here|exact External|reflexivity]| |].
  - exists (Basic (Invoke atomic_name)). split.
    + unfold file_decode. change (local_call _ _) with (label_pc code atomic_name). rewrite External. reflexivity.
    + intros p n r Touch. injection Touch as <- <- <-. left.
      destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
        (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K' & ro' & _ & _ & _ & _ & (Low & _) & _).
      left. pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound |- *.
      fold outer in Low |- *. unfold stack_slack in *. rewrite wrap_small by lia. lia.
  - intro h. pose proof (external_plt a h pc atomic_name v External ltac:(discriminate) ltac:(discriminate)) as Step.
    change (reporter_reason atomic_name) with (@None Semantics.outcome) in Step.
    unfold helper_result,ins0 in Step. rewrite Call in Step. rewrite Step.
    exists l. split; [apply rt_refl|exact (Done t more arr Keep Mapped Bytes AX Grow Handles Old Next New)].
Qed.

(** A loop checks whether the runtime needs its attention before it
    starts another iteration. If the thread flags are clear, it skips
    the call. Otherwise we show that the loop restores the caller's
    [[origin]] after the helper returns. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File
  Amd64Poll Amd64Checks Amd64AuditRegisters Amd64AuditTransfer Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectFile SelectDriver SelectRuntime SelectRuntimePoll SelectRetained SelectStack.
From Backend Require SelectExternal.
From Backend Require Import SelectRouting.
From Backend Require Import SelectPoll Amd64AuditCompiler.
From Backend Require BufferEntry.
Import ListNotations.
From Backend Require RootKind RootSaved PacketRoot PacketTransfer ProviderRoot ColdOrigin ImageOrigin.
From Backend Require Import RootPollHelper RootPollLines.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Theorem poll_edge_by {OutsideStep : OpenIR.effect} {rt os} (a : addresses rt (output_lines os)) (mode : routing a) ge lo cut rep result c inner start l w md
    pc pm rc block tag d u loc origin entry links st K ro arrays :
  let code := output_lines os in let s := call_machine c in let cx := rc_cx rc in let thread := tls s in
  let saved := effective_address (mkAddress RBP (-d)) u in
  let finish := (pc + List.length (rpollcheck cx block tag))%nat in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  lc_mem start = lc_mem l ->
  RootSaved.setup w md c inner -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ RootKind.support w md os a mode c ->
  reaches mode c pc u -> placed_at code pc (rpollcheck cx block tag) ->
  (forall j, (pc < j < finish)%nat -> cut j = false) -> label_pc code (local_label cx block tag "poll") = Some finish ->
  slot cx KThread = Some d ->
  fits_signed S32 (-d) = true -> fits_signed S32 (eight - cx_base cx) = true ->
  BufferEntry.owned c (lc_mem start) u saved 8 Read -> accessible S64 saved u = true ->
  word_at u saved = thread -> thread + thread_state < size_modulus S64 ->
  accessible S8 (thread + thread_state) u = true ->
  chain md (call_machine inner) (lc_callers l) entry u links -> homes pm rc entry st u -> frame rc entry u ->
  retained_on w md c l u K ro arrays -> PacketRoot.backed c u ->
  (poll_clear u thread = false ->
    symbol_address rt (origin_label (cx_name cx) "n") = Some loc /\
    symbol_address rt (origin_label (cx_name cx) "c") = Some origin /\
    forall h, let v := set_reg S64 RSI loc (tested u thread h) in let p := top v + 8 in
    limit s <= stack v <= stack s /\ stack v mod 16 = 0 /\ protected pm rc entry v /\
    rc_framed rc = true /\ top v <> 0 /\
    rooted w K v (reg64_at v RSI) (lc_mem l) /\ effective_address (mkAddress RBP (eight - cx_base cx)) v = p /\
    stack v <= p /\ p + 8 <= stack entry /\ (stack s + 8 <= tls s \/ tls s + 24 <= stack v) /\ accessible S64 p s = true) ->
  (forall v st', reaches mode c finish v -> retained_on w md c l v K ro arrays -> PacketRoot.backed c v ->
    chain md (call_machine inner) (lc_callers l) entry v links -> homes pm rc entry st' v -> frame rc entry v ->
    (st' = st /\ bytes v = bytes u /\ mapped v = mapped u \/ st' = after_poll st v /\
      exists h t, let arg := set_reg S64 RSI loc (tested u thread h) in
        valid_call w poll_helper arg /\ borrows w (PacketTransfer.physical c) poll_helper arg /\
        call_helper rt poll_helper arg = Some t /\ v = restore cx t origin) ->
    exists next, lreachable ge lo start next /\ run (cut finish) next finish v) ->
  run false start pc u.
Proof.
  intros code s cx thread saved finish run Mem Ready H Comp Out Reach Here Inside Target Slot Fit Disp Safe Map Word Range State
    Chain Homes Frame Retained Back Slow Next.
  pose proof (RootSaved.ready _ _ _ _ Ready) as Initial.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Initial))) as Preserve.
  eapply (poll_interval_by a mode ge lo cut rep result c start w md pc cx block tag d u loc origin); try eassumption.
  - intros h _ Arrive. destruct (setup_frame _ _ _ _ _ h thread loc Homes Frame) as (Home & Fr & _).
    apply (Next _ st Arrive); [|exact Back|eapply chain_bytes; [exact Chain|reflexivity]|exact Home|exact Fr|left; repeat split].
    eapply retained_change_by; [exact Preserve|exact Retained|reflexivity|]. intros x _. split; reflexivity.
  - intros Clear. destruct (Slow Clear) as (Normal & Catch & Inputs). split; [exact Normal|]. split; [exact Catch|].
    intros h v At. destruct (Inputs h) as (Bounds & Align & Protect & Framed & NZ & Roots & Address & Low & High & Sep & Access).
    destruct (setup_frame _ _ _ _ _ h thread loc Homes Frame) as (_ & _ & Home & Fr).
    assert (Call : nth_error code (pc+4)%nat = Some (ins0 "call" [plt poll_helper])).
    { apply Here. unfold rpollcheck, slot_load, with_slot. rewrite Slot. reflexivity. }
    assert (Keep : retained_on w md c l v K ro arrays).
    { eapply retained_change_by; [exact Preserve|exact Retained|reflexivity|]. intros x _. split; reflexivity. }
    destruct (slow_poll_by a mode w md c inner _ _ _ _ _ _ _ _ _ _ v origin Ready H Comp Out At Call Bounds Align
      (chain_bytes _ _ _ _ _ _ v Chain eq_refl) Protect Framed NZ Home Fr Keep Roots Back Address Low High Sep Access) as (Valid & Loan & Return).
    split; [exact Valid|]. split.
    { left. destruct (RootSaved.limits _ _ _ _ Ready) as (Floor & _).
      pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound.
      change (limit s <= stack v <= stack s) in Bounds.
      change (0 <= limit s - stack_slack) in Floor.
      fold s. unfold stack_slack in *. rewrite (wrap_small S64 (stack v - 8)) by lia. lia. }
    intros t E p. destruct (Return t E) as (Eq & WriteOK & Access' & Ret & Maps & Chain' & Home' & Fr').
    unfold p. fold cx in Eq. rewrite Eq. split; [now rewrite Mem|]. split; [exact Access'|]. intro Arrive.
    eapply Next; [exact Arrive|exact Ret|exact Maps|exact Chain'|exact Home'|exact Fr'|].
    right. split; [reflexivity|]. exists h, t. split; [exact Valid|]. split; [exact Loan|]. split; [exact E|reflexivity].
Qed.

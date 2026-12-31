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
From Backend Require Import SelectPoll.
From Backend Require BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Edge.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (result : function_call -> procedure_exit -> machine -> Semantics.outcome -> Memory.mem -> Prop)
  (c : function_call) (l : lconfig).
Let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c.

(** Each line extends the same machine prefix. In particular the
    runtime can require a reachable call even when the preceding test
    leaves some flags undefined. *)
Lemma advance_by pc u op suf args i :
  let line := Ins op suf args in
  reaches mode c pc u -> nth_error code pc = Some line -> stays mode line u ->
  file_decode code line = Some (Basic i) -> is_ret line = false ->
  (forall p n r, attempted (Basic i) u = Some (p,n,r) -> BufferEntry.owned c (lc_mem l) u p n r) ->
  (forall h, exists dst j v, audit_step rt h i u = Some (Continue dst,v) /\
    next_pc code pc dst = Some j /\ (reaches mode c j v ->
      exists next, lreachable ge lo l next /\ run (cut j) next j v)) ->
  run false l pc u.
Proof.
  intros line Reach Here Local Decode Ret Safe Next.
  eapply routed_line; [exact Here|exact Local|exists (Basic i); split; [exact Decode|intros; left; now apply Safe]|].
  intro h. destruct (Next h) as (dst & j & v & Step & Target & Rest).
  assert (Go : file_step a h pc line u = Some (Go j,v)).
  { unfold file_decode in Decode. destruct (local_call code line) eqn:Call; [discriminate|].
    destruct (extra_decode line) eqn:Extra; [discriminate|].
    destruct (audit_decode (helper_form line)) eqn:Op; [|discriminate]. injection Decode as E. subst o.
    rewrite ordinary_step; try assumption; rewrite (audit_decode_sound _ _ _ _ _ Op), Step; [|discriminate].
    unfold advance_file. now rewrite Target. }
  unfold line in Go. rewrite Go. apply Rest.
  eapply reach_step; [eassumption|eassumption|exact Local|eassumption].
Qed.

Local Ltac at_line k := let H := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as H; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in H; exact H.

(** The located machine loses scratch homes as it enters the target.
    Both continuations can take that step once the machine knows which
    values the helper left in those homes. *)
Theorem poll_interval_by w md pc cx block tag d u loc origin :
  let thread := tls (call_machine c) in
  let saved := effective_address (mkAddress RBP (-d)) u in
  let done := local_label cx block tag "poll" in
  let finish := (pc + List.length (rpollcheck cx block tag))%nat in
  honest w rt -> reaches mode c pc u -> placed_at code pc (rpollcheck cx block tag) ->
  (forall j, (pc < j < finish)%nat -> cut j = false) -> label_pc code done = Some finish ->
  compiles_to_amd64 md code -> slot cx KThread = Some d ->
  fits_signed S32 (-d) = true -> fits_signed S32 (eight - cx_base cx) = true ->
  BufferEntry.owned c (lc_mem l) u saved 8 Read -> accessible S64 saved u = true ->
  word_at u saved = thread -> thread + thread_state < size_modulus S64 ->
  accessible S8 (thread + thread_state) u = true ->
  (forall h, poll_clear u thread = true -> reaches mode c finish (tested u thread h) ->
    exists next, lreachable ge lo l next /\ run (cut finish) next finish (tested u thread h)) ->
  (poll_clear u thread = false ->
    symbol_address rt (origin_label (cx_name cx) "n") = Some loc /\
    symbol_address rt (origin_label (cx_name cx) "c") = Some origin /\
    forall h, let v := set_reg S64 RSI loc (tested u thread h) in
    reaches mode c (pc+4)%nat v -> valid_call w poll_helper v /\
    BufferEntry.owned c (lc_mem l) v (wrap S64 (stack v - 8)) 8 Write /\
    forall t, call_helper rt poll_helper v = Some t ->
      let p := effective_address (mkAddress RBP (eight - cx_base cx)) t in
      BufferEntry.owned c (lc_mem l) (set_reg S64 RAX origin t) p 8 Write /\
      accessible S64 p t = true /\ (reaches mode c finish (restore cx t origin) ->
        exists next, lreachable ge lo l next /\ run (cut finish) next finish (restore cx t origin))) ->
  run false l pc u.
Proof.
  intros thread saved done finish Honest Reach Here Inside Target Comp Slot Fit Disp Safe Map Word Range State Fast Slow.
  pose proof (SelectExternal.compiled_external md code poll_helper Comp eq_refl) as External.
  unfold finish, rpollcheck, slot_load, with_slot in *. rewrite Slot in Here, Inside, Target, Fast, Slow.
  cbn [app origin_store List.length] in Here, Inside, Target, Fast, Slow.
  replace (pc + 8)%nat with (S (S (S (S (S (S (S (S pc)))))))) in * by lia.
  eapply advance_by with (i:=Ordinary (ILoad S64 (mkAddress RBP (-d)) RDI));
    [exact Reach|at_line 0%nat|apply ordinary_here; discriminate|exact (f_equal (option_map Basic) (decode_stack_load d "rdi" RDI Fit eq_refl))|reflexivity| |].
  - intros p n r E. injection E as <- <- <-. exact Safe.
  - intro h0. exists None, (S pc), (set_reg S64 RDI thread u). split.
    { cbn [audit_step Amd64Step.step]. fold saved. rewrite Map. unfold word_at in Word. now rewrite Word. }
    split; [reflexivity|]. intros R1. exists l. split; [apply rt_refl|rewrite Inside by lia].
    assert (Addr : effective_address (mkAddress RDI thread_state) (set_reg S64 RDI thread u) = thread + thread_state).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite get_set_reg_same by easy.
      assert (Bounds : 0 <= thread < size_modulus S64) by (unfold thread, tls, get_reg; apply wrap_range).
      rewrite (wrap_small S64 thread Bounds). apply wrap_small. unfold thread_state in *. lia. }
    eapply advance_by with (i:=TestByte 14 (mkAddress RDI thread_state)); [exact R1|at_line 1%nat|apply ordinary_here; discriminate|reflexivity|reflexivity| |].
    { intros p n r E. injection E as <- <- <-. rewrite Addr. right. left. unfold thread, thread_state. split; [lia|]. split; [lia|discriminate]. }
    intro h. exists None, (S (S pc)), (tested u thread h). split.
    { cbn [audit_step]. rewrite Addr. change (accessible S8 _ _) with (accessible S8 (thread + thread_state) u). rewrite State. reflexivity. }
    split; [reflexivity|]. intros R2. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Jump (Some CondE) done); [exact R2|at_line 2%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h2. cbn [audit_step]. change (condition_holds _ _) with (poll_clear u thread).
    destruct (poll_clear u thread) eqn:Clear.
    { do 3 eexists. split; [reflexivity|]. split; [exact Target|]. apply Fast. reflexivity. }
    destruct (Slow eq_refl) as (Normal & Catch & Call).
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. intros R3. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Rip (origin_label (cx_name cx) "n") RSI); [exact R3|at_line 3%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h3. cbn [audit_step]. rewrite Normal. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intros R4. exists l. split; [apply rt_refl|rewrite Inside by lia].
    specialize (Call h). rewrite !Nat.add_succ_r, Nat.add_0_r in Call. destruct (Call R4) as (Valid & SlotOK & Return).
    destruct (poll_returns _ _ Honest _ Valid) as [t E]. destruct (Return t E) as (WriteOK & Access & Resume).
    eapply advance_by with (i:=Invoke poll_helper); [exact R4|at_line 4%nat|eapply runtime_here; [at_line 4%nat|exact External|reflexivity]| |reflexivity| |].
    { unfold file_decode. change (local_call _ _) with (label_pc code poll_helper). rewrite External. reflexivity. }
    { intros p n r Touch. injection Touch as <- <- <-. exact SlotOK. }
    intro h4. cbn [audit_step]. rewrite E. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intros R5. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Rip (origin_label (cx_name cx) "c") RAX); [exact R5|at_line 5%nat|apply ordinary_here; discriminate|reflexivity|reflexivity|discriminate|].
    intro h5. cbn [audit_step]. rewrite Catch. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    intros R6. exists l. split; [apply rt_refl|rewrite Inside by lia].
    eapply advance_by with (i:=Ordinary (IStore S64 RAX (mkAddress RBP (eight - cx_base cx))));
      [exact R6|at_line 6%nat|apply ordinary_here; discriminate| |reflexivity| |].
    { replace (eight - cx_base cx) with (- (cx_base cx - eight)) in * by lia.
      exact (f_equal (option_map Basic) (decode_stack_store _ "rax" RAX Disp eq_refl)). }
    { intros p n r Eq. injection Eq as <- <- <-. exact WriteOK. }
    intro h6. exists None, (S (S (S (S (S (S (S pc))))))), (restore cx t origin). split.
    { cbn [audit_step Amd64Step.step]. rewrite get_set_reg_same by easy.
      change (accessible _ _ _) with (accessible S64 (effective_address (mkAddress RBP (eight - cx_base cx)) t) t).
      rewrite Access. reflexivity. }
    split; [reflexivity|]. intros Arrive.
    assert (Label : nth_error code (S (S (S (S (S (S (S pc))))))) = Some (label done)) by (at_line 7%nat).
    destruct (Resume (reach_label mode c _ _ _ Arrive Label)) as (next & Path & Continue).
    exists next. split; [exact Path|]. rewrite Inside by lia. eapply routed_skip; eassumption.
Qed.
End Edge.

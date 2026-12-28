(** All the remaining stores refer to one of
    the two words used at the start of the trip.
    We show that both addresses and the value
    survive these stores. We then apply the
    native countdown proof to the whole call. *)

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
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64CopyStart Amd64CountedNative Amd64FipStoreExit Amd64Overlay Amd64RelayFuse
  Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard
  Amd64RelayPositions Amd64RelayPrepared Amd64RelayStart Amd64BufferImage
  Amd64EmitSpan Amd64BufferGuard Amd64PatchBody Amd64PatchCode Amd64Access Amd64NativeHeap
  Amd64TwinValid Amd64RelayPermission Amd64RelayCaller Amd64RelayBranch Amd64MoveRegisters
  Regs Amd64AllocatedHome Amd64EmitLinear Amd64EmitReuse Amd64MovesIR Amd64CopyTrips Amd64RelayData Amd64CopyPoll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma relay_mapped w d ws :
  move_mapped w relay_fetch -> move_mapped w (relay_send d) ->
  Forall (move_mapped w) (relay_moves d ws).
Proof.
  intros Source Target. constructor; [exact Source|]. constructor; [exact Target|].
  induction ws as [|[] ws IH]; [constructor|constructor|constructor]; assumption.
Qed.

Lemma relay_base_address w d to v :
  -2147483648 <= d <= 2147483647 -> relay_inv w d ->
  relay_bases false d w v ->
  get_reg S64 (home_register (relay_home to)) v = move_address w (relay_move d to).
Proof.
  intros Fits Grant [Base Sum]. destruct to.
  - change (get_reg S64 RBX v = buffer_base w + 0). now rewrite Z.add_0_r.
  - exact (eq_trans (Sum eq_refl) (relay_shift_ok w d Fits Grant)).
Qed.

Lemma relay_store_native rt hs code tick pc track w d to st v :
  -2147483648 <= d <= 2147483647 -> relay_inv w d ->
  let m := relay_move d to in
  placed code pc (relay_lines to) -> move_mapped w m ->
  relay_bases false d w v -> word_state track w HR10 st v ->
  exists t, walk rt hs code tick pc v [move_event w m] (S (S tick)) (S (S pc)) t /\
    other_regs HR10 v t /\
    word_state track w HR10 (move_at (buffer_base w) st m) t.
Proof.
  intros Fits Grant m (Lea & Data & _) Mapped Bases State.
  pose proof (relay_base_address w d to v Fits Grant Bases) as Base. fold m in Base.
  assert (Range : 0 <= move_address w m + 0 < size_modulus S64).
  { rewrite Z.add_0_r, <- Base. apply get_reg_range. }
  pose proof (home_offset rt hs code tick pc _ v (relay_home to) 0 Lea ltac:(lia) Range Base) as First.
  rewrite Z.add_0_r in First.
  set (u := set_reg S64 RAX (move_address w m) v).
  assert (Addr : get_reg S64 RAX u = move_address w m).
  { unfold u. rewrite get_set_reg_same by reflexivity. apply wrap_small. lia. }
  assert (Regs : other_regs HR10 v u).
  { intros r Other _. now apply get_set_reg_other. }
  assert (Ready : word_state track w HR10 st u).
  { split; [exact (proj1 State)|]. intro Track.
    destruct (proj2 State Track) as [Value Image].
    split; [|exact Image]. unfold u. now rewrite get_set_reg_other by discriminate. }
  destruct (walk_data rt hs code (S tick) (S pc) track w HR10 st u m
    Data Ready Addr Mapped ltac:(discriminate)) as (t & Send & After & More & _).
  exists t. exact (conj (walk_before First Send) (conj (other_regs_then _ _ _ _ Regs More) After)).
Qed.

Lemma relay_more_native rt hs code tick pc track w d ws st v :
  -2147483648 <= d <= 2147483647 -> relay_inv w d ->
  let ms := map (relay_move d) ws in
  placed code pc (flat_map relay_lines ws) -> Forall (move_mapped w) ms ->
  relay_bases false d w v -> word_state track w HR10 st v ->
  exists k t, walk rt hs code tick pc v (map (move_event w) ms) k
      (pc + List.length (flat_map relay_lines ws)) t /\
    other_regs HR10 v t /\
    word_state track w HR10 (move_all (buffer_base w) st ms) t.
Proof.
  intros Fits Grant. revert tick pc st v.
  induction ws as [|to ws IH]; intros tick pc st v ms At Mapped Bases State.
  - exists tick,v. cbn [map flat_map List.length].
    rewrite Nat.add_0_r. split; [constructor|]. split; [now intros r _ _|exact State].
  - apply Forall_cons_iff in Mapped as (Mapped & More).
    cbn [flat_map] in At. apply placed_append in At as (First & Later).
    destruct (relay_store_native rt hs code tick pc track w d to st v Fits Grant First Mapped
      Bases State) as (u & Start & Kept & Ready).
    rewrite Nat.add_comm in Later.
    destruct (IH (S (S tick)) _ _ _ Later More (keep_bases _ _ _ _ _ Bases Kept) Ready)
      as (k & t & Path & Last & After).
    exists k,t. split; [|exact (conj (other_regs_then _ _ _ _ Kept Last) After)].
    cbn [flat_map]. rewrite length_app, Nat.add_assoc, (Nat.add_comm pc).
    exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path).
Qed.


(** ## Iterating the trip

    The count and memory can be different
    on each visit. The checker establishes
    the same two target addresses each time.
    No extra store can fault once the two
    initial operands are mapped. *)

Theorem relay_native_trip inline d side ws w rt hs :
  checked_relay inline d side ws w rt -> relay_inv w d ->
  move_mapped w relay_fetch -> move_mapped w (relay_send d) ->
  native_trip (relay_site inline d side ws) w rt hs
    (map (move_event w) (relay_moves d ws))
    (fun m => moved_memory (buffer_base w) m (relay_moves d ws)).
Proof.
  intros Checked Grant Source Target tick v track m Seen Image.
  destruct (relay_pair_native _ _ _ _ _ _ _ _ _ _ _ Checked Seen Grant Source Target Image)
    as (k & u & First & Count & State & Bases).
  destruct inline.
  - destruct (checked_fold _ _ _ _ _ _ Checked eq_refl) as [_ ->].
    exists k,u. split; [|exact (conj Count (fun H => proj2 (proj2 State H)))].
    cbn [relay_site counted_turn]. unfold relay_turn_pc.
    cbn [flat_map List.length]. now rewrite Nat.add_0_r.
  - pose proof (Forall_inv_tail (Forall_inv_tail (relay_mapped w d ws Source Target))) as Mapped.
    destruct (relay_more_native rt hs _ k _ _ _ _ _ _ _ (checked_offset _ _ _ _ _ _ Checked)
      Grant (relay_extra_position false d side ws) Mapped Bases State)
      as (j & t & Tail & Kept & After).
    exists j,t. split; [exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ First Tail)|].
    split; [|exact (fun H => proj2 (proj2 After H))].
    exact (eq_trans (Kept R12 ltac:(discriminate) ltac:(discriminate)) Count).
Qed.

Definition relay_resumes := counted_resumes relay_bounds.
Definition relay_returned := counted_returned relay_bounds.

Theorem run_relay_mapped inline d side ws w rt hs :
  let body := relay_moves d ws in
  checked_relay inline d side ws w rt -> copy_linked rt -> relay_inv w d ->
  move_mapped w relay_fetch -> move_mapped w (relay_send d) ->
  ((1 < copy_trips w)%nat -> relay_resumes w rt) ->
  relay_returned (relay_listing inline d side ws) w rt hs (copy_after w body)
    (copy_events w body (copy_trips w)).
Proof.
  intros body Checked Linked Grant Source Target Resume.
  refine (run_counted_mapped (relay_site inline d side ws) w rt hs
    (map (move_event w) body) (fun m => moved_memory (buffer_base w) m body)
    (counted_relay _ _ _ _ _ _ Checked) Linked _
    (relay_native_trip _ _ _ _ _ _ hs Checked Grant Source Target) Resume).
  exists 19%nat. exact (relay_enter _ _ _ _ _ _ hs Checked Linked).
Qed.

(** Once the first guard succeeds, the native
    load can still encounter an unmapped byte.
    If the word is mapped we follow it through
    the load and the second guard. The trace
    already contains one read on both branches
    of that guard. *)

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
  Regs Amd64AllocatedHome Amd64EmitLinear Amd64EmitReuse Amd64MovesIR Amd64CopyTrips.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_fetch := Move Read 0.
Definition relay_send d := Move Write d.
Definition relay_fetched w m := move_at (buffer_base w) (BufferState m 0) relay_fetch.

Lemma fetch_address w : move_address w relay_fetch = buffer_base w.
Proof. unfold move_address, relay_fetch. cbn [displacement]. apply Z.add_0_r. Qed.

Lemma fetch_cells w :
  well_placed relay_bounds w -> relay_check_read w = Some ok ->
  load_cells w relay_fetch.
Proof.
  intros Layout Load _ i Range. rewrite fetch_address.
  exact (relay_read_cells w Layout Load i Range).
Qed.

Lemma relay_load_native inline d side ws w rt hs tick v (track : Prop) m :
  checked_relay inline d side ws w rt -> relay_seen inline d side ws w rt hs tick 26 v ->
  relay_check_read w = Some ok -> move_mapped w relay_fetch ->
  (track -> payload_image w m v) ->
  exists k t, walk rt hs (relay_listing inline d side ws) tick 26 v
      [move_event w relay_fetch] k 38 t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R12 v /\
    word_state track w HR10 (relay_fetched w m) t.
Proof.
  intros Checked Seen Load Mapped Image.
  assert (Pass : access_decision (relay_check_read w) = Some true) by now rewrite Load.
  destruct (relay_read_branch _ _ _ _ _ _ _ _ _ _ Checked Seen Pass)
    as (j & u & Test & Bytes & Count & Addr & Root).
  assert (Map : mapped u = mapped (initial w)).
  { exact (prepared_map _ _ _ _ _ _ _ _ _ (relay_prepared _ _ _ _ _ _ Checked)
      (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Test Seen)). }
  set (seed := BufferState m (get_reg S64 R10 u)).
  assert (State : word_state track w HR10 seed u).
  { split; [exact Map|]. intro Track. split.
    - symmetry. apply wrap_small, get_reg_range.
    - exact (image_kept _ _ _ _ (Image Track) Bytes). }
  destruct (relay_guard_positions inline d side ws) as (_ & Here & _).
  rewrite <- fetch_address in Addr.
  destruct (walk_data rt hs _ j 37 track w HR10 seed u relay_fetch Here State Addr
    Mapped (fetch_cells w (relay_objects _ _ _ _ _ _ Checked) Load))
    as (t & ReadWord & After & Regs & Same).
  exists (S j),t. split; [exact (walk_before Test ReadWord)|]. split.
  - intros x Cell. rewrite (Same eq_refl). now apply Bytes.
  - split; [|exact After]. now rewrite (Regs R12 ltac:(discriminate) ltac:(discriminate)).
Qed.

Theorem relay_to_store inline d side ws w rt hs tick v (track : Prop) m pass :
  checked_relay inline d side ws w rt -> relay_seen inline d side ws w rt hs tick 26 v ->
  relay_check_read w = Some ok -> move_mapped w relay_fetch ->
  (track -> payload_image w m v) -> access_decision (relay_check_write w d) = Some pass ->
  exists k t, walk rt hs (relay_listing inline d side ws) tick 26 v
      [move_event w relay_fetch] k (after_send inline side ws pass) t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R12 v /\
    word_state track w HR10 (relay_fetched w m) t /\
    relay_bases inline d w t /\ test_arguments w (raw_address (buffer_base w) d) t.
Proof.
  intros Checked Seen Load Mapped Image Decision.
  destruct (relay_load_native _ _ _ _ _ _ _ _ _ _ _ Checked Seen Load Mapped Image)
    as (j & u & First & Same & Count & State).
  destruct (relay_write_branch _ _ _ _ _ _ _ _ _ _ Checked
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ First Seen) Decision)
    as (k & t & Second & Bytes & Keep & Word & Bases & Args).
  pose proof (walk_after First Second) as Path.
  exists k,t. split; [exact Path|].
  split; [exact (payload_then _ _ _ _ Same Bytes)|]. split; [congruence|].
  split; [|exact (conj Bases Args)]. split.
  - exact (prepared_map _ _ _ _ _ _ _ _ _ (relay_prepared _ _ _ _ _ _ Checked)
      (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Path Seen)).
  - intro Track. destruct (proj2 State Track) as [Value Picture].
    split; [exact (eq_trans Word Value)|exact (image_kept _ _ _ _ Picture Bytes)].
Qed.


(** ## The first store

    A successful write proves that the modular
    address equals the mathematical sum. It
    also leaves both base registers available
    for later stores. *)

Lemma keep_bases inline d w u t :
  relay_bases inline d w u -> other_regs HR10 u t -> relay_bases inline d w t.
Proof.
  intros [Base Sum] Regs. split.
  - now rewrite (Regs RBX ltac:(discriminate) ltac:(discriminate)).
  - intro Else. rewrite (Regs R11 ltac:(discriminate) ltac:(discriminate)). now apply Sum.
Qed.

Definition relay_pair_state w d m :=
  move_at (buffer_base w) (relay_fetched w m) (relay_send d).

Lemma relay_pair_native inline d side ws w rt hs tick v (track : Prop) m :
  checked_relay inline d side ws w rt -> relay_seen inline d side ws w rt hs tick 26 v ->
  relay_inv w d -> move_mapped w relay_fetch -> move_mapped w (relay_send d) ->
  (track -> payload_image w m v) ->
  exists k t, walk rt hs (relay_listing inline d side ws) tick 26 v
      [move_event w relay_fetch;move_event w (relay_send d)] k (S (send_pc inline side)) t /\
    get_reg S64 R12 t = get_reg S64 R12 v /\
    word_state track w HR10 (relay_pair_state w d m) t /\ relay_bases inline d w t.
Proof.
  intros Checked Seen Grant Source Target Image.
  assert (Pass : access_decision (relay_check_write w d) = Some true).
  { unfold relay_check_write. now rewrite (relay_store_ok _ _ _ Grant). }
  destruct (relay_to_store _ _ _ _ _ _ _ _ _ _ _ _ Checked Seen
    (relay_load_ok _ _ _ Grant) Source Image Pass)
    as (k & u & Test & _ & Count & State & Bases & Addr & Root).
  destruct (relay_guard_positions inline d side ws) as (_ & _ & _ & Here).
  rewrite (relay_shift_ok w d (checked_offset _ _ _ _ _ _ Checked) Grant) in Addr.
  destruct (walk_data rt hs _ k _ track w HR10 _ u (relay_send d)
    Here State Addr Target ltac:(discriminate)) as (t & Send & After & Regs & _).
  exists (S k),t. split; [exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Test Send)|].
  split; [|exact (conj After (keep_bases _ _ _ _ _ Bases Regs))].
  now rewrite (Regs R12 ltac:(discriminate) ltac:(discriminate)).
Qed.

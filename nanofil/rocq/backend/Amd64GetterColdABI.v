(** We prove the calling convention of a cold
    [[getter]]. The runtime can change memory when
    it initializes a global or runs a callback. The
    ABI argument needs two preserved stack words
    and the callee-saved registers.

    We place no condition here on publication in
    the cache. In particular, reentrant initialization
    may return without publishing anything. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditTransfer Amd64AuditRegisters Amd64FipPush
  Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCold
  Amd64GetterColdPath Amd64GetterColdVisit.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The helper contract

    The getter pushes RBX just below the return
    address. The two helpers must leave these
    words and the stack pointer unchanged whenever
    they return. *)

Record helper_frame v t : Prop := {
  helper_saved : kept_regs v t caller_saved;
  helper_slots : forall x, get_reg S64 RSP v <= x < get_reg S64 RSP v + 16 ->
    bytes t x = bytes v x
}.

Definition init_helpers rt gp base s :=
  (forall h t, call_helper rt begin_name (init_arguments gp base s h) = Some t ->
     helper_frame (init_arguments gp base s h) t) /\
  (forall t h u, began rt gp base s t -> init_completed t = false ->
     call_helper rt end_name (finish_arguments t h) = Some u ->
     helper_frame (finish_arguments t h) u).

Definition seen_registers := RSP :: RBX :: caller_saved.

Record slow_frame s t : Prop := {
  frame_pointer : get_reg S64 RSP t = push_at s;
  frame_thread : get_reg S64 RBX t = get_reg S64 RDI s;
  frame_saved : kept_regs s t seen_registers;
  frame_slots : forall x, push_at s <= x < push_at s + 16 ->
    bytes t x = bytes (pushed s (get_reg S64 RBX s)) x
}.

Lemma frame_trans s v t :
  slow_frame s v -> helper_frame v t -> slow_frame s t.
Proof.
  intros [Stack Thread Saved Slots] [Regs Keep]. constructor.
  - rewrite Regs; [exact Stack|]. cbn [caller_saved In]. intuition discriminate.
  - rewrite Regs; [exact Thread|]. cbn [caller_saved In]. intuition discriminate.
  - intros r Other. rewrite Regs; [now apply Saved|].
    intro Caller. apply Other. right. now right.
  - intros x Span. rewrite Keep; [now apply Slots|now rewrite Stack].
Qed.

Lemma init_frame s h gp base :
  slow_frame s (init_arguments gp base s h).
Proof.
  constructor.
  - unfold init_arguments, cache_argument, saved_thread, saved_rbx, pushed.
    rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    unfold push_at. apply wrap_wrap.
  - unfold init_arguments, cache_argument, saved_thread.
    rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    apply wrap_small, get_reg_range.
  - intros r Other. destruct r; try reflexivity;
      exfalso; apply Other; cbn [seen_registers caller_saved In]; tauto.
  - intros x Bound. reflexivity.
Qed.

Lemma frame_test s t h :
  slow_frame s t -> slow_frame s (init_test h t).
Proof.
  intros [Stack Thread Saved Slots]. constructor; try assumption.
Qed.

Lemma frame_end s t h :
  slow_frame s t -> slow_frame s (finish_arguments t h).
Proof.
  intros [Stack Thread Saved Slots]. constructor; try assumption.
  intros r Other. unfold finish_arguments. rewrite get_set_reg_other.
  - exact (Saved _ Other).
  - intros ->. apply Other. cbn [seen_registers caller_saved In]. tauto.
Qed.

Lemma began_frame rt gp base s t :
  init_helpers rt gp base s -> began rt gp base s t -> slow_frame s t.
Proof.
  intros [First _] [_ [h Done]]. exact (frame_trans _ _ _ (init_frame _ _ _ _) (First _ _ Done)).
Qed.

Lemma initialized_frame rt gp base s t :
  init_helpers rt gp base s -> initialized rt gp base s t -> slow_frame s t.
Proof.
  intros Helpers Ready. destruct Ready as [t h First _|u (t & h & First & Test & End)].
  - apply frame_test. exact (began_frame _ _ _ _ _ Helpers First).
  - eapply frame_trans; [|exact (proj2 Helpers _ _ _ First Test End)].
    apply frame_end. exact (began_frame _ _ _ _ _ Helpers First).
Qed.

(** ## Restoring the two words

    We recover the saved value of RBX from the
    first word and the original return address
    from the second. The stack must have room for
    the push below the return word. *)

Lemma save_below s :
  8 <= get_reg S64 RSP s -> push_at s + 8 = get_reg S64 RSP s.
Proof.
  intro Space. pose proof (get_reg_range S64 RSP s).
  unfold push_at. rewrite wrap_small by lia. lia.
Qed.

Lemma restore_words s t :
  8 <= get_reg S64 RSP s -> slow_frame s t ->
  stack_word t = get_reg S64 RBX s /\
  get_reg S64 RSP (restore_rbx t) = get_reg S64 RSP s /\
  stack_word (restore_rbx t) = stack_word s.
Proof.
  intros Space [Stack Thread Saved Slots].
  pose proof (save_below s Space) as At.
  assert (Restored : get_reg S64 RSP (restore_rbx t) = get_reg S64 RSP s).
  { unfold restore_rbx. rewrite get_set_reg_same by reflexivity. rewrite Stack, At.
    apply wrap_small, get_reg_range. }
  split.
  - unfold stack_word. rewrite Stack.
    transitivity (read_at S64 (bytes (pushed s (get_reg S64 RBX s))) (push_at s)).
    + apply read_at_agree. intros i Range. apply Slots. cbn in Range. lia.
    + rewrite push_read. apply wrap_small, get_reg_range.
  - split; [exact Restored|]. unfold stack_word. rewrite Restored.
    transitivity (read_at S64 (bytes (pushed s (get_reg S64 RBX s))) (get_reg S64 RSP s)).
    + apply read_at_agree. intros i Range. apply Slots. cbn in Range. lia.
    + unfold pushed. cbn [set_reg set_bytes bytes]. apply read_write_at_apart.
      right. cbn. lia.
Qed.

Lemma restore_registers s t base :
  8 <= get_reg S64 RSP s -> slow_frame s t ->
  kept_regs s (slow_return base t) (RSP :: caller_saved).
Proof.
  intros Space Frame r Other.
  destruct (restore_words _ _ Space Frame) as (Saved & Stack & Addr).
  assert (r <> RSP) by (intro Eq; apply Other; left; congruence).
  assert (r <> RAX) by (intro Eq; apply Other; right; left; congruence).
  assert (r <> RDX) by (intro Eq; apply Other; right; right; right; left; congruence).
  unfold slow_return, result_pair, result_address, restore_rbx.
  rewrite !get_set_reg_other by assumption.
  destruct (gpr_eqb r RBX) eqn:Same.
  - apply gpr_eqb_eq in Same as ->. rewrite get_set_reg_same by reflexivity.
    rewrite Saved. apply wrap_small, get_reg_range.
  - assert (r <> RBX) by (intros ->; discriminate).
    rewrite get_set_reg_other by assumption. apply (frame_saved _ _ Frame).
    intros [Eq|[Eq|Caller]]; try congruence. apply Other. now right.
Qed.

Theorem cold_abi file d start rt gp base s link height target t :
  local_entry file d start -> cold_cache d rt gp base s ->
  8 <= get_reg S64 RSP s -> init_helpers rt gp base s ->
  execution file rt link height (local_getter d) s target t ->
  target = stack_word s /\
  get_reg S64 RSP t = wrap S64 (get_reg S64 RSP s + 8) /\
  kept_regs s t (RSP :: caller_saved) /\
  get_reg S64 RAX t = base /\ get_reg S64 RDX t = base.
Proof.
  intros Found Cold Space Helpers Done. destruct height; [contradiction|].
  destruct (cold_finishes Found Cold _ _ Done) as (u & Ready & _ & _ & Address & ->).
  pose proof (initialized_frame _ _ _ _ _ Helpers Ready) as Frame.
  destruct (restore_words _ _ Space Frame) as (Saved & Stack & Addr).
  split; [congruence|]. split.
  - unfold slow_return. rewrite get_set_reg_same by reflexivity. now rewrite Stack.
  - split; [exact (restore_registers _ _ _ Space Frame)|].
    exact (slow_pair _ _ (cold_object_range _ _ _ _ _ Cold)).
Qed.

Corollary cold_resumes file d start rt gp base v address link height target t :
  local_entry file d start -> cold_cache d rt gp base (pushed v address) ->
  16 <= get_reg S64 RSP v -> init_helpers rt gp base (pushed v address) ->
  execution file rt link height (local_getter d) (pushed v address) target t ->
  target = wrap S64 address /\ kept_regs v t caller_saved /\
  get_reg S64 RAX t = base /\ get_reg S64 RDX t = base.
Proof.
  intros Found Cold Space Helpers Done.
  assert (SP : get_reg S64 RSP (pushed v address) = push_at v).
  { unfold pushed. rewrite get_set_reg_same by reflexivity. unfold push_at. apply wrap_wrap. }
  pose proof (save_below v ltac:(lia)) as Shift.
  destruct (cold_abi _ _ _ _ _ _ _ _ _ _ _ Found Cold ltac:(lia) Helpers Done)
    as (Target & Stack & Kept & Values).
  unfold stack_word in Target. rewrite SP, push_read in Target. split; [exact Target|].
  split; [|exact Values]. intros r Other. destruct (gpr_eqb r RSP) eqn:Test.
  - apply gpr_eqb_eq in Test as ->. rewrite Stack, SP, Shift. apply wrap_small, get_reg_range.
  - assert (r <> RSP) by (intros ->; discriminate). rewrite Kept.
    + unfold pushed. rewrite get_set_reg_other by assumption. reflexivity.
    + intros [Eq|Caller]; congruence.
Qed.

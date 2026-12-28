(** We connect a cold [[getter]] call to the
    register and spill facts that the caller uses
    after the call. We derive the address and
    lower bound from the machine instructions.
    The runtime must preserve the tracked slots,
    headers and protected objects.

    The caller forgets all outstanding checks and
    volatile registers before learning the new
    pointer. The cache can still be empty after
    a recursive initialization. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditState Amd64AuditClaims Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64FipStack Amd64FipPush Amd64FipFacts
  Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCache Amd64GetterLeaf Amd64GetterCall
  Amd64GetterWorld Amd64GetterCold Amd64GetterColdPath Amd64GetterColdVisit
  Amd64GetterColdABI Amd64GetterColdMemory.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Protecting the cache and the live slots

    The cache precedes or follows the entire
    stack reservation. The direct call therefore
    cannot overwrite either word as it pushes its
    own continuation. *)

Lemma push_cold area a n w d rt gp base v address :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  separate_cache area gp -> cold_cache d rt gp base v ->
  cold_cache d rt gp base (pushed v address).
Proof.
  intros [Layout _] Ready Apart [G O R B M N L U].
  destruct (push_location _ _ _ _ _ Layout Ready) as (_ & Low & High & _).
  unfold separate_cache in Apart. constructor; try assumption.
  - rewrite <- L. apply read_at_agree. intros i Range. apply push_outside. cbn in Range. lia.
  - rewrite <- U. apply read_at_agree. intros i Range. apply push_outside. cbn in Range. lia.
Qed.

Lemma cold_after_sound area a w k v t :
  rooted_facts area a w k v -> caller_effect area a w k v t ->
  kept_regs v t caller_saved ->
  get_reg S64 RAX t = root_word w RAX -> get_reg S64 RDX t = root_word w RAX ->
  rooted_facts area a w (getter_after (stack_depth a) k) t.
Proof.
  intros [(Before & Known & Inside & _) Older] [Effect Bytes] Saved Left Right.
  assert (Kept : holds (initial w) t (words (after_call (stack_depth a) k))).
  { apply forget_sound with (v:=v); [|exact Saved|].
    - constructor; [exact (holds_reg _ _ _ Known)|].
      intros d o Valid. exact (holds_slot _ _ _ Known _ _ (proj1 (live_slot _ _ _ _ Valid))).
    - intros d o Valid i Bound. apply Bytes. right. exists d,o,i. auto. }
  split.
  - split; [eapply preserves_trans; eassumption|]. split.
    + exact (getter_reg _ _ _ _ (getter_reg _ _ _ _ Kept Left) Right).
    + split; [|constructor]. intros d o Valid.
      exact (Inside _ _ (proj1 (live_slot _ _ _ _ Valid))).
  - intros x Span. rewrite (Bytes x (or_introl Span)). now apply Older.
Qed.

(** ## A verified return edge

    We need no publication assumption for the
    first row after the call. The checker knows
    the logical root, and the getter supplies both
    of its actual register values. *)

Theorem cold_after file d start rt gp base v address link height target t area w a n k :
  local_entry file d start -> rooted_stack area a n w ->
  root_word w RAX = base -> separate_cache area gp ->
  rooted_facts area a w k v -> ready_call (stack_depth a) k = true ->
  cold_cache d rt gp base v ->
  init_helpers rt gp base (pushed v address) ->
  init_memory area a w k rt gp base (pushed v address) ->
  execution file rt link height (local_getter d) (pushed v address) target t ->
  target = wrap S64 address /\
  rooted_facts area a w (getter_after (stack_depth a) k) t.
Proof.
  intros Found Layout Root Apart Facts Test Cold ABI Memory Done.
  pose proof (rooted_ready_call_sound _ _ _ _ _ _ Layout Facts Test) as Ready.
  pose proof (push_cold _ _ _ _ _ _ _ _ _ address Layout Ready Apart Cold) as Empty.
  pose proof (proj1 (scratch_words _ _ _ _ _ address Layout Ready)) as Space.
  destruct (cold_resumes _ _ _ _ _ _ _ address _ _ _ _ Found Empty Space ABI Done)
    as (Target & Saved & Left & Right).
  split; [exact Target|].
  eapply cold_after_sound; [exact Facts| |exact Saved|congruence|congruence].
  destruct height; [contradiction|].
  destruct (cold_finishes Found Empty _ _ Done) as (u & Init & _ & _ & _ & ->).
  exact (initialized_effect _ _ _ _ _ _ _ _ _ _ _ Layout Ready Memory Init).
Qed.

(** ## Later calls

    For another call we need the cache to be
    coherent. The runtime can satisfy that
    obligation either by publishing both words or
    by leaving the cache empty for a later visit. *)

Definition coherent_cache d rt gp base s :=
  cold_cache d rt gp base s \/ warm_cache d rt gp base s.

Definition initialization area a w k d rt gp base s :=
  init_helpers rt gp base s /\ init_memory area a w k rt gp base s /\
  forall t, initialized rt gp base s t -> coherent_cache d rt gp base t.

Lemma warm_prefix file d start : local_entry file d start -> getter_at file d start.
Proof.
  intros [Found _ _ Placed]. split; [exact Found|].
  intros i l Line. apply Placed. unfold all_getter_lines.
  rewrite nth_error_app1; [exact Line|]. apply nth_error_Some. now rewrite Line.
Qed.

Lemma returned_cache d rt gp base t :
  coherent_cache d rt gp base t ->
  coherent_cache d rt gp base (slow_return base t).
Proof.
  intros [Cold|Warm].
  - left. destruct Cold. now constructor.
  - right. destruct Warm. now constructor.
Qed.

Theorem coherent_after file d start rt gp base v address link height target t area w a n k :
  local_entry file d start -> rooted_stack area a n w ->
  root_word w RAX = base -> separate_cache area gp ->
  rooted_facts area a w k v -> ready_call (stack_depth a) k = true ->
  coherent_cache d rt gp base v ->
  (cold_cache d rt gp base v -> initialization area a w k d rt gp base (pushed v address)) ->
  execution file rt link height (local_getter d) (pushed v address) target t ->
  target = wrap S64 address /\ coherent_cache d rt gp base t /\
  rooted_facts area a w (getter_after (stack_depth a) k) t.
Proof.
  intros Found Layout Root Apart Facts Test Cache Runtime Done.
  pose proof (rooted_ready_call_sound _ _ _ _ _ _ Layout Facts Test) as Ready.
  destruct Cache as [Cold|Warm].
  - destruct (Runtime Cold) as (ABI & Memory & Publication).
    destruct (cold_after _ _ _ _ _ _ _ address _ _ _ _ _ _ _ _ _ Found Layout Root Apart
      Facts Test Cold ABI Memory Done) as [Target After].
    split; [exact Target|]. split; [|exact After].
    pose proof (push_cold _ _ _ _ _ _ _ _ _ address Layout Ready Apart Cold) as Empty.
    destruct height; [contradiction|].
    destruct (cold_finishes Found Empty _ _ Done) as (u & Init & _ & _ & _ & ->).
    exact (returned_cache _ _ _ _ _ (Publication _ Init)).
  - destruct (getter_resumes _ _ _ _ _ _ _ address _ _ _ _ _ _ _ _
      (warm_prefix _ _ _ Found) Layout Ready Apart Warm Done)
      as (Target & Back & _ & Kept & Left & Right).
    split; [exact Target|]. split; [now right|].
    eapply getter_after_sound; [exact Layout|exact Ready|exact Facts|exact Back|congruence|congruence].
Qed.

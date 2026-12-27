(** Writing a local object can change its payload and the
    corresponding [[aux|shadow array]]. We prove that the
    caller's return address, saved registers, [[root]] slots
    and other local objects retain their bytes. The proof
    also covers every address outside the frame. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Frame Amd64Layout Amd64AllocatedLayout Amd64Survives Amd64Procedure
  Amd64LoopAttempt Amd64NativeReuseSetup Amd64LocalAccess Amd64LocalAccessLayout
  Amd64LocalAccessGuard Amd64LocalAccessOperand Amd64LocalAccessPointer
  Amd64LocalAccessSeparate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The selected frame

    The stack emitter has no register saves. The allocated
    emitter reserves a separate area for the registers that
    this particular function must restore. *)

Definition saved_registers em :=
  match em with
  | ReuseAllocated rc => rc_saves rc
  | ReuseStack _ => []
  end.

Definition isolated_layout em :=
  let cx := reuse_context em in
  slots_laid_out cx /\ origin_layout cx /\ locals_separate cx /\
  forall id obj r depth, nm_find id (cx_locals cx) = Some obj ->
    In (r,depth) (saved_registers em) -> ls_aux obj + 8 <= depth <= cx_size cx.

Lemma stack_isolated_layout pl :
  locals_sized pl -> isolated_layout (ReuseStack (plan_ctx pl)).
Proof.
  intro Sized. destruct (plan_frame_layout _ Sized) as [Slots Origin].
  split; [exact Slots|]. split; [exact Origin|]. split; [now apply stack_locals_separate|].
  intros id obj r depth Found [].
Qed.

Lemma selected_isolated_layout sy f pl rc :
  context_selection sy f pl rc -> locals_sized pl ->
  isolated_layout (ReuseAllocated rc).
Proof.
  intros Selected Sized.
  destruct (selected_locals_separate _ _ _ _ Selected Sized) as [Locals Saves].
  assert (Frame : slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)).
  { unfold context_selection in Selected.
    destruct (number_func_blocks _ _) as [[[tm cm] names] count].
    destruct Selected as (rm & _ & Choice). rewrite Choice.
    apply allocated_frame_layout. unfold entry_plan, share_param_lowers.
    destruct (shared_flights f); exact Sized. }
  split; [exact (proj1 Frame)|]. split; [exact (proj2 Frame)|]. now split.
Qed.

Lemma isolated_bounds em id obj :
  let cx := reuse_context em in
  isolated_layout em ->
  nm_find id (cx_locals cx) = Some obj ->
  local_bounds obj (cx_size cx).
Proof.
  intros cx (_ & [Origin _] & Locals & _) Found.
  pose proof (proj1 (Locals id obj Found)) as Bounds.
  unfold cx, local_bounds in *. lia.
Qed.

(** ## Bytes outside the two arrays

    We state the result relative to the frame pointer at
    the start of the access. The states immediately before
    and after a single store can both differ from that
    starting state. *)

Definition local_changes obj w before after :=
  forall a,
    (forall area, let base := local_start obj area w in
       a < base \/ base + ls_size obj <= a) ->
    bytes after a = bytes before a.

Definition same_word before after a :=
  read_at S64 (bytes after) a = read_at S64 (bytes before) a.

(** Most operations need only the frame itself. An extended
    constant can also use scratch bytes below the stack
    pointer. The lower limit [low] lets us include that
    space without weakening any guarantee inside the frame. *)

Definition local_changes_from em obj w before after low :=
  forall a,
    a < low \/ slot_address (cx_size (reuse_context em)) w <= a ->
    (forall area, let base := local_start obj area w in
       a < base \/ base + ls_size obj <= a) ->
    bytes after a = bytes before a.

Record local_preserved_from em id obj w before after low : Prop := {
  local_arrays_only : local_changes_from em obj w before after low;
  local_outside_frame :
    forall a, a < low \/ regs w RBP <= a -> bytes after a = bytes before a;
  local_saved_base : same_word before after (get_reg S64 RBP w);
  local_return : same_word before after (wrap S64 (get_reg S64 RBP w + 8));
  local_saved :
    forall r depth, In (r,depth) (saved_registers em) ->
      same_word before after (slot_address depth w);
  local_slots :
    forall k depth, slot (reuse_context em) k = Some depth ->
      same_word before after (slot_address depth w);
  local_parent : same_word before after (slot_address (cx_base (reuse_context em)) w);
  local_origin : same_word before after (slot_address (cx_base (reuse_context em) - 8) w);
  local_header : same_word before after (slot_address (ls_aux obj) w);
  local_others :
    forall id' other, nm_find id' (cx_locals (reuse_context em)) = Some other -> id' <> id ->
    forall a, slot_address (ls_aux other) w <= a < slot_address (local_top other) w ->
      bytes after a = bytes before a
}.

Definition local_preserved em id obj w before after :=
  local_preserved_from em id obj w before after (slot_address (cx_size (reuse_context em)) w).

Lemma local_changes_preserve_from em id obj w before after low :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_frame (reuse_context em) w ->
  low <= slot_address (cx_size (reuse_context em)) w ->
  local_changes_from em obj w before after low ->
  local_preserved_from em id obj w before after low.
Proof.
  intros (Layout & [Origin _] & Locals & Saves) Found ((Base & Map) & Align) Limit Changed.
  destruct (Locals id obj Found) as (Bounds & Slots & Others).
  unfold local_bounds, eight in Bounds.
  assert (Beyond : forall a,
    a < low \/ slot_address (cx_size (reuse_context em)) w <= a ->
    a < slot_address (ls_aux obj) w + 8 \/ slot_address (local_top obj) w <= a ->
    bytes after a = bytes before a).
  { intros a Scratch Range. apply Changed; [exact Scratch|]. intros [|]; unfold local_start;
      cbn [local_depth]; unfold eight, slot_address, local_top in *; lia. }
  assert (Keep : forall depth, depth <= cx_size (reuse_context em) ->
      depth <= local_top obj \/ ls_aux obj <= depth ->
      same_word before after (slot_address depth w)).
  { intros depth Size Apart. apply read_at_agree. intros j Range.
    change (0 <= j < 8) in Range. apply Beyond; unfold slot_address; lia. }
  assert (Top : 0 <= local_top obj) by (unfold local_top; lia).
  assert (Caller : regs w RBP + 16 <= size_modulus S64).
  { apply Z.mod_divide in Align; [|lia]. destruct Align as [q Aligned].
    change (size_modulus S64) with 18446744073709551616 in *. lia. }
  assert (Canonical : get_reg S64 RBP w = regs w RBP) by (apply wrap_small; lia).
  constructor.
  - exact Changed.
  - intros a Range. apply Beyond; unfold slot_address in *; lia.
  - rewrite Canonical. replace (regs w RBP) with (slot_address 0 w)
      by (unfold slot_address; lia).
    apply Keep; lia.
  - rewrite Canonical, wrap_small by lia.
    replace (regs w RBP + 8) with (slot_address (-8) w) by (unfold slot_address; lia).
    apply Keep; lia.
  - intros r depth Member. specialize (Saves _ _ _ _ Found Member). apply Keep; lia.
  - intros k depth Member. apply Keep; [exact (proj2 (proj1 (Layout _ _ Member)))|].
    specialize (Slots _ _ Member). unfold separate_slot in Slots. lia.
  - apply Keep; lia.
  - apply Keep; lia.
  - apply Keep; lia.
  - intros id' other Other Distinct a Range.
    pose proof (proj1 (Locals _ _ Other)) as Bound. unfold local_bounds in Bound.
    specialize (Others id' other Other Distinct).
    unfold separate_objects in Others. apply Beyond; unfold slot_address in *; lia.
Qed.

Lemma local_changes_preserve em id obj w before after :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_frame (reuse_context em) w ->
  local_changes obj w before after ->
  local_preserved em id obj w before after.
Proof.
  intros Layout Found Frame Changed. apply local_changes_preserve_from;
    [exact Layout|exact Found|exact Frame|lia|].
  intros a _. exact (Changed a).
Qed.

(** ## A single memory instruction

    The decoder supplies the width of the access. The
    machine can change only bytes within that width, and the
    checked interval is at least as large. *)

Lemma local_transfer_changes rt h l cx obj area off n al x need w v z addr action t :
  local_transfer rt h l cx obj area off n al x need w v z addr ->
  local_frame cx w ->
  procedure_step rt h l v = Some (action,t) ->
  local_changes obj w v t.
Proof.
  intros (_ & Address & _ & Width & _ & _ & Inside & _ & Complete) Frame Step.
  destruct (Complete _ _ Step) as (_ & _ & _ & Outside).
  destruct (proj1 (Inside Frame)) as (_ & Start & End & _).
  intros a Unchanged. apply Outside. specialize (Unchanged area). cbn zeta in Unchanged. lia.
Qed.

Theorem local_transfer_preserves rt h l em id obj area off n al x need w v z addr action t :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_transfer rt h l (reuse_context em) obj area off n al x need w v z addr ->
  local_frame (reuse_context em) w ->
  procedure_step rt h l v = Some (action,t) ->
  local_preserved em id obj w v t.
Proof.
  intros Layout Found Transfer Frame Step.
  apply local_changes_preserve; [exact Layout|exact Found|exact Frame|].
  eapply local_transfer_changes; eassumption.
Qed.

(** ## Both pointer words

    The second store starts with a shadow word already in
    place. We account for both writes when comparing the
    final memory with the memory at the start of this visit. *)

Lemma local_pair_preserves em id src obj off n al w v t :
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_parameters off n al -> 8 <= n ->
  local_ready obj off n al w ->
  local_frame (reuse_context em) w ->
  local_pair_effect em src obj off w v t ->
  local_preserved em id obj w w t.
Proof.
  intros Layout Found Params Width [Pass _] Frame Effect.
  pose proof (isolated_bounds _ _ _ Layout Found) as Bounds.
  apply local_changes_preserve; [exact Layout|exact Found|exact Frame|].
  intros a Unchanged. apply (local_pair_outside _ _ _ _ _ _ _ Effect).
  intro area. specialize (Unchanged area). cbn zeta in *.
  destruct (local_target_bounds _ _ area _ _ _ _ Params Pass Bounds Frame)
    as (_ & Start & End & _). lia.
Qed.

Theorem local_words_preserved rt hs entry code s first em id src obj off n al k v action t :
  let count := local_word_offset em src LocalPayload in
  let pc := (first + count)%nat in
  isolated_layout em ->
  nm_find id (cx_locals (reuse_context em)) = Some obj ->
  local_parameters off n al -> 8 <= n ->
  local_pointer_attempts rt hs entry code s first em src obj off n al ->
  arrives rt hs entry code s k pc v ->
  procedure_step rt (hs k pc) (local_word_line src LocalPayload) v = Some (action,t) ->
  action = Continue None /\
  exists w,
    arrives rt hs entry code s (k-count) first w /\
    local_ready obj off n al w /\ mapped t = mapped w /\
    local_pair_effect em src obj off w v t /\
    (local_frame (reuse_context em) w -> local_preserved em id obj w w t).
Proof.
  intros count pc Layout Found Params Width Attempts Seen Step.
  destruct (local_words_complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Attempts Seen Step)
    as (Action & w & Start & Ready & Map & Effect).
  split; [exact Action|]. exists w. split; [exact Start|]. split; [exact Ready|].
  split; [exact Map|]. split; [exact Effect|]. intro Frame.
  exact (local_pair_preserves _ _ _ _ _ _ _ _ _ _ Layout Found Params Width Ready Frame Effect).
Qed.

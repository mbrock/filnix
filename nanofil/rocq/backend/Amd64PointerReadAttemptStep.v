(** The ordinary pointer load has three paths through the
    [[aux|shadow array]] lookup. We follow the instructions on
    each path, including the branches that select a missing
    array, a direct entry or a [[box]]. All three paths put the
    resolved [[lower]] bound in [%rsi]. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Aux Amd64Shadow
  Amd64Procedure Amd64LoopPointerLoad Amd64PointerReadAttemptState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The branches

    The first branch tests the result of masking off the
    flags in the header. The second tests the low bit of
    the entry, after the machine has read it. *)

Local Lemma no_array rt h cx b index w v dst t j :
  procedure_step rt h (ins0 "jz" [sym (local_label cx b index "nolower")]) v =
    Some (Continue dst,t) ->
  read_successor cx b index 3 dst j ->
  read_stage 3 w v -> read_stage j w t.
Proof.
  intros Step Next (Header & Array & Flag).
  injection Step as Choice <-.
  change ((if flags v ZF then Some (local_label cx b index "nolower") else None) = dst) in Choice.
  subst dst. rewrite Flag in Next.
  destruct (array_pointer w =? 0)%Z eqn:Zero.
  - destruct Next as [[_ ->]|[Wrong _]].
    + exact (conj Header Zero).
    + exact (False_rect _ (distinct_read_labels _ _ _ Wrong)).
  - unfold read_successor in Next. subst j. exact (conj (conj Header Zero) Array).
Qed.

Local Lemma unboxed rt h cx b index w v dst t j :
  procedure_step rt h (ins0 "jz" [sym (local_label cx b index "have")]) v =
    Some (Continue dst,t) ->
  read_successor cx b index 8 dst j ->
  read_stage 8 w v -> read_stage j w t.
Proof.
  intros Step Next (Entry & Word & Flag).
  injection Step as Choice <-.
  change ((if flags v ZF then Some (local_label cx b index "have") else None) = dst) in Choice.
  subst dst. rewrite Flag in Next. destruct (direct_entry w) eqn:Direct.
  - destruct Next as [[Wrong _]|[_ ->]].
    + exact (False_rect _ (distinct_read_labels _ _ _ (eq_sym Wrong))).
    + destruct Entry as [[Header Array] Mapped].
      change (resolved w v). unfold resolved, lookup_mapped, resolved_lower.
      rewrite Array, Direct. auto.
  - unfold read_successor in Next. subst j. exact (conj (conj Entry Direct) Word).
Qed.

(** ## The instructions between the branches

    The shadow index uses the byte distance from the lower
    bound. The code clears a tag by masking off the low bit
    of the word before reading from a box. *)

Lemma read_stage_step rt h cx b index i j w v l dst t :
  nth_error (shadow_prefix cx b index) i = Some l ->
  procedure_step rt h l v = Some (Continue dst,t) ->
  read_successor cx b index i dst j ->
  load_input v = load_input w ->
  read_stage i w v -> read_stage j w t.
Proof.
  intros Here Step Next Input Stage.
  unfold shadow_prefix, pointer_load_effect, aux_of_lower in Here.
  cbn [app] in Here.
  repeat (destruct i as [|i]; [injection Here as <-|]).
  all: try solve [destruct i; discriminate].
  - destruct (read_instruction_success _ _ HeaderPart _ _ _ _ Input Stage Step)
      as (-> & Header & Word).
    unfold read_successor in Next. subst j. exact (conj Header Word).
  - destruct Stage as [Header Word]. injection Step as <- <-.
    unfold read_successor in Next. subst j. cbn [read_stage].
    split; [exact Header|]. split; [exact Word|reflexivity].
  - destruct Stage as (Header & Word & Mask). injection Step as <- <-.
    unfold read_successor in Next. subst j. cbn [read_stage].
    split; [exact Header|]. split.
    + rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
      change (wrap S64 (Z.land (get_reg S64 RDX v) (get_reg S64 RSI v)) = array_pointer w).
      rewrite Word, Mask, aux_mask. apply wrap_small.
      pose proof (Z.mod_pos_bound (aux_word w) (2^48) ltac:(lia)).
      change (0 <= aux_word w mod 2^48 < 2^64)%Z. lia.
    + change ((Z.land (get_reg S64 RDX v) (get_reg S64 RSI v) =? 0)%Z =
         (array_pointer w =? 0)%Z). now rewrite Word, Mask, aux_mask.
  - exact (no_array _ _ _ _ _ _ _ _ _ _ Step Next Stage).
  - destruct Stage as [Ready Array]. injection Step as <- <-.
    unfold read_successor in Next. subst j. cbn [read_stage].
    split; [exact Ready|]. split; [exact Array|].
    unfold load_input in Input. injection Input as Address _ _ _.
    rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply get_reg_range.
    exact Address.
  - destruct Stage as (Ready & Array & Address). injection Step as <- <-.
    unfold read_successor in Next. subst j. cbn [read_stage].
    split; [exact Ready|]. split; [exact Array|].
    unfold load_input in Input. injection Input as _ Base _ _.
    rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    change (wrap S64 (wrap S64 (get_reg S64 RSI v - get_reg S64 RCX v)) =
      wrap S64 (slot_delta w)). now rewrite wrap_wrap, Address, Base.
  - destruct (read_instruction_success _ _ ArrayPart _ _ _ _ Input Stage Step)
      as (-> & Mapped & Word).
    unfold read_successor in Next. subst j. exact (conj (conj (proj1 Stage) Mapped) Word).
  - destruct Stage as [Entry Word]. injection Step as <- <-.
    unfold read_successor in Next. subst j. cbn [read_stage].
    split; [exact Entry|]. split; [exact Word|]. exact (test_tag _ _ Word).
  - exact (unboxed _ _ _ _ _ _ _ _ _ _ Step Next Stage).
  - destruct Stage as [[Entry Odd] Word]. injection Step as <- <-.
    unfold read_successor in Next. subst j. cbn [read_stage].
    split; [exact (conj Entry Odd)|].
    rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    change (wrap S64 (Z.land (get_reg S64 RSI v) (wrap S64 (-2))) =
      wrap S64 (entry_word w - 1)).
    rewrite Word, clear_tag; [reflexivity|apply read_at_range|exact Odd].
  - destruct (read_instruction_success _ _ BoxPart _ _ _ _ Input Stage Step)
      as (-> & Mapped & Lower). unfold read_successor in Next. subst j.
    destruct Stage as [[[[Header Nonzero] Slot] Odd] _].
    change (resolved w t). unfold resolved, lookup_mapped, resolved_lower.
    rewrite Nonzero, Odd. exact (conj (conj Header (conj Slot Mapped)) Lower).
  - injection Step as <- <-. destruct Next as [[Wrong _]|[_ ->]].
    + exact (False_rect _ (distinct_read_labels _ _ _ (eq_sym Wrong))).
    + exact Stage.
  - contradiction.
  - destruct Stage as [Header Missing]. injection Step as <- <-.
    unfold read_successor in Next. subst j.
    cbn [read_stage]. unfold resolved, lookup_mapped, resolved_lower.
    rewrite Missing. split; [auto|]. rewrite get_reg_set_flags.
    change (get_reg S64 RSI (set_reg S32 RSI
      (Z.lxor (get_reg S32 RSI v) (get_reg S32 RSI v)) v) = 0%Z).
    now rewrite Z.lxor_nilpotent.
  - injection Step as <- <-. unfold read_successor in Next. now subst j.
Qed.

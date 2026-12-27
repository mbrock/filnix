(** A pointer argument occupies two machine words. Either
    word can travel on the caller's stack. We follow the
    ABI assignment word by word so we also handle the case
    where the address fits in a register and the lower bound
    goes on the stack.

    The checker gives up to four of these words names from
    the scratch register bank. We prove that the names
    cannot coincide with any real argument register. Only a
    lower bound can name a [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Amd64Word Amd64Machine Amd64Asm
  Amd64AuditWorld Amd64AuditInterface Amd64AuditArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two words of a pointer

    We retain the class of each parameter until after the
    ABI has chosen its locations. This distinguishes the
    address half of a pointer from an integer of the same
    width. *)

Inductive pointer_part := AddressWord | LowerWord.
Definition pointer_slots := list (Z * pointer_part).

Definition pointer_source d part :=
  Wf L (SrcSlot (match part with
                 | AddressWord => KTmp d
                 | LowerWord => KLower (KTmp d)
                 end)).

Definition pointer_word (input : class * Plan.word * location) : pointer_slots :=
  match input with
  | ((P,Wf L (SrcSlot (KTmp _))), LocStack i) =>
      if 0 <=? i then [(argument_offset i,AddressWord)] else []
  | ((P,Wf L (SrcSlot (KLower (KTmp _)))), LocStack i) =>
      if 0 <=? i then [(argument_offset i,LowerWord)] else []
  | _ => []
  end.

Definition stack_pointers f pl :=
  let '(ls,_,_) := typed_locations (pl_incoming pl) (pl_return pl) in
  flat_map pointer_word (combine (tagged_inputs (body_params f)) ls).

Local Lemma stack_word_spec k w loc base part :
  In (base,part) (pointer_word ((k,w),loc)) ->
  exists d i, k = P /\ w = pointer_source d part /\
    loc = LocStack i /\ 0 <= i /\ base = argument_offset i.
Proof.
  destruct k; try contradiction. destruct w as [k src]. destruct k; try contradiction.
  destruct src; try contradiction. destruct k; try contradiction.
  2: destruct k; try contradiction.
  all: destruct loc as [short|xmm|i]; try contradiction;
    cbn [pointer_word]; destruct (0 <=? i) eqn:Ok; try contradiction;
    intros [Pair|[]]; injection Pair as <- <-; apply Z.leb_le in Ok;
    do 2 eexists; repeat split; eauto.
Qed.

Local Lemma pointer_parameter ps d part :
  In (P,pointer_source d part) (tagged_inputs ps) -> In (P,d) ps.
Proof.
  intro Found. apply in_flat_map in Found as ([k t] & Param & Word).
  apply in_map_iff in Word as (w & Eq & Part). cbn [fst] in Eq.
  injection Eq as -> ->. unfold pointer_source in Part; destruct part; cbn in Part; intuition congruence.
Qed.

Theorem stack_pointer_spec sy f pl base part :
  lower_function sy f = Some pl -> In (base,part) (stack_pointers f pl) ->
  exists d i, In (P,d) (body_params f) /\ 0 <= i /\ base = argument_offset i /\
    In (pointer_source d part,LocStack i)
      (combine (pl_incoming pl)
        (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))).
Proof.
  intro Lower. unfold stack_pointers.
  destruct (typed_locations _ _) as [[ls ns] nx]. cbn [fst].
  intro Member. apply in_flat_map in Member as ([[k w] loc] & Pair & Slot).
  destruct (stack_word_spec _ _ _ _ _ Slot) as (d & i & -> & -> & -> & Ok & ->).
  exists d,i. split.
  - exact (pointer_parameter _ _ _ (in_combine_l _ _ _ _ Pair)).
  - split; [exact Ok|]. split; [reflexivity|].
    rewrite (lowered_words _ _ _ Lower), <- tagged_words.
    exact (Amd64AuditArguments.tag_location _ _ _ _ _ Pair).
Qed.

(** ## Names for stack words

    We reserve four names solely in the table of input
    values. A load can claim one of these names only when
    the slot's recorded offset matches its full operand. *)

Definition scratch_names := [RAX; RSI; R10; R11].

Definition named_slot (ps : pointer_slots) r :=
  match r with
  | RAX => nth_error ps 0
  | RSI => nth_error ps 1
  | R10 => nth_error ps 2
  | R11 => nth_error ps 3
  | _ => None
  end.

Definition slot_name ps d :=
  find (fun r => match named_slot ps r with
                 | Some (base,_) => d =? base
                 | None => false
                 end) scratch_names.

Definition lower_names ps :=
  filter (fun r => match named_slot ps r with
                   | Some (_,LowerWord) => true
                   | _ => false
                   end) scratch_names.

Definition pointer_bounds ps a :=
  CallBounds (stack_depth a) (root_registers a ++ lower_names ps).

Lemma named_slot_spec ps r d part :
  named_slot ps r = Some (d,part) -> In r scratch_names /\ In (d,part) ps.
Proof.
  destruct r; cbn [named_slot]; try discriminate.
  all: intro Found; split; [cbn [scratch_names In]; tauto|eapply nth_error_In; eassumption].
Qed.

Lemma slot_name_spec ps d r :
  slot_name ps d = Some r -> exists part, named_slot ps r = Some (d,part).
Proof.
  unfold slot_name. intro Found. apply find_some in Found as [_ Test].
  destruct (named_slot ps r) as [[base part]|]; [|discriminate].
  apply Z.eqb_eq in Test as ->. now exists part.
Qed.

Lemma lower_names_spec ps r :
  In r (lower_names ps) <-> exists d, named_slot ps r = Some (d,LowerWord).
Proof.
  unfold lower_names. rewrite filter_In. split.
  - intros [_ Test]. destruct (named_slot ps r) as [[d [|]]|]; try discriminate.
    now exists d.
  - intros [d Found]. rewrite Found. exact (conj (proj1 (named_slot_spec _ _ _ _ Found)) eq_refl).
Qed.

(** ## Distinct from argument registers

    The ABI draws general purpose registers from a fixed
    bank. Floating point words use another bank and can
    shift stack offsets without consuming any of those
    general purpose registers. *)

Local Lemma bank_membership ks rs x s short :
  In (LocReg short) (fst (fst (bank_locations ks rs x s))) -> In short rs.
Proof.
  revert rs x s. induction ks as [|k ks IH]; intros rs x s; [contradiction|].
  cbn [bank_locations]. destruct (float_class k).
  - destruct (x <? eight).
    all: destruct (bank_locations ks rs _ _) as [[ls ns] nx] eqn:Bank;
      intros [Impossible|Rest]; try discriminate;
      eapply IH; rewrite Bank; exact Rest.
  - destruct rs as [|r rs].
    + destruct (bank_locations ks [] _ _) as [[ls ns] nx] eqn:Bank.
      intros [Impossible|Rest]; [discriminate|]. eapply IH. rewrite Bank. exact Rest.
    + destruct (bank_locations ks rs _ _) as [[ls ns] nx] eqn:Bank.
      intros [Head|Rest]; [injection Head as ->; now left|].
      right. eapply IH. rewrite Bank. exact Rest.
Qed.

Theorem typed_register_external ws ret short r :
  In (LocReg short) (fst (fst (typed_locations ws ret))) ->
  sized_register S64 (reg (reg64 short)) = Some r -> ~ In r scratch_names.
Proof.
  intro Member. apply bank_membership in Member.
  destruct ret; cbn [form_short_regs In] in Member.
  all: repeat destruct Member as [<-|Member]; try contradiction;
    vm_compute; intros Eq; injection Eq as <-; intuition discriminate.
Qed.

Corollary register_root_external pl r :
  In r (incoming_registers pl) -> ~ In r scratch_names.
Proof.
  intro Found. apply incoming_register_spec in Found as (d & short & Pair & Reg).
  exact (typed_register_external _ _ _ _ (in_combine_r _ _ _ _ Pair) Reg).
Qed.

(** Each additional root points to the second word of a
    pointer parameter at the location the emitter uses. *)

Theorem stack_root_parameter sy f pl r :
  lower_function sy f = Some pl -> In r (lower_names (stack_pointers f pl)) ->
  exists d i, In (P,d) (body_params f) /\ 0 <= i /\
    named_slot (stack_pointers f pl) r = Some (argument_offset i,LowerWord) /\
    In (Wf L (SrcSlot (KLower (KTmp d))),LocStack i)
      (combine (pl_incoming pl)
        (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))).
Proof.
  intros Lower Root. apply lower_names_spec in Root as (base & Found).
  destruct (stack_pointer_spec _ _ _ _ _ Lower (proj2 (named_slot_spec _ _ _ _ Found)))
    as (d & i & Param & Ok & -> & Pair).
  exists d,i. exact (conj Param (conj Ok (conj Found Pair))).
Qed.

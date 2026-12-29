(** Writing a calculated pointer can change the caller's frame
    before a [[check]]. We show which heap bytes, frame slots
    and registers keep their values. The store can then read its
    source after the [[flight]], even if it shares a [[root]]
    with the new pointer. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Frame Amd64Layout Amd64Checks Amd64Flight Amd64Access Amd64Origin
  Amd64AtomicSlot Amd64AllocatedHome Amd64AllocatedPointerLoad Amd64Callee
  Amd64FlightHome.
Local Open Scope Z_scope.

(** ## Outside the slots

    The origin lies below all frame slots. Each object and
    its header must lie outside the frame. The same separation
    protects a pointer's shadow words when the access is atomic. *)

Lemma flight_home_origin rc s t d l root addr base :
  let cx := rc_cx rc in
  origin_layout cx -> flight_home rc s t d l root addr base ->
  read_at S64 (bytes t) (origin_address cx t) = read_at S64 (bytes s) (origin_address cx s).
Proof.
  intros cx [_ Above] Home.
  unfold origin_address. rewrite (proj1 (flight_home_frame _ _ _ _ _ _ _ _ Home)).
  apply read_at_agree. intros j J.
  apply (flight_home_byte _ _ _ _ _ _ _ _ _ Home).
  intros k i S. specialize (Above _ _ S). cbn in J. unfold slot_address, eight. lia.
Qed.

Lemma flight_home_outside rc s t d l root addr base a :
  let cx := rc_cx rc in
  slots_laid_out cx -> flight_home rc s t d l root addr base ->
  (a < regs s RBP - cx_size cx \/ regs s RBP <= a) ->
  bytes t a = bytes s a.
Proof.
  intros cx L Home Out. apply (flight_home_byte _ _ _ _ _ _ _ _ _ Home).
  intros k i S. destruct (L _ _ S). unfold slot_address. lia.
Qed.

Lemma flight_home_keeps_words rc s t d l root addr base :
  slots_laid_out (rc_cx rc) -> flight_home rc s t d l root addr base ->
  keeps_outside_words (rc_cx rc) s t.
Proof.
  intros L Home a W. split.
  - destruct (flight_home_frame _ _ _ _ _ _ _ _ Home) as [BP M].
    unfold outside_word, accessible. now rewrite BP, M.
  - destruct W as [_ [_ Out]]. apply read_at_agree. intros j J.
    apply (flight_home_outside _ _ _ _ _ _ _ _ _ L Home). cbn in J. lia.
Qed.

Definition header_clear cx s base :=
  base = 0 \/ base <= regs s RBP - cx_size cx \/ regs s RBP <= base - 16.

(** The object representation already separates the payload.
    Because the upper bound and flags precede it in memory, we
    check the header's separation as well. *)
Lemma flight_home_operand rc s t d l root a base m c n side :
  let cx := rc_cx rc in
  slots_laid_out cx -> flight_home rc s t d l root a base ->
  header_clear cx s base -> heap_operand cx s m a n base c side ->
  heap_operand cx t m a n base c side.
Proof.
  intros cx L Home Clear Heap. destruct Heap as [|base r ro side H Region Data Prior].
  - constructor.
  - destruct (flight_home_frame _ _ _ _ _ _ _ _ Home) as [BP M].
    assert (Header : forall x, addr base - 16 <= x < addr base -> bytes t x = bytes s x).
    { intros x X. apply (flight_home_outside _ _ _ _ _ _ _ _ _ L Home).
      pose proof (lower_range _ _ _ _ H). unfold header_clear in Clear. fold cx. lia. }
    assert (Flags : read_at S8 (bytes t) (addr base - 2) = read_at S8 (bytes s) (addr base - 2)).
    { apply read_at_agree. intros j J. apply Header. cbn in J. lia. }
    econstructor; [|exact Region| |exact Prior].
    + destruct H as [Lower Range End Upper Flag Free Readonly Freed].
      constructor; try assumption.
      * unfold accessible. cbn [mapped set_reg]. now rewrite M.
      * rewrite <- Upper. apply read_at_agree. intros j J. apply Header. cbn in J. lia.
      * unfold accessible. cbn [mapped set_reg]. now rewrite M.
      * cbn [bytes set_reg]. now rewrite Flags.
      * cbn [bytes set_reg]. now rewrite Flags.
      * unfold accessible. cbn [mapped set_reg]. now rewrite M.
      * assert (Aux : read_at S64 (bytes t) (addr base - 8) = read_at S64 (bytes s) (addr base - 8)).
        { apply read_at_agree. intros j J. apply Header. cbn in J. lia. }
        cbn [bytes set_reg]. now rewrite Aux.
    + destruct Data as [Apart Payload]. split; [now rewrite BP|]. intros x X.
      rewrite M, (flight_home_outside _ _ _ _ _ _ _ _ x L Home ltac:(fold cx; lia)).
      now apply Payload.
Qed.

(** ## The value to store

    The store can write the calculated pointer itself or a
    separate live value. Separate addresses need different
    homes. Two roots can coincide if they hold the same lower
    bound. *)

Lemma flight_home_slot rc s t d l root addr base k off :
  let cx := rc_cx rc in
  slots_laid_out cx -> flight_home rc s t d l root addr base ->
  slot cx k = Some off -> l <> PmSlot off ->
  (off <> root \/ read_at S64 (bytes s) (slot_address off s) = base) ->
  read_at S64 (bytes t) (slot_address off t) = read_at S64 (bytes s) (slot_address off s).
Proof.
  intros cx L [[Loc [Root _]] [u [[Word B BP _ _] [[_ _ Bytes R _] _]]]] Slot Apart Old.
  assert (Same : read_at S64 (bytes u) (slot_address off u) =
                 read_at S64 (bytes s) (slot_address off s)).
  { destruct (Z.eq_dec root off) as [->|Diff].
    - rewrite Word. destruct Old; congruence.
    - unfold slot_address. rewrite BP. destruct B as [-> | ->]; [reflexivity|].
      exact (read_other_slot _ _ _ _ _ _ _ _ L Root Slot Diff). }
  assert (A : slot_address off t = slot_address off u) by (unfold slot_address; now rewrite R).
  rewrite A, Bytes, <- Same. pose proof (home_cases _ _ _ Loc) as H.
  destruct l as [r|i|]; try reflexivity.
  exact (read_other_slot _ _ _ _ _ _ _ _ L (proj2 H) Slot ltac:(congruence)).
Qed.

Definition flight_source rc s d l root addr base v value lower :=
  (v = Tmp d /\ value = addr /\ lower = base) \/
  (allocated_source rc s v value lower /\
   match v with
   | Tmp n =>
       key_pm_loc rc (KTmp n) <> Some l /\
       key_pm_loc rc (KTmp n) <> Some (PmSlot root) /\
       forall off, slot (rc_cx rc) (KLower (KTmp n)) = Some off ->
         l <> PmSlot off /\ (off <> root \/ lower = base)
   | _ => True
   end).

Lemma flight_home_source rc s t d l root addr base v value lower :
  slots_laid_out (rc_cx rc) -> flight_home rc s t d l root addr base ->
  flight_source rc s d l root addr base v value lower ->
  allocated_source rc t v value lower.
Proof.
  intros L Home [[-> [-> ->]]|[Source Apart]].
  - exact (flight_home_pointer _ _ _ _ _ _ _ _ L Home).
  - destruct v as [n| |]; try exact Source.
    destruct Apart as [Loc [Sep Lower]].
    destruct Source as [Address [off [Slot Word]]]. split.
    + destruct Home as [[D [Root _]] [u [Copy [Written _]]]].
      eapply home_written_other; [exact L|exact Written|congruence|].
      exact (address_after_copy _ _ _ _ _ _ _ _ L Root Sep Address Copy).
    + exists off. split; [exact Slot|]. destruct (Lower off Slot) as [Free Shared].
      rewrite (flight_home_slot _ _ _ _ _ _ _ _ _ _ L Home Slot Free); [exact Word|].
      now rewrite Word.
Qed.

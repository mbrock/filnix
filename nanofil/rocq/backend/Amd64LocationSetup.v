(** We connect the allocator's locations to the operands
    of emitted instructions. A stack address has to fit in
    a machine word. The bounds on each checked slot let us
    prove this without making a global assumption about the
    frame register.

    We start at the instruction after the address setup.
    A visit there must have come through the actual reloads.
    The following memory access can still fault. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Flow Amd64LoopGuard Amd64LoopAttempt
  Amd64AllocatedHome Amd64NativeReuseSetup Amd64NativeReuseFlight
  Amd64AuditWorld Amd64AuditCheck Amd64AuditInterface Amd64Location
  Amd64LocationChoice Amd64LocationAgreement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input of a reload

    The machine wraps the sum of the frame pointer
    and displacement. The slot lies below the frame
    pointer and above the bottom of the reserved area.
    Wrapping therefore leaves the sum unchanged. *)

Lemma inside_slot_address a w v off :
  well_placed a w -> inside_frame a w v (PmSlot off) ->
  effective_address (slot_operand off) v = get_reg S64 RBP v - off.
Proof.
  intros Layout Inside. cbn [inside_frame] in Inside.
  pose proof (stack_extent _ _ Layout). pose proof (get_reg_range S64 RBP v).
  change (wrap S64 (get_reg S64 RBP v - off) = get_reg S64 RBP v - off).
  apply wrap_small. lia.
Qed.

Lemma measured_words rt f pl rc a w v h :
  well_placed a w -> measured_pointer f pl rc a w v h ->
  reuse_word rt (ReuseAllocated rc) (Tmp (hint_name h)) v = Some (proposed_address w h) /\
  reuse_root (rc_cx rc) (Tmp (hint_name h)) v = Some (proposed_lower w h).
Proof.
  intros Layout (_ & [Address Lower] & Seen & _). split.
  - cbn [reuse_word reuse_reg reuse_context].
    unfold proposed_address. rewrite <- (location_address _ _ _ _ Seen).
    pose proof (address_inside _ _ _ _ Seen) as Inside.
    apply home_cases in Address.
    destruct (hint_address (hint_words h)) as [r|off|]; [now rewrite Address| |contradiction].
    destruct Address as [Spill Found]. unfold reuse_slot.
    rewrite Spill, Found. cbn [option_map location_word].
    now rewrite (inside_slot_address _ _ _ _ Layout Inside).
  - unfold reuse_root, reuse_slot. rewrite Lower. cbn [option_map].
    rewrite (inside_slot_address _ _ _ _ Layout (lower_inside _ _ _ _ Seen)).
    now rewrite (location_lower _ _ _ _ Seen).
Qed.

(** ## The address at the next instruction

    An integer access that reuses a check reloads
    the address and adds a displacement. A pointer
    access also loads the lower word. The setup in
    front of a fresh check uses zero displacement. *)

Definition measured_at rt hs entry code pc f pl rc a w h :=
  forall n v, arrives rt hs entry code (initial w) n pc v ->
    measured_pointer f pl rc a w v h.

Lemma checked_measurements sy f pl rc code table pc h :
  let spec := from_plan pl (rc_cx rc) in
  lower_function sy f = Some pl ->
  location_table (bounds spec) code (symbol spec) table ->
  check_hint f pl rc table pc h = true ->
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
    measured_at rt hs (symbol spec) code pc f pl rc (bounds spec) w h.
Proof. exact (measure_hint sy f pl rc code table pc h). Qed.

Theorem measured_reuse rt hs entry code pc f pl rc a w h delta n v :
  let setup := reuse_setup (ReuseAllocated rc) (Tmp (hint_name h)) delta in
  well_placed a w ->
  measured_at rt hs entry code pc f pl rc a w h ->
  placed_at code pc setup ->
  arrives rt hs entry code (initial w) n (pc + List.length setup)%nat v ->
  get_reg S64 RAX v = raw_address (proposed_address w h) delta /\
  exists k u, n = (k + List.length setup)%nat /\
    arrives rt hs entry code (initial w) k pc u /\
    reuse_root (rc_cx rc) (Tmp (hint_name h)) u = Some (proposed_lower w h) /\
    bytes v = bytes u /\ mapped v = mapped u.
Proof.
  intros setup Layout Every Placed Seen.
  destruct (arrival_reuse_setup _ _ _ _ _ _ _ _ _ _ _ Placed Seen)
    as (k & u & word & Count & Start & Loaded & Address & Memory).
  destruct (measured_words rt _ _ _ _ _ _ _ Layout (Every _ _ Start)) as [Word Root].
  rewrite Word in Loaded. injection Loaded as <-.
  split; [exact Address|]. exists k,u. exact (conj Count (conj Start (conj Root Memory))).
Qed.

Theorem measured_pair rt hs entry code pc f pl rc a w h delta n v :
  let setup := pointer_reuse_setup (ReuseAllocated rc) (Tmp (hint_name h)) delta in
  well_placed a w ->
  measured_at rt hs entry code pc f pl rc a w h ->
  placed_at code pc setup ->
  arrives rt hs entry code (initial w) n (pc + List.length setup)%nat v ->
  get_reg S64 RAX v = raw_address (proposed_address w h) delta /\
  get_reg S64 RCX v = proposed_lower w h /\
  exists k u, n = (k + List.length setup)%nat /\
    arrives rt hs entry code (initial w) k pc u /\ bytes v = bytes u /\ mapped v = mapped u.
Proof.
  intros setup Layout Every Placed Seen.
  destruct (arrival_reuse_pointer _ _ _ _ _ _ _ _ _ _ _ Placed Seen)
    as (k & u & word & Count & Start & Loaded & Address & Lower & Memory).
  destruct (measured_words rt _ _ _ _ _ _ _ Layout (Every _ _ Start)) as [Word Root].
  rewrite Word in Loaded. injection Loaded as <-.
  cbn [reuse_context] in Lower. rewrite Root in Lower.
  split; [exact Address|]. split; [now injection Lower|].
  exists k,u. exact (conj Count (conj Start Memory)).
Qed.

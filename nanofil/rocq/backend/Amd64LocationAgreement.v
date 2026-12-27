(** We connect the register allocator's view of a
    function to actual visits to its assembly lines.
    One register map accounts for the addresses of all
    the named pointers. Each [[lower]] word identifies
    a capability supplied by the caller.

    This proof establishes the allocator's agreement
    relation for the requested indices at a program
    counter. It does not assume that execution of the
    allocator's simplified machine agrees with AMD64. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Flow Amd64LoopAttempt Amd64NativeHeap
  Amd64AllocatedHome Amd64AllocatedState Amd64AllocatedSpill Amd64AllocatedChoice
  Amd64Survives Amd64StaticUsesLines Amd64AuditState Amd64AuditWorld
  Amd64AuditCheck Amd64AuditInterface Amd64Location Amd64LocationChoice.
From Backend Require RegsProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The frame pointer as a machine word

    The allocator subtracts offsets from the integer
    stored in the frame register. The processor reads
    its low 64 bits. We can always present that word to
    the allocator with the other registers and all
    memory unchanged. *)

Record frame_view v t : Prop := {
  viewed_base : regs t RBP = get_reg S64 RBP v;
  viewed_registers : forall r, get_reg S64 r t = get_reg S64 r v;
  viewed_bytes : bytes t = bytes v
}.

Definition word_frame v := set_reg S64 RBP (regs v RBP) v.

Lemma word_frame_view v : frame_view v (word_frame v).
Proof.
  unfold word_frame. constructor.
  - apply regs_set_reg_64.
  - intro r. destruct (gpr_eqb r RBP) eqn:Same.
    + apply gpr_eqb_eq in Same. subst r. apply get_set_reg_same. reflexivity.
    + apply get_set_reg_other. intro Eq. subst r. discriminate Same.
  - reflexivity.
Qed.

Lemma own_frame_view v : 0 <= regs v RBP < size_modulus S64 -> frame_view v v.
Proof. intro Range. constructor; try reflexivity. symmetry. now apply wrap_small. Qed.

Lemma viewed_home v t loc :
  frame_view v t -> read_home t loc = location_word v loc.
Proof.
  intros [Base Regs Bytes]. destruct loc; [apply Regs| |apply Regs].
  cbn [location_word read_home]. unfold slot_address. now rewrite Base, Bytes.
Qed.

Definition proposed_address w h :=
  let c := hint_words h in
  word_of (initial w) (Origin (hint_input c) (hint_delta c)).

Definition proposed_lower w h := root_word w (hint_root (hint_words h)).

Lemma viewed_pointer a w rc h v t :
  assigned_homes rc h -> locations_hold a w v (hint_words h) -> frame_view v t ->
  allocated_pointer rc t (hint_name h) (proposed_address w h) (proposed_lower w h).
Proof.
  intros [Address Lower] Seen View. split.
  - exists (hint_address (hint_words h)). split; [exact Address|].
    rewrite (viewed_home _ _ _ View). exact (location_address _ _ _ _ Seen).
  - exists (hint_lower (hint_words h)). split; [exact Lower|].
    unfold slot_address. rewrite (viewed_base _ _ View), (viewed_bytes _ _ View).
    exact (location_lower _ _ _ _ Seen).
Qed.

(** ## All the named pointers at one line

    Each hint gives a value in terms of the entry
    registers. We look up the first hint for each index.
    If several hints use that index, they must all
    describe the word we read in its assigned location. *)

Definition proposed_words w hints i :=
  match find (fun h => Nat.eqb (hint_number h) i) hints with
  | Some h => proposed_address w h
  | None => 0
  end.

Lemma proposed_words_spec w hints i :
  In i (map hint_number hints) ->
  exists h, In h hints /\ hint_number h = i /\ proposed_words w hints i = proposed_address w h.
Proof.
  intro Member. unfold proposed_words.
  destruct (find _ _) as [h|] eqn:Found.
  - apply find_some in Found as [Here Same]. apply Nat.eqb_eq in Same.
    exists h. exact (conj Here (conj Same eq_refl)).
  - apply in_map_iff in Member as (h & <- & Here).
    pose proof (find_none _ _ Found h Here) as Absent.
    cbv beta in Absent. now rewrite Nat.eqb_refl in Absent.
Qed.

Definition pointer_values rm spills w t h :=
  RegsProof.read_mach rm spills (allocator_view t) (hint_number h) = proposed_address w h /\
  RegsProof.ms_slot (allocator_view t) (hint_lower (hint_words h)) = proposed_lower w h.

Definition allocator_agreement f pl rc hints w t :=
  let '(tm,cm,ns,_) := location_numbers f in
  let names := rev' ns in
  let spills := computed_slot_of rc names in
  exists rm, accepted_map f pl tm cm rm /\
    (forall h, In h hints ->
      numbered_pointer tm cm names rm rc h /\ pointer_values rm spills w t h) /\
    RegsProof.state_agrees rm spills (map hint_number hints)
      (proposed_words w hints) (allocator_view t).

Lemma pointers_agree f pl rc a hints w v t :
  numbered_pointers f pl rc hints ->
  (forall h, In h hints -> locations_hold a w v (hint_words h)) ->
  frame_view v t -> allocator_agreement f pl rc hints w t.
Proof.
  unfold numbered_pointers, allocator_agreement.
  destruct (location_numbers f) as [[[tm cm] ns] count].
  intros (rm & Allocated & Numbered) Seen View.
  assert (Values : forall h, In h hints ->
    pointer_values rm (computed_slot_of rc (rev' ns)) w t h).
  { intros h Member. specialize (Seen h Member).
    destruct (Numbered h Member) as (_ & _ & _ & _ & Home).
    split.
    - rewrite allocator_read, Home, (viewed_home _ _ _ View).
      exact (location_address _ _ _ _ Seen).
    - cbn [allocator_view RegsProof.ms_slot]. unfold slot_address.
      rewrite (viewed_base _ _ View), (viewed_bytes _ _ View).
      exact (location_lower _ _ _ _ Seen). }
  exists rm. split; [exact Allocated|]. split.
  - intros h Member. exact (conj (Numbered h Member) (Values h Member)).
  - intros i Member. destruct (proposed_words_spec w _ _ Member) as (h & Here & <- & Word).
    rewrite Word. exact (proj1 (Values h Here)).
Qed.

(** ## The compiler and the checked table

    The procedure supplies its own entry symbol, stack
    depth and incoming registers. A lower word in the
    frame must name the same [[capability]] as the
    corresponding input register, including a null input. *)

Definition measured_pointer f pl rc a w v h :=
  let c := hint_words h in
  argument_pair f pl h /\ assigned_homes rc h /\ locations_hold a w v c /\
  native_root (objects w) (read_only w)
    (read_at S64 (bytes v) (get_reg S64 RBP v - hint_lower c)) (authority w (hint_root c)).

Lemma measure_hint sy f pl rc code table pc h :
  let spec := from_plan pl (rc_cx rc) in
  lower_function sy f = Some pl ->
  location_table (bounds spec) code (symbol spec) table ->
  check_hint f pl rc table pc h = true ->
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  forall n v, arrives rt hs (symbol spec) code (initial w) n pc v ->
    measured_pointer f pl rc (bounds spec) w v h.
Proof.
  intros spec Lower Rows Checked w rt hs Layout Poll n v Seen.
  destruct (hint_checks _ _ _ _ _ _ _ Lower Checked) as (Inputs & Homes & Claim).
  pose proof (locations_at_sound _ _ _ _ _ _ Rows Claim _ _ _ Layout Poll _ _ Seen) as Actual.
  split; [exact Inputs|]. split; [exact Homes|]. split; [exact Actual|].
  rewrite (location_lower _ _ _ _ Actual).
  exact (entry_roots _ _ Layout _ (proj1 (proj2 Inputs))).
Qed.

Definition location_agreement f pl rc hints w v :=
  let a := bounds (from_plan pl (rc_cx rc)) in
  (forall h, In h hints -> measured_pointer f pl rc a w v h) /\
  forall t, frame_view v t ->
    allocator_agreement f pl rc hints w t /\
    forall h, In h hints ->
      allocated_pointer rc t (hint_name h) (proposed_address w h) (proposed_lower w h).

Theorem compiled_locations sy f pl code rc table pc hints :
  let spec := from_plan pl (rc_cx rc) in
  lower_function sy f = Some pl ->
  function_code_allocated sy f pl = Some code ->
  allocated_context sy f pl = Some rc ->
  location_table (bounds spec) code (symbol spec) table ->
  forallb (check_hint f pl rc table pc) hints = true ->
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  forall n v, arrives rt hs (symbol spec) code (initial w) n pc v ->
    location_agreement f pl rc hints w v.
Proof.
  intros spec Lower Emit Context Rows Checked w rt hs Layout Poll n v Seen.
  destruct (allocated_body_at _ _ _ _ Emit) as (actual & tail & Pick & Selected & _).
  rewrite Context in Pick. injection Pick as <-.
  pose proof (hints_numbered _ _ _ _ _ _ _ Lower Selected Checked) as Numbered.
  rewrite forallb_forall in Checked.
  assert (Measured : forall h, In h hints -> measured_pointer f pl rc (bounds spec) w v h).
  { intros h Member.
    exact (measure_hint sy f pl rc code table pc h Lower Rows (Checked _ Member) _ _ _ Layout Poll _ _ Seen). }
  split; [exact Measured|]. intros t View. split.
  - refine (pointers_agree _ _ _ (bounds spec) _ _ _ _ Numbered _ View).
    intros h Member. exact (proj1 (proj2 (proj2 (Measured h Member)))).
  - intros h Member. destruct (Measured h Member) as (_ & Homes & At & _).
    exact (viewed_pointer _ _ _ _ _ _ Homes At View).
Qed.

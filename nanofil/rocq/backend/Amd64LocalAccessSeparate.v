(** A local object must fit in the frame without overlapping
    another local or a saved pointer. We show where its two
    arrays and its header lie relative to the other frame
    objects. This includes the [[root]] slots and the words
    used to save registers across a call. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Dominance.
From Backend Require Import Plan PlanTerm FrameSlots Abi Layout Regs RegsProof
  Amd64Frame Amd64Layout Amd64AllocatedLayout Amd64Survives
  Amd64LocalAccessLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Growing a frame

    The top of a local is the first boundary after the
    preceding slots and any alignment padding. Its bottom
    is the address of the header word. We measure both
    boundaries downwards from the frame pointer. *)

Definition local_top obj := ls_payload obj - ls_padded obj.

Definition separate_slot obj depth :=
  depth <= local_top obj \/ ls_aux obj + 8 <= depth.

Definition separate_objects obj other :=
  ls_aux obj <= local_top other \/ ls_aux other <= local_top obj.

Definition reserved (slots : nmap Z) (tab : nmap local_slot) used :=
  forall id obj, nm_find id tab = Some obj ->
    local_bounds obj used /\
    (forall key depth, nm_find key slots = Some depth -> separate_slot obj depth) /\
    (forall id' other, nm_find id' tab = Some other -> id' <> id ->
      separate_objects obj other).

Local Lemma reserved_weaken slots tab used more :
  reserved slots tab used -> used <= more -> reserved slots tab more.
Proof.
  intros Old Le id obj Found.
  destruct (Old id obj Found) as [Bounds Rest]. split; [|exact Rest].
  unfold local_bounds in *. lia.
Qed.

Local Lemma reserved_slot slots tab used key depth :
  reserved slots tab used -> used + 8 <= depth ->
  reserved (nm_add key depth slots) tab used.
Proof.
  intros Old Grows id obj Found.
  destruct (Old id obj Found) as (Bounds & Slots & Others).
  split; [exact Bounds|]. split; [|exact Others].
  intros k d At. rewrite nm_find_add in At. destruct (name_eqb k key).
  - injection At as <-. right. unfold local_bounds in Bounds. lia.
  - exact (Slots k d At).
Qed.

Local Lemma reserved_local slots tab used key fresh :
  bounded_by slots used -> reserved slots tab used ->
  local_bounds fresh (ls_aux fresh) -> used <= local_top fresh ->
  reserved slots (nm_add key fresh tab) (ls_aux fresh).
Proof.
  intros Limit Old Bounds Grows id obj Found. rewrite nm_find_add in Found.
  destruct (name_eqb id key) eqn:Same.
  - injection Found as <-. apply name_eqb_true in Same. subst id.
    split; [exact Bounds|]. split.
    + intros k d At. left. specialize (Limit k d At). lia.
    + intros id' other At Distinct. rewrite nm_find_add in At.
      destruct (name_eqb id' key) eqn:Test.
      * now apply name_eqb_true in Test.
      * right. pose proof (proj1 (Old _ _ At)) as Before.
        unfold local_bounds in Before. lia.
  - destruct (Old _ _ Found) as (Earlier & Slots & Others). split.
    + unfold local_top, local_bounds, eight in *. lia.
    + split; [exact Slots|]. intros id' other At Distinct.
      rewrite nm_find_add in At. destruct (name_eqb id' key).
      * injection At as <-. left. unfold local_bounds in Earlier. lia.
      * exact (Others _ _ At Distinct).
Qed.

Local Lemma reserve_key slots tab used k :
  0 <= used ->
  (forall x n, k = KLocal x n -> 0 <= n) ->
  bounded_by slots used -> reserved slots tab used ->
  let '(slots',tab',used') := plain_slot (slots,tab,used) k in
  reserved slots' tab' used'.
Proof.
  intros Positive Sized Bounded Old.
  destruct k as [x | x | [| |] j | | | | x n | k | x | d];
    cbn [plain_slot]; unfold eight, sixteen;
    try solve [eapply reserved_weaken; [eapply reserved_slot; [exact Old|lia]|lia]].
  specialize (Sized x n eq_refl).
  pose proof (round16_bounds n). pose proof (round16_bounds (used + round16 n)).
  eapply reserved_local; [exact Bounded|exact Old| |];
    unfold local_bounds, local_top, eight; cbn [ls_size ls_aux ls_payload ls_padded]; lia.
Qed.

Lemma reserve_plain keys slots tab used :
  (forall x n, In (KLocal x n) keys -> 0 <= n) ->
  0 <= used -> used mod 8 = 0 ->
  bounded_by slots used -> reserved slots tab used ->
  let '(slots',tab',used') := fold_left plain_slot keys (slots,tab,used) in
  reserved slots' tab' used'.
Proof.
  revert slots tab used. induction keys as [|k keys IH];
    intros slots tab used Sized Positive Aligned Bounded Old; cbn [fold_left]; [exact Old|].
  assert (Size : forall x n, k = KLocal x n -> 0 <= n)
    by (intros x n Eq; exact (Sized x n (or_introl Eq))).
  pose proof (reserve_key _ _ _ _ Positive Size Bounded Old) as Next.
  pose proof (plain_slot_bounded slots tab used k Size Positive Aligned Bounded) as Facts.
  destruct (plain_slot (slots,tab,used) k) as [[slots' tab'] used'].
  destruct Facts as (Grows & Align & Bound). apply IH; [|lia|exact Align|exact Bound|exact Next].
  intros x n Here. apply (Sized x). now right.
Qed.

Lemma reserve_objects keys :
  (forall x n, In (KLocal x n) keys -> 0 <= n) ->
  let '(slots,tab,used) := fold_left plain_slot keys (nm_empty,nm_empty,0) in
  reserved slots tab used.
Proof.
  intro Sized. apply reserve_plain; [exact Sized|lia|reflexivity| |].
  - intros name off Found. now rewrite nm_find_empty in Found.
  - intros id obj Found. now rewrite nm_find_empty in Found.
Qed.

(** ## The roots and aliases

    Each root occupies one word below the plain slots.
    An alias can only name a depth that the frame has
    already assigned to a slot. *)

Local Lemma reserve_roots keys slots tab used base i :
  reserved slots tab used ->
  used + 16 + 8 * (i + Zlength keys) <= base ->
  reserved (fst (fold_left (lower_slot base) keys (slots,i))) tab used.
Proof.
  revert slots i. induction keys as [|k keys IH]; intros slots i Old Space; [exact Old|].
  cbn [fold_left lower_slot]. rewrite Zlength_correct in Space.
  cbn [List.length] in Space. rewrite Nat2Z.inj_succ in Space.
  apply IH.
  - apply reserved_slot; [exact Old|]. unfold sixteen, eight. lia.
  - rewrite Zlength_correct. lia.
Qed.

Local Lemma reserve_aliases aliases slots tab used :
  reserved slots tab used ->
  reserved (add_alias_slots aliases slots slots) tab used.
Proof.
  intros Old id obj Found.
  destruct (Old id obj Found) as (Bounds & Slots & Others).
  split; [exact Bounds|]. split; [|exact Others].
  exact (RegsProof.add_alias_slots_bounds _ _ _ (separate_slot obj) Slots Slots).
Qed.

Local Lemma stack_aliases aliases slots table :
  fold_left (fun m a => match nm_find (key_term (snd a)) slots with
                         | Some off => nm_add (key_term (fst a)) off m
                         | None => m
                         end) aliases table =
    add_alias_slots aliases slots table.
Proof.
  revert table. induction aliases as [|[a b] aliases IH]; intro table; [reflexivity|].
  cbn [fold_left add_alias_slots fst snd]. apply IH.
Qed.

Definition locals_separate cx :=
  reserved (cx_slots cx) (cx_locals cx) (cx_base cx - 16).

Theorem stack_locals_separate pl :
  locals_sized pl -> locals_separate (plan_ctx pl).
Proof.
  intro Sized. pose proof (reserve_objects (fr_plain (pl_frame pl)) Sized) as Plain.
  unfold locals_separate, plan_ctx.
  destruct (fold_left plain_slot (fr_plain (pl_frame pl)) (nm_empty,nm_empty,0))
    as [[slots tab] used].
  set (base := used + sixteen + eight * Zlength (fr_roots (pl_frame pl))).
  pose proof (reserve_roots (fr_roots (pl_frame pl)) _ _ _ base 0 Plain
    ltac:(unfold base, sixteen, eight; lia)) as Roots.
  destruct (fold_left (lower_slot base) (fr_roots (pl_frame pl)) (slots,0)) as [slots' idx].
  cbn [cx_slots cx_locals cx_base]. rewrite stack_aliases.
  eapply reserved_weaken; [apply reserve_aliases; exact Roots|].
  unfold base, sixteen, eight. rewrite Zlength_correct. lia.
Qed.

(** ## The register allocator

    The allocator removes some spill slots. It saves the
    caller's registers after allocating every remaining
    object and before placing the roots. *)

Definition saves_below_locals rc :=
  forall id obj r depth, nm_find id (cx_locals (rc_cx rc)) = Some obj ->
    In (r,depth) (rc_saves rc) -> ls_aux obj + 8 <= depth <= cx_size (rc_cx rc).

Local Lemma saved_after regs used r depth :
  In (r,depth) (RegsProof.saves_from regs used) -> used + 8 <= depth.
Proof.
  destruct regs as [|a rest]; [contradiction|].
  intros [Eq|Later].
  - injection Eq as _ <-. unfold eight. lia.
  - pose proof (RegsProof.saves_from_offs_gt _ _ _ _ Later). unfold eight in *. lia.
Qed.

Theorem allocated_locals_separate pl names cm rm :
  let rc := build_rctx pl names cm rm in
  locals_sized pl -> locals_separate (rc_cx rc) /\ saves_below_locals rc.
Proof.
  intros rc Sized.
  set (reg := build_name_reg_map names O rm nm_empty).
  set (fr := pl_frame pl).
  assert (Kept : forall x n, In (KLocal x n) (rplain_keys reg fr) -> 0 <= n).
  { intros x n Member. apply filter_In in Member. exact (Sized x n (proj1 Member)). }
  pose proof (reserve_objects (rplain_keys reg fr) Kept) as Plain.
  unfold rc, build_rctx. fold fr reg.
  destruct (fold_left plain_slot (rplain_keys reg fr) (nm_empty,nm_empty,0))
    as [[slots tab] used].
  set (saved := collect_used_cs_acc callee_saved_hregs (ZMap.elements rm) []).
  rewrite RegsProof.place_callee_saves_spec.
  set (plain := used + eight * Z.of_nat (List.length saved)).
  set (base := plain + sixteen + eight * Zlength (fr_roots fr)).
  pose proof (reserve_roots (fr_roots fr) _ _ _ base 0 Plain
    ltac:(unfold base, plain, sixteen, eight; lia)) as Roots.
  destruct (fold_left (lower_slot base) (fr_roots fr) (slots,0)) as [slots' idx].
  split.
  - unfold locals_separate. cbn [rc_cx cx_slots cx_locals cx_base].
    eapply reserved_weaken; [apply reserve_aliases; exact Roots|].
    unfold base, plain, sixteen, eight. rewrite Zlength_correct. lia.
  - unfold saves_below_locals. cbn [rc_cx cx_locals cx_size rc_saves rev app].
    intros id obj r depth Found Save.
    pose proof (saved_after _ _ _ _ Save).
    pose proof (RegsProof.saves_from_bounds _ _ _ _ Save) as Depth.
    pose proof (round16_bounds base) as Size.
    assert (Below : depth <= base).
    { unfold base, plain, sixteen, eight in *. rewrite Zlength_correct. lia. }
    pose proof (proj1 (Plain _ _ Found)) as Bounds. unfold local_bounds in Bounds. lia.
Qed.

Theorem selected_locals_separate sy f pl rc :
  context_selection sy f pl rc -> locals_sized pl ->
  locals_separate (rc_cx rc) /\ saves_below_locals rc.
Proof.
  unfold context_selection. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  intros (rm & _ & Choice) Sized. rewrite Choice.
  assert (Entry : locals_sized (entry_plan f pl)).
  { unfold entry_plan, share_param_lowers. destruct (shared_flights f); exact Sized. }
  exact (allocated_locals_separate _ _ _ _ Entry).
Qed.

(** Two spill slots at the same offset must share a key in the
    frame plan. We show that the payload and root passes reserve
    distinct offsets and that the alias pass can only copy an
    offset from an explicit target. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan PlanTerm Layout Regs Amd64Layout Amd64AllocatedLayout.
From Backend Require RegsProof.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Assigning fresh offsets

    The payload pass adds words below the frame pointer. The
    root pass starts just above the frame record and works
    towards the payload. Neither pass reaches a word that the
    other pass has already taken. *)

Local Definition distinct (slots : nmap Z) :=
  forall k k' off, nm_find (key_term k) slots = Some off ->
    nm_find (key_term k') slots = Some off -> k = k'.

Local Definition within (slots : nmap Z) (P : Z -> Prop) :=
  forall k off, nm_find (key_term k) slots = Some off -> P off.

Local Lemma added slots k val P Q :
  distinct slots -> within slots P -> ~ P val ->
  (forall z, P z -> Q z) -> Q val ->
  let slots' := nm_add (key_term k) val slots in distinct slots' /\ within slots' Q.
Proof.
  intros Unique Bound Fresh Keep New slots'. unfold slots'. split.
  - intros a b off. rewrite !nm_find_add.
    destruct (name_eqb (key_term a) (key_term k)) eqn:A,
             (name_eqb (key_term b) (key_term k)) eqn:B; intros X Y.
    + apply term_eqb_eq, RegsProof.key_term_inj in A, B. congruence.
    + injection X as <-. contradiction (Fresh (Bound _ _ Y)).
    + injection Y as <-. contradiction (Fresh (Bound _ _ X)).
    + exact (Unique _ _ _ X Y).
  - intros a off. rewrite nm_find_add. destruct (name_eqb _ _); intro H.
    + now injection H as <-.
    + exact (Keep _ (Bound _ _ H)).
Qed.

Local Lemma next_plain slots k off size :
  0 < size -> distinct slots -> within slots (fun z => z <= off) ->
  let slots' := nm_add (key_term k) (off + size) slots in
  distinct slots' /\ within slots' (fun z => z <= off + size).
Proof.
  intros Size Unique Bound.
  apply (added _ _ _ _ _ Unique Bound); cbn; intros; lia.
Qed.

Local Lemma place_plain ks slots locals off :
  (forall n size, In (KLocal n size) ks -> 0 <= size) ->
  distinct slots -> within slots (fun z => z <= off) ->
  let '(slots',_,off') := fold_left plain_slot ks (slots,locals,off) in
  distinct slots' /\ within slots' (fun z => z <= off').
Proof.
  revert slots locals off. induction ks as [|k ks IH];
    intros slots locals off Sized Unique Bound; [now split|].
  assert (Next :
    let '(slots',_,off') := plain_slot (slots,locals,off) k in
    distinct slots' /\ within slots' (fun z => z <= off')).
  { destruct k as [n|n|[| |] i| | | |n size|q|n|n]; cbn [plain_slot];
      unfold eight, sixteen; try (apply next_plain; [lia|exact Unique|exact Bound]).
    split; [exact Unique|].
    intros q z Here. specialize (Bound _ _ Here). cbn beta in Bound.
    specialize (Sized n size (or_introl eq_refl)).
    pose proof (round16_bounds size). pose proof (round16_bounds (off + round16 size)). lia. }
  cbn [fold_left]. destruct (plain_slot _ _) as [[slots' locals'] off'].
  apply IH; [intros n size InTail; apply (Sized n size); now right|exact (proj1 Next)|exact (proj2 Next)].
Qed.

Local Lemma place_roots ks slots base plain i :
  base = plain + 16 + 8 * (i + Zlength ks) ->
  distinct slots -> within slots (fun z => z <= plain \/ base - 16 - 8 * i < z) ->
  distinct (fst (fold_left (lower_slot base) ks (slots,i))).
Proof.
  revert slots i. induction ks as [|k ks IH]; intros slots i Base Unique Bound;
    [exact Unique|].
  rewrite Zlength_correct in Base. cbn [length] in Base. rewrite Nat2Z.inj_succ in Base.
  pose proof (added slots k (base - sixteen - eight * i) _
    (fun z => z <= plain \/ base - 16 - 8 * (i + 1) < z) Unique Bound) as Next.
  unfold sixteen, eight in Next. cbn beta in Next. destruct Next as [New Within]; try lia.
  cbn [fold_left lower_slot]. apply IH; [rewrite Zlength_correct; lia|exact New|exact Within].
Qed.

(** ## Tracing aliases

    The alias pass reads each target from the original table.
    Even when several aliases name the same target, one step
    suffices to find the key that supplied the offset. *)

Local Lemma through_alias als slots acc k off :
  nm_find (key_term k) (add_alias_slots als slots acc) = Some off ->
  nm_find (key_term k) acc = Some off \/
  exists target, In (k,target) als /\ nm_find (key_term target) slots = Some off.
Proof.
  revert acc. induction als as [|[a b] als IH]; intros acc Here; [now left|].
  cbn [add_alias_slots] in Here. apply IH in Here.
  destruct Here as [Before|[target [InTail Target]]].
  - destruct (nm_find (key_term b) slots) as [v|] eqn:Found; [|now left].
    rewrite nm_find_add in Before. destruct (name_eqb _ _) eqn:Same; [|now left].
    apply term_eqb_eq, RegsProof.key_term_inj in Same. subst a. injection Before as <-.
    right. exists b. split; [now left|exact Found].
  - right. exists target. split; [now right|exact Target].
Qed.

Definition offset_source als (k source : key) :=
  k = source \/ In (k,source) als.

Local Lemma source_key als slots k off :
  nm_find (key_term k) (add_alias_slots als slots slots) = Some off ->
  exists src, offset_source als k src /\ nm_find (key_term src) slots = Some off.
Proof.
  intro Here. apply through_alias in Here.
  destruct Here as [Direct|[target [Alias Found]]].
  - exists k. split; [now left|exact Direct].
  - exists target. split; [now right|exact Found].
Qed.

(** If two slots have the same offset in the allocated context,
    one key supplies both of them. *)
Theorem allocated_offset_source p names cm rm k k' off :
  let cx := rc_cx (build_rctx p names cm rm) in
  let aliases := fr_aliases (pl_frame p) in
  locals_sized p ->
  slot cx k = Some off -> slot cx k' = Some off ->
  exists src, offset_source aliases k src /\ offset_source aliases k' src.
Proof.
  intros cx aliases Locals.
  assert (Empty : distinct nm_empty /\ within nm_empty (fun z => z <= 0)).
  { split; [intros a b z H|intros a z H]; rewrite nm_find_empty in H; discriminate. }
  set (reg := build_name_reg_map names O rm nm_empty).
  set (fr := pl_frame p).
  pose proof (place_plain (rplain_keys reg fr) nm_empty nm_empty 0
    (Amd64AllocatedLayout.allocated_locals p reg Locals) (proj1 Empty) (proj2 Empty)) as Plain.
  unfold slot, cx, build_rctx. fold fr reg.
  destruct (fold_left plain_slot (rplain_keys reg fr) (nm_empty,nm_empty,0))
    as [[slots1 locals] used].
  destruct Plain as [Unique Bound].
  rewrite RegsProof.place_callee_saves_spec.
  set (plain := used + eight * Z.of_nat (length _)).
  set (base := plain + sixteen + eight * Zlength (fr_roots fr)).
  assert (Before : within slots1 (fun z => z <= plain \/ base - 16 - 8 * 0 < z)).
  { intros a z Here. specialize (Bound _ _ Here). cbn beta in Bound.
    left. unfold plain, eight. lia. }
  pose proof (place_roots (fr_roots fr) slots1 base plain 0
    ltac:(unfold base, sixteen, eight; lia) Unique Before) as Distinct.
  destruct (fold_left (lower_slot base) (fr_roots fr) (slots1,0)) as [slots2 idx].
  cbn [rc_cx cx_slots]. intros First Second.
  destruct (source_key _ _ _ _ First) as [x [A X]].
  destruct (source_key _ _ _ _ Second) as [y [B Y]].
  pose proof (Distinct x y off X Y) as Same. subst y. exists x. auto.
Qed.

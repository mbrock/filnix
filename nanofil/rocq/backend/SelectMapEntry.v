(** A reused stack slot can still hold a pointer from an earlier call.
    We check each [[root]] after the function moves its arguments into
    place. Every slot must hold zero or a pointer from the caller. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64AuditWorld
  Located SelectTerms SelectRep SelectInstall SelectRuntime SelectMap.
Local Open Scope Z_scope.

Definition from_pointer (src : list (name * argument)) value n :=
  match lookup n src with
  | Some (Pointer _ low) => match from_location low with
    | Some x => same_source value x
    | None => false end
  | _ => false end.

Definition entry_slot rc p im src d :=
  slot_test rc d &&
  if existsb (Z.eqb d) (incoming_lower_offs (rc_cx rc) (pl_incoming p))
  then existsb (from_pointer src (slots im d)) (map fst src)
  else same_source (slots im d) (Low Zero).

(** No local has been allocated yet. Each auxiliary slot must hold
    zero, even if an argument happens to use the same offset. We
    count backwards from the first jump buffer. *)
Definition empty_suffix rc pl im :=
  let n := Zlength (fr_roots (pl_frame pl)) - Zlength (pl_sites pl) in
  forallb (fun j => same_source (slots im (cx_base (rc_cx rc)-16-8*(n-1-Z.of_nat j))) (Low Zero))
    (seq 0 (Z.to_nat (pl_nlocals pl))).

Definition check_entry_slots rc p im src :=
  negb (rc_framed rc) || (empty_suffix rc p im && forallb (fun i =>
    entry_slot rc p im src (cx_base (rc_cx rc) - 16 - 8 * Z.of_nat i))
    (seq 0 (length (fr_roots (pl_frame p))))).

Lemma entry_index rc p im src i :
  check_entry_slots rc p im src = true -> rc_framed rc = true ->
  0 <= i < Zlength (fr_roots (pl_frame p)) ->
  entry_slot rc p im src (cx_base (rc_cx rc) - 16 - 8*i) = true.
Proof.
  unfold check_entry_slots. intros Test Framed Index. rewrite Framed in Test. cbn [negb orb] in Test.
  apply andb_true_iff in Test as [_ Test].
  rewrite Zlength_correct in Index. rewrite <- (Z2Nat.id i) by lia.
  apply (proj1 (forallb_forall _ _) Test (Z.to_nat i)). apply in_seq. lia.
Qed.

(** The prologue skips the store of zero only for incoming pointer
    arguments. The symbolic machine records the effect of clearing
    EAX as a zero extended from its low half. *)
Lemma cleared_slot rt rc c p im src v d : agrees rt rc c im v -> entry_slot rc p im src d = true ->
  ~ In d (incoming_lower_offs (rc_cx rc) (pl_incoming p)) -> contents (call_machine c) v d = 0.
Proof.
  intros Image Test Outside. unfold entry_slot,slot_test in Test. apply andb_true_iff in Test as [Bounds Source].
  rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Bounds.
  destruct (existsb _ _) eqn:E.
  - apply existsb_exists in E as (x & At & Eq). apply Z.eqb_eq in Eq. subst x. contradiction.
  - apply same_source_eq in Source. rewrite (slot_at _ _ _ _ _ Image d ltac:(lia) ltac:(tauto)),Source. reflexivity.
Qed.

(** A pointer argument may already point to the free singleton.
    We classify the word from the actual register or stack argument,
    rather than guessing it from the IR address. *)
Lemma installed_slot w K ro rt rc c p im src e v d :
  let s := call_machine c in let m := call_memory c in
  let u := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  paired u (fun low cap => exists lw, incoming u low = Some lw /\ home_lower w K m ro s lw cap) src e ->
  agrees rt rc c im v -> entry_slot rc p im src d = true ->
  classified w K m s (contents s v d).
Proof.
  intros s m u Args Image Test. unfold entry_slot,slot_test in Test.
  apply andb_true_iff in Test as [Bounds Source]. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Bounds.
  unfold s. rewrite (slot_at _ _ _ _ _ Image d ltac:(lia) ltac:(tauto)).
  destruct (existsb _ _) eqn:Skip; [|apply same_source_eq in Source; rewrite Source; now left].
  apply existsb_exists in Source as (n & _ & Match). specialize (Args n). unfold from_pointer in Match.
  destruct (lookup n src) as [[k loc|addr low]|]; try discriminate.
  destruct (from_location low) as [x|] eqn:From; [|discriminate].
  destruct (lookup n e) as [[z|ptr|a]|]; try contradiction.
  destruct Args as [_ (lw & Read & Home)]. apply same_source_eq in Match.
  rewrite (location_value rt c u low x eq_refl From) in Read. injection Read as <-.
  rewrite Match. exact (classify_home _ _ _ _ _ _ _ Home).
Qed.

(** The collector counts forward from the frame link. The prologue
    counts backward from the base pointer. Both calculations address
    the same word after the argument moves. *)
Theorem entry_words w K ro rt rc c p im v src e :
  let s := call_machine c in let m := call_memory c in
  let u := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  paired u (fun low cap => exists lw, incoming u low = Some lw /\ home_lower w K m ro s lw cap) src e ->
  agrees rt rc c im v ->
  check_entry_slots rc p im src = true -> rc_framed rc = true ->
  forall i, 0 <= i < Zlength (fr_roots (pl_frame p)) ->
    classified w K (call_memory c) s (word_at v (frame_link rc s+16+8*i)).
Proof.
  intros s m u Args Image Test Linked i I.
  pose proof (installed_slot w K ro rt rc c p im src e
    v _ Args Image (entry_index _ _ _ _ _ Test Linked I)) as Word.
  unfold frame_link,at_slot. replace (stack s - 8 - cx_base (rc_cx rc)+16+8*i)
    with (at_slot s (cx_base (rc_cx rc)-16-8*i)) by (unfold at_slot; lia).
  exact Word.
Qed.

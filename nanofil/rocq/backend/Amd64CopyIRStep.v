(** The interpreter checks the buffer at the start
    of a trip. A load replaces the temporary that
    holds the copied word. A store writes that word
    to the current memory. Neither operation changes
    the counter or the original pointer. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesIR Amd64MovesFuse Amd64CopyLoop Amd64CopyFuse.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive follows_ir (ge : genv) : config -> config -> Prop :=
| Still c : follows_ir ge c c
| Further c u t :
    step ge c = Next u -> follows_ir ge u t -> follows_ir ge c t.

Lemma ir_join ge c u t :
  follows_ir ge c u -> follows_ir ge u t -> follows_ir ge c t.
Proof.
  induction 1; intro Tail; [exact Tail|].
  econstructor; [eassumption|auto].
Qed.

Lemma ir_returns ge c u memory result :
  follows_ir ge c u ->
  (returns_from ge c memory result <-> returns_from ge u memory result).
Proof.
  induction 1; [reflexivity|]. now rewrite (returns_after _ _ _ _ _ H).
Qed.

Definition trip_config f fuel e memory ins :=
  mkConfig (mkFrame f e [] None (Exec (TAtom "loop") ins copy_branch)) [] memory fuel.

Definition starts_trip e p i :=
  lookup (TAtom "p") e = Some (WPtr p) /\ lookup (TAtom "i") e = Some (WInt i).

Definition reads_span e p i :=
  starts_trip e p i /\ lookup (TAtom "span") e = Some (WPtr p).

Definition has_word e p i st :=
  reads_span e p i /\ lookup (TAtom "y") e = Some (WInt (buffer_word st)).

Lemma bind_span e p i :
  starts_trip e p i -> reads_span (put (TAtom "span") (WPtr p) e) p i.
Proof.
  unfold reads_span, starts_trip. rewrite !lookup_put_name. intros [Base Count].
  rewrite Base, Count. repeat split.
Qed.

Lemma bind_word e p i st :
  reads_span e p i -> has_word (put (TAtom "y") (WInt (buffer_word st)) e) p i st.
Proof.
  unfold has_word, reads_span, starts_trip. rewrite !lookup_put_name.
  intros [[Base Count] Span]. rewrite Base, Count, Span. repeat split.
Qed.


Lemma trip_guard ge f fuel e memory p i n s d ms tail :
  starts_trip e p i ->
  step ge (trip_config f fuel e memory (move_insts n s d ms ++ tail)) =
  match access_res memory (raw_address (ptr_addr p) 0) (ptr_cap p) n Write 1 with
  | Some (RVal _) => Next (trip_config f fuel (put (TAtom "span") (WPtr p) e) memory
      (Touch (TAtom "span") :: map word_move (moves s d ms) ++ tail))
  | Some (RTrap why) => Done (Trap why)
  | Some (RUnchecked why) => Done (Unchecked why)
  | None => Stuck "instruction"
  end.
Proof.
  intros [Base _]. cbn -[access_res raw_address Z.sub put lookup].
  rewrite Base. cbn -[access_res raw_address Z.sub put lookup].
  rewrite Z.sub_0_r. destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; reflexivity.
Qed.

Lemma trip_touch ge f fuel e memory tail :
  step ge (trip_config f fuel e memory (Touch (TAtom "span") :: tail)) =
    Next (trip_config f fuel e memory tail).
Proof. reflexivity. Qed.

Lemma trip_load ge f fuel e n memory p i d tail :
  reads_span e p i -> span_allowed memory p n -> fits_move n (Move Read d) ->
  let st := move_at (ptr_addr p) (BufferState memory 0) (Move Read d) in
  step ge (trip_config f fuel e memory (word_move (Move Read d) :: tail)) =
    Next (trip_config f fuel (put (TAtom "y") (WInt (buffer_word st)) e) memory tail).
Proof.
  intros [_ Span] Grant Fits st.
  destruct (move_permitted _ _ _ _ Grant Fits) as [Offset Permit].
  cbn [displacement direction] in Offset, Permit.
  cbn -[access_res raw_address load_bytes Z.modulo lookup put].
  rewrite Span. cbn -[access_res raw_address load_bytes Z.modulo lookup put].
  unfold int_load_res. now rewrite Offset, Permit.
Qed.


Lemma trip_store ge f fuel e n st p i d tail :
  has_word e p i st -> span_allowed (buffer_mem st) p n -> fits_move n (Move Write d) ->
  let after := move_at (ptr_addr p) st (Move Write d) in
  step ge (trip_config f fuel e (buffer_mem st) (word_move (Move Write d) :: tail)) =
    Next (trip_config f fuel e (buffer_mem after) tail).
Proof.
  intros [[_ Span] Value] Grant Fits after.
  destruct (move_permitted _ _ _ _ Grant Fits) as [Offset Permit].
  cbn [displacement direction] in Offset, Permit.
  cbn -[access_res raw_address store_bytes Z.modulo lookup put].
  rewrite Span, Value. cbn -[access_res raw_address store_bytes Z.modulo lookup put].
  now rewrite Offset, Permit.
Qed.

(** ## A trip with any number of moves

    The first load supplies the initial value.
    Each later move preserves the checked span.
    The postcondition records the memory and the
    two inputs to the next part of the loop. *)

Lemma trip_moves ge f fuel e n st p i ms tail :
  has_word e p i st -> span_allowed (buffer_mem st) p n -> Forall (fits_move n) ms ->
  let after := move_all (ptr_addr p) st ms in
  exists e', has_word e' p i after /\ span_allowed (buffer_mem after) p n /\
    follows_ir ge (trip_config f fuel e (buffer_mem st) (map word_move ms ++ tail))
                  (trip_config f fuel e' (buffer_mem after) tail).
Proof.
  intros Known Allowed Good. revert e st Known Allowed.
  induction Good as [|[[] d] ms Fits Good IH]; intros e st Known Allowed.
  - exists e. split; [exact Known|]. split; [exact Allowed|constructor].
  - set (after := move_at (ptr_addr p) st (Move Read d)).
    pose proof (bind_word _ _ _ after (proj1 Known)) as Value.
    destruct (IH _ after Value Allowed) as (e' & Final & Grant & Steps).
    exists e'. split; [exact Final|]. split; [exact Grant|].
    eapply Further; [exact (trip_load _ _ _ _ _ _ _ _ _ _ (proj1 Known) Allowed Fits)|exact Steps].
  - set (after := move_at (ptr_addr p) st (Move Write d)).
    destruct (IH e after Known (move_preserves_span st p n _ Allowed))
      as (e' & Final & Grant & Steps).
    exists e'. split; [exact Final|]. split; [exact Grant|].
    eapply Further; [exact (trip_store _ _ _ _ _ _ _ _ _ _ Known Allowed Fits)|exact Steps].
Qed.


Theorem trip_payload ge f fuel e n memory p i s d ms tail :
  starts_trip e p i -> span_allowed memory p n -> Forall (fits_move n) (moves s d ms) ->
  let after := moved_memory (ptr_addr p) memory (moves s d ms) in
  exists e', starts_trip e' p i /\ span_allowed after p n /\
    follows_ir ge (trip_config f fuel e memory (move_insts n s d ms ++ tail))
                  (trip_config f fuel e' after tail).
Proof.
  intros Known Allowed Good after.
  pose proof (Forall_inv Good) as Fit. pose proof (Forall_inv_tail Good) as Rest.
  set (first := move_at (ptr_addr p) (BufferState memory 0) (Move Read s)).
  pose proof (bind_span _ _ _ Known) as Span.
  destruct (trip_moves ge f fuel _ n first p i _ tail (bind_word _ _ _ first Span)
    Allowed Rest) as (e' & Final & Grant & Steps).
  exists e'. split; [exact (proj1 (proj1 Final))|]. split; [exact Grant|].
  pose proof (allowed_bounds _ _ _ Allowed) as Limits.
  assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. unfold fits_move in Fit. lia. }
  pose proof (trip_guard ge f fuel e memory p i n s d ms tail Known) as Check.
  rewrite Zero, (proj2 Allowed) in Check.
  eapply Further; [exact Check|]. eapply Further; [apply trip_touch|].
  eapply Further; [exact (trip_load _ _ _ _ _ _ _ _ _ _ Span Allowed Fit)|exact Steps].
Qed.

(** The fast calling convention passes some arguments in
    registers and the rest in stack words. We identify the
    words that hold integer parameters so a procedure can
    read them without gaining permission to write them.

    Stack word zero starts eight bytes above the stack
    pointer at entry, just above the return address. After
    the prologue this is sixteen bytes above the frame
    pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Amd64AuditInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Retaining the parameter class

    A pointer contributes two integer words to the call.
    We keep the original parameter class beside each word
    to distinguish both halves of a pointer from an
    integer parameter. *)

Definition tagged_inputs (ps : list (class * name)) :=
  flat_map (fun p => map (fun w => (fst p,w)) (fast_params [p])) ps.

Lemma tagged_words ps : map snd (tagged_inputs ps) = fast_params ps.
Proof.
  induction ps as [|[k d] ps IH]; [reflexivity|].
  unfold tagged_inputs, fast_params in *. destruct k; cbn [flat_map fst snd map app] in *; now rewrite IH.
Qed.

Definition argument_offset i := 8 + 8*i.

Definition scalar_word (input : class * Plan.word * location) :=
  match input with
  | ((W,_),LocStack i) | ((L,_),LocStack i) =>
      if 0 <=? i then [argument_offset i] else []
  | _ => []
  end.

Definition stack_arguments f pl :=
  let '(ls,_,_) := typed_locations (pl_incoming pl) (pl_return pl) in
  flat_map scalar_word (combine (tagged_inputs (body_params f)) ls).

Local Lemma tag_location tags (ls : list location) k word loc :
  In ((k,word),loc) (combine tags ls) ->
  In (word,loc) (combine (map (@snd class Plan.word) tags) ls).
Proof.
  revert ls. induction tags as [|[c v] tags IH]; intros [|l ls]; try contradiction.
  cbn [combine map snd In]. intros [Pair|Rest].
  - injection Pair as -> -> ->. now left.
  - right. exact (IH _ Rest).
Qed.

Local Lemma tagged_integer ps k word :
  (k = W \/ k = L) -> In (k,word) (tagged_inputs ps) ->
  exists d, In (k,d) ps /\ word = Wf k (SrcSlot (KTmp d)).
Proof.
  intros Scalar Found. apply in_flat_map in Found as ([c d] & Param & Word).
  apply in_map_iff in Word as (w & Eq & Part). cbn [fst] in Eq.
  injection Eq as -> ->. exists d. split; [exact Param|].
  destruct Scalar as [->| ->]; cbn [fast_params flat_map fst snd app In] in Part; intuition.
Qed.

(** ## A declared stack argument

    The ABI assignment determines both the word and its
    physical location. Each permission names an actual
    parameter of the lowered function. *)

Theorem stack_argument_spec sy f pl base :
  lower_function sy f = Some pl -> In base (stack_arguments f pl) ->
  exists k d i, (k = W \/ k = L) /\ In (k,d) (body_params f) /\
    0 <= i /\ base = argument_offset i /\
    In (Wf k (SrcSlot (KTmp d)),LocStack i)
      (combine (pl_incoming pl)
        (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))).
Proof.
  intro Lower. unfold stack_arguments.
  destruct (typed_locations _ _) as [[ls ns] nx]. cbn [fst].
  intro Member. apply in_flat_map in Member as ([[k word] loc] & Pair & Slot).
  assert (Scalar : k = W \/ k = L).
  { destruct k; try contradiction; auto. }
  destruct loc as [reg|xmm|i]; try (destruct k; contradiction).
  assert (Fit : 0 <= i /\ base = argument_offset i).
  { destruct Scalar as [->| ->]; cbn [scalar_word] in Slot;
      destruct (0 <=? i) eqn:Ok; try contradiction;
      apply Z.leb_le in Ok; destruct Slot as [<-|[]]; now split. }
  destruct (tagged_integer _ _ _ Scalar (in_combine_l _ _ _ _ Pair)) as (d & Param & ->).
  exists k,d,i. split; [exact Scalar|]. split; [exact Param|].
  split; [exact (proj1 Fit)|]. split; [exact (proj2 Fit)|].
  rewrite (lowered_words _ _ _ Lower), <- tagged_words.
  exact (tag_location _ _ _ _ _ Pair).
Qed.

Lemma arguments_above_return f pl base :
  In base (stack_arguments f pl) -> 8 <= base.
Proof.
  unfold stack_arguments. destruct (typed_locations _ _) as [[ls ns] nx].
  intros Found. apply in_flat_map in Found as ([[k word] loc] & _ & Slot).
  destruct k,loc; try contradiction.
  all: cbn [scalar_word] in Slot; destruct (0 <=? _) eqn:Ok; try contradiction;
    apply Z.leb_le in Ok; destruct Slot as [<-|[]]; unfold argument_offset; lia.
Qed.

(** ## The bytes of one argument

    A load can read part of a word. We check that a
    single declared word contains the entire operand,
    including its last byte. *)

Definition inside_argument (slots : list Z) d n :=
  (0 <? n) && existsb (fun base => (base <=? d) && (d + n <=? base + 8)) slots.

Lemma inside_argument_spec slots d n :
  inside_argument slots d n = true <->
  0 < n /\ exists base, In base slots /\ base <= d /\ d + n <= base + 8.
Proof.
  unfold inside_argument. rewrite andb_true_iff, Z.ltb_lt, existsb_exists.
  split; intros [Width (base & Member & Span)]; split; try exact Width;
    exists base; split; try exact Member; now rewrite andb_true_iff, !Z.leb_le in *.
Qed.

Corollary complete_argument slots d :
  inside_argument slots d 8 = true <-> In d slots.
Proof.
  rewrite inside_argument_spec. split.
  - intros [_ (base & Member & Begin & End)]. now replace d with base by lia.
  - intro Member. split; [lia|]. exists d. split; [exact Member|lia].
Qed.

(** The C lowerer splits an aggregate into words and sometimes splits a
    word into smaller pieces. Each load returns a clean operand. Each
    store adds an instruction whose global references have string names. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CGlobalTerms CLowerGlobals CGlobalState CGlobalEmit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma write k v a s : built s -> clean v -> clean a -> built (l_emit (ir_store k v a) s).
Proof. intros H V A. apply emit; [exact H|unfold ir_store; assemble]. Qed.

Lemma access k t a s : built s -> clean a -> forall x u, vector_access k t a s = LOk x u -> built u.
Proof.
  intros H A x u. unfold vector_access. destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  intros [= _ <-]. apply emit; [exact H|unfold ir_access; assemble].
Qed.
Lemma typed t a c s : built s -> clean a -> forall x u, load_typed t a c s = LOk x u -> clean x /\ built u.
Proof.
  intros H A x u. unfold load_typed. destruct (load_op _) as [[k op]|]; [|discriminate].
  pose proof (let_value k (TApp "load" [TAtom op]) [a] s H ltac:(assemble) ltac:(assemble)) as L.
  destruct (l_let _ _ _ _). intros [= <- <-]. exact L.
Qed.

(** The copy loop can nest another loop when a word ends in a short
    piece. Neither loop requires any particular alignment or length. *)
Lemma each {A} (step : c_func_st -> A -> c_func_st) xs s : built s ->
  (forall u x, built u -> built (step u x)) -> built (fold_left step xs s).
Proof. intros H Step. revert s H. induction xs; intros; [assumption|]. apply IHxs. now apply Step. Qed.

Local Opaque l_let l_offset.
Ltac take_pair r proof :=
  let P := fresh "P" in let V := fresh "V" in let B := fresh "B" in
  let v := fresh "v" in let u := fresh "u" in
  pose proof proof as P; destruct r as [v u]; cbn [fst snd] in P; destruct P as [V B]; cbv beta iota zeta.
Ltac take :=
  lazymatch goal with
  | |- context [l_offset ?a ?n ?s] =>
    take_pair (l_offset a n s) (offset a n s ltac:(assumption) ltac:(assumption))
  | |- context [l_let ?k ?op ?args ?s] =>
    take_pair (l_let k op args s) (let_value k op args s ltac:(assumption) ltac:(assemble)
      ltac:(try unfold ir_const; assemble))
  end.

Lemma copy t a b s : built s -> clean a -> clean b -> forall x u, copy_object t a b s = LOk x u -> built u.
Proof.
  intros H A B x u. unfold copy_object. destruct (eightbytes _ _ _); [|discriminate].
  destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  destruct (_ || _); intros [= _ <-].
  - apply emit; [exact H|]. pose proof (global_name "zmemmove"). unfold ir_call,ir_arg,ir_const. assemble.
  - apply each; [exact H|]. intros st eb S. cbv beta iota zeta. take. take.
    destruct (String.eqb _ _).
    + take. now apply write.
    + apply each; [assumption|]. intros sc cp C. cbv beta iota zeta. take. take. take. now apply write.
Qed.

Lemma stores es ws a s : built s -> Forall clean ws -> clean a -> built (store_words es ws a s).
Proof.
  unfold store_words. revert ws s. induction es as [|eb es IH]; intros [|w ws] s H W A; try exact H.
  inversion W; subst. cbv beta iota zeta. take. apply IH; try assumption.
  destruct (_ || _); [now apply write|]. apply each; [assumption|].
  intros sc cp C. cbv beta iota zeta. take. destruct (Z.eqb _ _); [now apply write|].
  take. now apply write.
Qed.

(** A vector store reads all its input words before writing any of
    them. We keep the evidence for those words alongside the state. *)
Lemma collect {A B} (P : B -> Prop) (step : B * c_func_st -> A -> B * c_func_st) xs v s :
  built s -> P v ->
  (forall w u x, built u -> P w -> P (fst (step (w,u) x)) /\ built (snd (step (w,u) x))) ->
  P (fst (fold_left step xs (v,s))) /\ built (snd (fold_left step xs (v,s))).
Proof.
  intros H V Step. revert v s H V. induction xs as [|x xs IH]; intros v s H V; [now split|].
  cbn [fold_left]. specialize (Step v s x H V). destruct (step (v,s) x). apply IH; apply Step.
Qed.

Lemma store t v a s : built s -> clean v -> clean a -> forall x u, store_typed t v a s = LOk x u -> built u.
Proof.
  intros H V A x u. unfold store_typed. destruct t; try solve [now apply copy].
  all: try solve [destruct (store_width _); [intros [= _ <-]; now apply write|discriminate]].
  destruct (eightbytes _ _ _) as [es|]; [|discriminate]. destruct (forallb _ _).
  - match goal with |- context [fold_left ?step es ([],s)] =>
      pose proof (collect (Forall clean) step es [] s H (Forall_nil _)) as All end.
    match type of All with ?P -> _ => assert (Step : P) end.
    { intros ws st eb S W. cbv beta iota zeta. take. take. split; [now constructor|assumption]. }
    specialize (All Step). destruct (fold_left _ _ _) as [ws st]. cbn [fst snd] in All.
    destruct All as [W S]. destruct (vector_access _ _ _ _) eqn:E; [|discriminate].
    pose proof (access _ _ _ _ S A _ _ E) as T. intros [= _ <-].
    match goal with |- built (?loop es (rev ws) ?state) =>
      assert (L : forall ys zs r, built r -> Forall clean zs -> built (loop ys zs r)) end.
    { induction ys; intros [|z zs] r R Zs; try exact R. inversion Zs; subst.
      cbv beta iota zeta. take. apply IHys; [now apply write|assumption]. }
    apply L; [exact T|now apply Forall_rev].
  - destruct (vector_access _ _ _ _) eqn:E; [|discriminate].
    apply copy; [exact (access _ _ _ _ H A _ _ E)|exact V|exact A].
Qed.

(** A partial word starts empty. Each piece either supplies its first
    value or joins a previous value with a shift and an inclusive or. *)
Lemma words es a s : built s -> clean a ->
  Forall clean (fst (load_words es a s)) /\ built (snd (load_words es a s)).
Proof.
  intros H A. unfold load_words.
  match goal with |- context [fold_left ?step es ([],s)] =>
    pose proof (collect (Forall clean) step es [] s H (Forall_nil _)) as All end.
  match type of All with ?P -> _ => assert (Step : P) end.
  { intros ws st eb S W. cbv beta iota zeta. take. destruct (_ || _).
    - take. split; [now constructor|assumption].
    - match goal with |- context [fold_left ?piece ?cs (None,?r)] =>
        pose proof (collect (fun z => match z with Some x => clean x | None => True end)
          piece cs None r ltac:(assumption) I) as Pieces end.
      match type of Pieces with ?P -> _ => assert (Part : P) end.
      { intros cur sc cp C Old. cbv beta iota zeta. take. take.
        destruct (Z.eqb _ _); [|take]; destruct cur; cbn in Old; try take; now split. }
      specialize (Pieces Part). destruct (fold_left _ _ (None,_)) as [[x|] r];
        cbn [fst snd] in Pieces; destruct Pieces as [X R]; split; try assumption;
        constructor; try assumption; unfold ir_const; assemble. }
  specialize (All Step). destruct (fold_left _ _ _) as [ws st]. split; [apply Forall_rev|]; apply All.
Qed.

Lemma lanes_read t a c s : built s -> clean a -> forall xs u,
  lanes_loaded t a c s = LOk xs u -> Forall clean xs /\ built u.
Proof.
  intros H A xs u. unfold lanes_loaded. destruct t; try discriminate.
  destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  match goal with |- ?loop _ _ _ = _ -> _ =>
    assert (L : forall js acc r, built r -> Forall clean acc ->
      loop js acc r = LOk xs u -> Forall clean xs /\ built u) end.
  { induction js as [|j js IH]; intros acc r R C.
    - intros [= <- <-]. split; [now apply Forall_rev|exact R].
    - cbv beta iota zeta. take. destruct (load_typed _ _ _ _) eqn:E; [|discriminate].
      match type of E with load_typed ?ty ?p _ ?st = _ =>
        destruct (typed ty p c st ltac:(assumption) ltac:(assumption) _ _ E) as [X B1] end.
      apply IH; [exact B1|now constructor]. }
  apply L; [exact H|constructor].
Qed.
Lemma lanes_write t a i xs s : built s -> clean a -> Forall clean xs ->
  forall x u, lanes_stored t a i xs s = LOk x u -> built u.
Proof.
  intros H A X x u. unfold lanes_stored. destruct t; try discriminate.
  destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  match goal with |- ?loop _ _ _ = _ -> _ =>
    assert (L : forall ys j r, built r -> Forall clean ys -> loop j ys r = LOk x u -> built u) end.
  { induction ys as [|y ys IH]; intros j r R C.
    - intros [= _ <-]. exact R.
    - inversion C; subst. cbv beta iota zeta. take. destruct (store_typed _ _ _ _) eqn:E; [|discriminate].
      apply IH; [eapply store; [| | |exact E]; assumption|assumption]. }
  now apply L.
Qed.

Lemma clear_bytes n a i sz al s : built s -> clean a -> built (zero_bytes_aux n a i sz al s).
Proof.
  revert i s. induction n; intros i s H A; [exact H|]. cbn [zero_bytes_aux].
  destruct (sz <=? i); [exact H|].
  match goal with |- built (let (_,_) := ?p in _) => destruct p end.
  take. apply IHn; [apply write; [assumption|unfold ir_const; assemble|assumption]|exact A].
Qed.
Lemma zero a t s : built s -> clean a -> forall x u, zero_object a t s = LOk x u -> built u.
Proof.
  intros H A x u. unfold zero_object. destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  intros [= _ <-]. now apply clear_bytes.
Qed.

(** Vector loads and extended floating point arguments need a temporary
    slot. Keeping this premise separate lets parameter setup use the
    store proofs before it supplies the allocation proof. *)
Section Slots.
Hypothesis slot : forall t mn s, built s -> forall x u,
  l_local_slot_min t mn s = LOk x u -> clean x /\ built u.

Lemma load t a c s : built s -> clean a -> forall x ty u,
  loaded_val t a c s = LOk (CVal x ty) u -> clean x /\ built u.
Proof.
  intros H A x ty u. unfold loaded_val. destruct t; try solve [intros [= <- _ <-]; now split].
  all: try solve [destruct (load_typed _ _ _ _) eqn:E; [intros [= <- _ <-]; exact (typed _ _ _ _ H A _ _ E)|discriminate]].
  unfold l_local_slot. destruct (l_local_slot_min _ _ _) as [p r|] eqn:L; [|discriminate].
  destruct (slot _ _ _ H _ _ L) as [P R]. destruct (vector_access _ _ _ _) eqn:E; [|discriminate].
  destruct (copy_object _ _ _ _) eqn:D; [|discriminate]. intros [= <- _ <-].
  split; [exact P|exact (copy _ _ _ _ (access _ _ _ _ R A _ _ E) A P _ _ D)].
Qed.

Lemma abi t v s : built s -> clean v -> forall x u, abi_source t v s = LOk x u -> clean x /\ built u.
Proof.
  intros H V x u. unfold abi_source. destruct t; try solve [intros [= <- <-]; now split].
  match goal with |- (match ?k with _ => _ end) = _ -> _ => destruct k end;
    try solve [intros [= <- <-]; now split].
  unfold l_local_slot. destruct (l_local_slot_min _ _ _) eqn:E; [|discriminate].
  destruct (slot _ _ _ H _ _ E) as [A B]. intros [= <- <-]. split; [exact A|now apply write].
Qed.
Lemma arm t v s : built s -> clean v -> forall x u, arm_value t v s = LOk x u -> clean x /\ built u.
Proof.
  intros H V x u. unfold arm_value. destruct t; try solve [intros [= <- <-]; now split].
  match goal with |- (match ?k with _ => _ end) = _ -> _ => destruct k end;
    first [now apply abi|intros [= <- <-]; now split].
Qed.
End Slots.

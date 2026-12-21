(** This file proves the facts behind the course's chapter
    [The shape](https://filnix.org/course/the-shape/). Around 350 BC
    Aristotle wrote arguments with letters where the nouns had been, and
    asked which of them are good whatever the letters stand for. The file
    says what that question means, answers it for some famous forms, and
    then proves that a small computation answers it for every form.

    The reading of the four kinds of sentence is the modern one, in which
    "all A are B" is true when there are no As. Aristotle takes it for
    granted that there are some. The last section adds that assumption
    back and counts what it changes. *)

From Stdlib Require Import List Bool.
Import ListNotations.

(** ## Forms and worlds

    A form is an argument with letters in place of its nouns. It says
    nothing until a world gives the letters a meaning, and it is valid
    when no world makes its premises true and its conclusion false. *)

(** The three places where a noun can go. *)
Inductive term := A | B | C.

(** The four kinds of sentence that Aristotle's theory is about. The
    subject comes first. *)
Inductive sentence :=
| all_are (s p : term)
| none_are (s p : term)
| some_are (s p : term)
| some_are_not (s p : term).

(** An argument has some premises and one conclusion. *)
Record form := { premises : list sentence; conclusion : sentence }.

(** A world is made of things of any type, and it says of every thing
    whether each of the three nouns applies to it. The answer is always a
    definite yes or no. *)
Definition world (thing : Type) := term -> thing -> bool.

(** What a sentence says about a world. *)
Definition holds {thing : Type} (w : world thing) (s : sentence) : Prop :=
  match s with
  | all_are s p => forall x, w s x = true -> w p x = true
  | none_are s p => forall x, w s x = true -> w p x = false
  | some_are s p => exists x, w s x = true /\ w p x = true
  | some_are_not s p => exists x, w s x = true /\ w p x = false
  end.

(** A form is valid when its conclusion holds in every world where its
    premises do, whatever that world is made of. *)
Definition valid (f : form) : Prop :=
  forall (thing : Type) (w : world thing),
    (forall p, In p (premises f) -> holds w p) -> holds w (conclusion f).

(** ## Three good forms and a tempting one

    The good forms carry the names that medieval teachers gave them. The
    tempting form looks much like [Darii], and Aristotle rejects it with
    an example that is used here as he gave it. *)

(** All A are B and all B are C, so all A are C. *)
Definition Barbara :=
  {| premises := [all_are A B; all_are B C]; conclusion := all_are A C |}.

(** All A are B and no B are C, so no A are C. *)
Definition Celarent :=
  {| premises := [all_are A B; none_are B C]; conclusion := none_are A C |}.

(** Some A are B and all B are C, so some A are C. *)
Definition Darii :=
  {| premises := [some_are A B; all_are B C]; conclusion := some_are A C |}.

(** All A are B and some B are C, so some A are C. *)
Definition Tempting :=
  {| premises := [all_are A B; some_are B C]; conclusion := some_are A C |}.

(** Barbara holds in every world. Whatever is an A is a B, and so it is a
    C, and the proof never asks what the letters mean. *)
Theorem barbara_is_valid : valid Barbara.
Proof.
  intros thing w H x a.
  assert (ab := H (all_are A B) (or_introl eq_refl)).
  assert (bc := H (all_are B C) (or_intror (or_introl eq_refl))).
  exact (bc x (ab x a)).
Qed.

(** Celarent holds in every world, for the same reason. *)
Theorem celarent_is_valid : valid Celarent.
Proof.
  intros thing w H x a.
  assert (ab := H (all_are A B) (or_introl eq_refl)).
  assert (bc := H (none_are B C) (or_intror (or_introl eq_refl))).
  exact (bc x (ab x a)).
Qed.

(** Darii holds in every world. The thing that is both A and B is the
    very thing that is both A and C. *)
Theorem darii_is_valid : valid Darii.
Proof.
  intros thing w H.
  destruct (H (some_are A B) (or_introl eq_refl)) as [x [a b]].
  assert (bc := H (all_are B C) (or_intror (or_introl eq_refl))).
  exists x. split; [exact a | exact (bc x b)].
Qed.

(** Two states a mind can be in. *)
Inductive state := wisdom | ignorance.

(** Aristotle's example. A is ignorance, B is a state, and C is good. *)
Definition aristotles_world : world state := fun t x =>
  match t, x with
  | A, ignorance => true
  | A, wisdom => false
  | B, _ => true
  | C, wisdom => true
  | C, ignorance => false
  end.

(** The tempting form is not valid. All ignorance is a state and some
    states are good, and yet no ignorance is good. *)
Theorem tempting_is_not_valid : ~ valid Tempting.
Proof.
  intros H. destruct (H state aristotles_world) as [x [a c]].
  - intros p [<- | [<- | []]].
    + intros x _. reflexivity.
    + exists wisdom. split; reflexivity.
  - destruct x; discriminate.
Qed.

(** ## Three circles are enough

    Worlds can be of any size, so nobody can look through them all. But
    three nouns sort the things of any world into only eight regions, the
    regions of a diagram with three overlapping circles, and a sentence
    can only ask whether a region is empty. So it is enough to look at
    the 256 ways of leaving some of the eight regions empty. *)

(** A region is given by which of the three circles it lies inside. *)
Record region := { in_A : bool; in_B : bool; in_C : bool }.

(** Whether a region lies inside the circle of a term. *)
Definition inside (t : term) (r : region) : bool :=
  match t with A => in_A r | B => in_B r | C => in_C r end.

(** The eight regions, the last of which is outside every circle. *)
Definition regions : list region :=
  [Build_region true true true; Build_region true true false;
   Build_region true false true; Build_region true false false;
   Build_region false true true; Build_region false true false;
   Build_region false false true; Build_region false false false].

(** Every way of keeping some members of a list and dropping the rest. *)
Fixpoint choices {X : Type} (l : list X) : list (list X) :=
  match l with
  | [] => [[]]
  | x :: l => map (cons x) (choices l) ++ choices l
  end.

(** A diagram is the list of its inhabited regions, and there are 256. *)
Definition diagrams : list (list region) := choices regions.

(** Whether a sentence is true of a diagram, by looking at each inhabited
    region once. *)
Definition shows (d : list region) (s : sentence) : bool :=
  match s with
  | all_are s p => forallb (fun r => implb (inside s r) (inside p r)) d
  | none_are s p => forallb (fun r => implb (inside s r) (negb (inside p r))) d
  | some_are s p => existsb (fun r => inside s r && inside p r) d
  | some_are_not s p => existsb (fun r => inside s r && negb (inside p r)) d
  end.

(** The test looks for a diagram with true premises and a false
    conclusion, and a form passes when there is none. *)
Definition test (f : form) : bool :=
  forallb (fun d => implb (forallb (shows d) (premises f)) (shows d (conclusion f)))
    diagrams.

(** A diagram is itself a world, whose things are its inhabited regions. *)
Definition world_of (d : list region) : world {r | In r d} :=
  fun t x => inside t (proj1_sig x).

(** A sentence is true of a diagram exactly when it holds in that world. *)
Lemma shows_is_holds d s : shows d s = true <-> holds (world_of d) s.
Proof.
  destruct s as [s p | s p | s p | s p]; simpl;
    rewrite ?forallb_forall, ?existsb_exists; unfold world_of; split.
  - intros H [r i]; simpl; intros a. specialize (H r i). rewrite a in H. exact H.
  - intros H r i. specialize (H (exist _ r i)). simpl in H.
    destruct (inside s r); [exact (H eq_refl) | reflexivity].
  - intros H [r i]; simpl; intros a. specialize (H r i). rewrite a in H.
    apply negb_true_iff. exact H.
  - intros H r i. specialize (H (exist _ r i)). simpl in H.
    destruct (inside s r); [rewrite (H eq_refl)|]; reflexivity.
  - intros [r [i H]]. exists (exist _ r i). apply andb_true_iff. exact H.
  - intros [[r i] H]. exists r. split; [exact i | apply andb_true_iff; exact H].
  - intros [r [i H]]. exists (exist _ r i). apply andb_true_iff in H as [a b].
    split; [exact a | apply negb_true_iff; exact b].
  - intros [[r i] [a b]]. exists r. split; [exact i|]. simpl in a, b.
    rewrite a, b. reflexivity.
Qed.

(** The region in which a thing of any world falls. *)
Definition place {thing} (w : world thing) (x : thing) : region :=
  Build_region (w A x) (w B x) (w C x).

(** A thing's region remembers all that the three nouns say of it. *)
Lemma inside_place {thing} (w : world thing) t x : inside t (place w x) = w t x.
Proof. destruct t; reflexivity. Qed.

(** Whether two regions are the same one. *)
Definition same (r q : region) : bool :=
  eqb (in_A r) (in_A q) && eqb (in_B r) (in_B q) && eqb (in_C r) (in_C q).

(** The comparison is right. *)
Lemma same_is_equal r q : same r q = true <-> r = q.
Proof.
  destruct r as [[] [] []], q as [[] [] []]; split; intros H;
    reflexivity || discriminate H.
Qed.

(** The members of a list that pass a check are one of its choices. *)
Lemma filter_is_a_choice {X} (f : X -> bool) l : In (filter f l) (choices l).
Proof.
  induction l as [|x l IH]; simpl; [left; reflexivity|].
  apply in_or_app. destruct (f x); [left; apply in_map; exact IH | right; exact IH].
Qed.

(** Every list of regions, in any order and with any repetitions, has the
    same members as one of the 256 diagrams. *)
Lemma some_diagram_matches (l : list region) :
  exists d, In d diagrams /\ forall r, In r d <-> In r l.
Proof.
  exists (filter (fun r => existsb (same r) l) regions).
  split; [apply filter_is_a_choice|].
  intros r. rewrite filter_In, existsb_exists. split.
  - intros [_ [q [i H]]]. apply same_is_equal in H. subst q. exact i.
  - intros i. split; [destruct r as [[] [] []]; simpl; tauto|].
    exists r. split; [exact i | apply same_is_equal; reflexivity].
Qed.

(** For each premise that says "some", one thing that makes it true. The
    sentences that say "all" or "no" need no such witness. *)
Lemma witnesses {thing} (w : world thing) (ps : list sentence) :
  (forall p, In p ps -> holds w p) ->
  exists xs : list thing, forall d,
    (forall r, In r d -> exists x, r = place w x) ->
    (forall x, In x xs -> In (place w x) d) ->
    forall p, In p ps -> shows d p = true.
Proof.
  induction ps as [|p ps IH]; intros H.
  - exists []. intros d _ _ p [].
  - destruct IH as [xs IH]; [intros q i; apply H; right; exact i|].
    assert (hp := H p (or_introl eq_refl)).
    assert (step : exists ys : list thing, forall d,
      (forall r, In r d -> exists x, r = place w x) ->
      (forall x, In x ys -> In (place w x) d) -> shows d p = true).
    { destruct p as [s q | s q | s q | s q]; simpl in hp.
      - exists []. intros d from _. apply forallb_forall. intros r i.
        destruct (from r i) as [x ->]. rewrite !inside_place.
        specialize (hp x). destruct (w s x); [exact (hp eq_refl) | reflexivity].
      - exists []. intros d from _. apply forallb_forall. intros r i.
        destruct (from r i) as [x ->]. rewrite !inside_place.
        specialize (hp x). destruct (w s x); [rewrite (hp eq_refl)|]; reflexivity.
      - destruct hp as [x [a b]]. exists [x]. intros d _ has. apply existsb_exists.
        exists (place w x). split; [apply has; left; reflexivity|].
        rewrite !inside_place, a, b. reflexivity.
      - destruct hp as [x [a b]]. exists [x]. intros d _ has. apply existsb_exists.
        exists (place w x). split; [apply has; left; reflexivity|].
        rewrite !inside_place, a, b. reflexivity. }
    destruct step as [ys step]. exists (ys ++ xs).
    intros d from has q [<- | i].
    + apply step; [exact from | intros x j; apply has, in_or_app; left; exact j].
    + apply (IH d from); [intros x j; apply has, in_or_app; right; exact j | exact i].
Qed.

(** The test is right about every form. If a form passes, its conclusion
    holds in every world where its premises do, even an endless one. If it
    fails, some diagram is a world that refutes it. *)
Theorem test_decides_validity f : test f = true <-> valid f.
Proof.
  unfold test. rewrite forallb_forall. split.
  - intros pass thing w H. destruct (witnesses w (premises f) H) as [xs W].
    (* The conclusion can be read off the diagram of any list of things
       that includes the witnesses. *)
    assert (look : forall ys, exists d, shows d (conclusion f) = true /\
      (forall r, In r d -> exists x, r = place w x) /\
      forall x, In x ys -> In (place w x) d).
    { intros ys. destruct (some_diagram_matches (map (place w) (ys ++ xs))) as [d [i M]].
      assert (from : forall r, In r d -> exists x, r = place w x).
      { intros r j. apply M, in_map_iff in j as [x [<- _]]. exists x. reflexivity. }
      assert (has : forall x, In x (ys ++ xs) -> In (place w x) d).
      { intros x j. apply M, in_map. exact j. }
      exists d. split; [|split; [exact from|]].
      - specialize (pass d i).
        rewrite (proj2 (forallb_forall _ _)) in pass; [exact pass|].
        apply W; [exact from|]. intros x j. apply has, in_or_app. right. exact j.
      - intros x j. apply has, in_or_app. left. exact j. }
    destruct (conclusion f) as [s p | s p | s p | s p]; simpl.
    + intros x a. destruct (look [x]) as [d [S [_ has]]].
      simpl in S. rewrite forallb_forall in S.
      specialize (S _ (has x (or_introl eq_refl))).
      rewrite !inside_place, a in S. exact S.
    + intros x a. destruct (look [x]) as [d [S [_ has]]].
      simpl in S. rewrite forallb_forall in S.
      specialize (S _ (has x (or_introl eq_refl))).
      rewrite !inside_place, a in S. apply negb_true_iff. exact S.
    + destruct (look []) as [d [S [from _]]].
      simpl in S. apply existsb_exists in S as [r [i S]].
      destruct (from r i) as [x ->]. rewrite !inside_place in S.
      exists x. apply andb_true_iff. exact S.
    + destruct (look []) as [d [S [from _]]].
      simpl in S. apply existsb_exists in S as [r [i S]].
      destruct (from r i) as [x ->]. rewrite !inside_place in S.
      apply andb_true_iff in S as [a b].
      exists x. split; [exact a | apply negb_true_iff; exact b].
  - intros V d _. destruct (forallb (shows d) (premises f)) eqn:P; [simpl|reflexivity].
    apply shows_is_holds, V. intros p i. apply shows_is_holds.
    rewrite forallb_forall in P. exact (P p i).
Qed.

(** ## What Aristotle takes for granted

    Aristotle lets "all A are B" imply that some A is B, so he supposes
    that every noun has something it applies to. In the modern reading
    that supposition is three more premises, and it matters. *)

(** All A are B and all B are C, so some A are C. *)
Definition Barbari :=
  {| premises := [all_are A B; all_are B C]; conclusion := some_are A C |}.

(** The same argument with the assumption that every noun applies to
    something. *)
Definition nobody_missing (f : form) : form :=
  {| premises := some_are A A :: some_are B B :: some_are C C :: premises f;
     conclusion := conclusion f |}.

(** Without the assumption Barbari fails, and with it Barbari is valid.
    The computation settles both. *)
Theorem barbari_needs_an_A : ~ valid Barbari /\ valid (nobody_missing Barbari).
Proof.
  split; [intros V; apply test_decides_validity in V; discriminate V|].
  apply test_decides_validity. reflexivity.
Qed.

(** The four sentences that can relate two terms in a given order. *)
Definition kinds (s p : term) : list sentence :=
  [all_are s p; none_are s p; some_are s p; some_are_not s p].

(** The 256 classical forms. One premise relates A and B, the other
    relates B and C, each in either order, and the conclusion is about A
    and C. *)
Definition classical_forms : list form :=
  flat_map (fun p => flat_map (fun q => map (fun c =>
      {| premises := [p; q]; conclusion := c |})
    (kinds A C)) (kinds B C ++ kinds C B)) (kinds A B ++ kinds B A).

(** Of the 256 forms, 15 are valid in the modern reading, and 24 when
    every noun applies to something. *)
Theorem how_many_are_valid :
  length classical_forms = 256 /\
  length (filter test classical_forms) = 15 /\
  length (filter (fun f => test (nobody_missing f)) classical_forms) = 24.
Proof. repeat split; vm_compute; reflexivity. Qed.

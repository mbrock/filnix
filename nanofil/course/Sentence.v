(** This file proves the facts behind the course's chapter
    [The sentence](https://filnix.org/course/the-sentence/). Kurt Gödel
    found that a consistent system of arithmetic leaves some true sentence
    unproved. The sentence says of itself that the system does not prove
    it, and most of his work went into writing such a sentence down.

    The file builds one in a language that is much smaller than
    arithmetic. A sentence is a slip of paper that holds a photograph of
    another slip, and it says whether a machine prints a certain slip. The
    machine stands for the system, and printing stands for
    [[formal-proof|proving]]. Arithmetic has no photographs, so Gödel had
    to number the sentences and the proofs instead, and that work is not
    done here. What remains is the argument about the finished sentence. *)

(** ## Slips and photographs

    A slip carries a phrase, such as “is never printed”, and has one frame
    for a photograph. The phrase is about the slip in the photograph, or
    about the slip we get by completing that one. *)

Section Slips.

(** The language may have any other words besides the ones we need. *)
Variable word : Type.

(** What a slip can say about another slip. *)
Inductive phrase :=
| Printed
| Word (w : word)
| Not (p : phrase).

(** Which slip the phrase is about. [AsShown] means the slip in the
    photograph. [Completed] means that slip with a photograph of itself
    put in its frame. *)
Inductive look := AsShown | Completed.

(** A slip has a phrase, a way of looking, and a frame, which is empty or
    holds a photograph. *)
Inductive slip :=
| Slip (says : phrase) (at_it : look) (frame : option slip).

(** To complete a slip is to put a photograph of it, as it is now, in its
    own frame. *)
Definition complete (s : slip) : slip :=
  match s with Slip p l _ => Slip p l (Some s) end.

(** The slip that is spoken about when the photograph shows [s]. *)
Definition spoken_of (l : look) (s : slip) : slip :=
  match l with AsShown => s | Completed => complete s end.

(** A photograph is always smaller than the slip that holds it, so no slip
    holds a photograph of itself as it is. This is the obstacle that a
    sentence about itself has to get around. *)
Theorem no_slip_holds_itself s : forall p l, Slip p l (Some s) <> s.
Proof.
  revert s. fix IH 1. intros [q m [t|]] p l H.
  - injection H as _ _ H. exact (IH t q m H).
  - discriminate H.
Qed.

(** ## What a slip says

    The truth of a slip depends on what the machine prints and on what the
    other words mean. Both are given from outside, and the definitions
    work for every choice of them. *)

Variable prints : slip -> Prop.
Variable means : word -> slip -> Prop.

(** When a phrase is true of a slip. *)
Fixpoint holds (p : phrase) (s : slip) : Prop :=
  match p with
  | Printed => prints s
  | Word w => means w s
  | Not q => ~ holds q s
  end.

(** When a slip is true. A slip with an empty frame says nothing, so it is
    not true. *)
Definition true_slip (s : slip) : Prop :=
  match s with
  | Slip p l (Some shown) => holds p (spoken_of l shown)
  | Slip _ _ None => False
  end.

(** ## A sentence about itself

    The way around the obstacle is to describe the slip instead of showing
    it. Write a phrase on a slip that looks at things completed, leave the
    frame empty, and then complete the slip. *)

(** The slip that says [p] of itself. *)
Definition of_itself (p : phrase) : slip := complete (Slip p Completed None).

(** The diagonal lemma of this language: whatever the phrase [p] is, the
    slip [of_itself p] is true exactly when [p] holds of that very slip. *)
Theorem speaks_of_itself p : true_slip (of_itself p) <-> holds p (of_itself p).
Proof. split; exact (fun h => h). Qed.

(** Gödel's sentence, as a slip. It says that the machine never prints it. *)
Definition unprinted : slip := of_itself (Not Printed).

(** ## The slip the machine leaves out

    We assume only that the machine is truthful. Nothing is said about how
    clever it is or how long it runs. *)

(** A truthful machine prints no slip that is not true. *)
Definition truthful : Prop := forall s, prints s -> true_slip s.

(** A truthful machine never prints the slip, and so the slip is true. *)
Theorem true_and_never_printed : truthful -> true_slip unprinted /\ ~ prints unprinted.
Proof.
  intros honest.
  assert (no : ~ prints unprinted) by (intros yes; exact (honest _ yes yes)).
  exact (conj no no).
Qed.

(** The slip that says the opposite. It drops a “not” if there is one. *)
Definition opposite (s : slip) : slip :=
  match s with
  | Slip (Not p) l f => Slip p l f
  | Slip p l f => Slip (Not p) l f
  end.

(** A truthful machine does not print the opposite slip either, so it
    leaves the question open. *)
Theorem never_settled : truthful -> ~ prints unprinted /\ ~ prints (opposite unprinted).
Proof.
  intros honest. destruct (true_and_never_printed honest) as [_ no].
  split; [exact no | intros yes; exact (no (honest _ yes))].
Qed.

(** ## Without speaking of truth

    Gödel's published theorem does not mention truth. It asks that the
    system be consistent and that its proofs can be checked, so that when
    a sentence has a proof, the system can also prove that it has one. *)

(** A consistent machine never prints a slip and its opposite. *)
Definition consistent : Prop := forall s, ~ (prints s /\ prints (opposite s)).

(** A machine keeps records if, after printing a slip, it also prints the
    slips that say it was printed. *)
Definition keeps_records : Prop :=
  forall l s, prints (spoken_of l s) -> prints (Slip Printed l (Some s)).

(** Consistency and records are enough. If the machine printed the slip,
    its records would contain the opposite. *)
Theorem consistency_is_enough :
  consistent -> keeps_records -> true_slip unprinted /\ ~ prints unprinted.
Proof.
  intros sane records.
  assert (no : ~ prints unprinted).
  { intros yes. exact (sane unprinted (conj yes (records Completed _ yes))). }
  exact (conj no no).
Qed.

(** ## Why truth is different

    The language can speak of printing and stay out of trouble. It cannot
    speak of its own truth, whatever words we add to it, because then some
    slip would say of itself that it is not true. *)

(** No phrase holds of exactly the true slips. This is Tarski's theorem
    for this language. *)
Theorem truth_cannot_be_said : ~ exists p, forall s, holds p s <-> true_slip s.
Proof.
  intros [p says_true].
  pose (liar := of_itself (Not p)).
  assert (no : ~ true_slip liar).
  { intros yes. exact (yes (proj2 (says_true liar) yes)). }
  exact (no (fun h => no (proj1 (says_true liar) h))).
Qed.

End Slips.

(** ## The machine on the page

    The theorems would be worth little if no machine satisfied their
    assumptions. The machine in the chapter does. It prints a slip when it
    has found out that the slip is true, and it turns a slip down when it
    has found out that it will never print it. *)

Arguments Slip {word}.
Arguments Printed {word}.
Arguments Not {word}.
Arguments spoken_of {word}.
Arguments opposite {word}.

(** The rules by which the machine prints slips and turns them down. *)
Inductive prints_it {word : Type} : slip word -> Prop :=
| record l s : prints_it (spoken_of l s) -> prints_it (Slip Printed l (Some s))
| notice l s : turns_down (spoken_of l s) -> prints_it (Slip (Not Printed) l (Some s))
with turns_down {word : Type} : slip word -> Prop :=
| blank p l : turns_down (Slip p l None)
| no_record l s : turns_down (spoken_of l s) -> turns_down (Slip Printed l (Some s))
| too_late l s : prints_it (spoken_of l s) -> turns_down (Slip (Not Printed) l (Some s)).

(** The machine keeps its word: it never prints a slip that it has turned
    down. *)
Lemma turned_down_for_good {word} (s : slip word) :
  prints_it s -> turns_down s -> False.
Proof.
  revert s.
  fix print_first 2 with (down_first (s : slip word) (d : turns_down s) {struct d} : prints_it s -> False).
  - intros s [l t yes | l t no] down; inversion down; subst.
    + exact (print_first _ yes H0).
    + exact (down_first _ no H0).
  - intros s d yes. destruct d as [p l | l t no | l t p]; inversion yes; subst.
    + exact (down_first _ no H0).
    + exact (print_first _ p H0).
Qed.

(** Every slip that the machine prints is true. *)
Theorem page_machine_is_truthful word means :
  truthful word prints_it means.
Proof.
  intros s [l t yes | l t no]; simpl; [exact yes|].
  intros yes. exact (turned_down_for_good _ yes no).
Qed.

(** The machine is also consistent and keeps records, so both versions of
    the theorem apply to it. *)
Theorem page_machine_is_consistent word :
  consistent word prints_it /\ keeps_records word prints_it.
Proof.
  split; [|exact record].
  intros s [[l t yes | l t no] other]; simpl in other; inversion other; subst.
  - exact (turned_down_for_good _ yes H0).
  - exact (turned_down_for_good _ H0 no).
Qed.

(** This file proves the facts behind the course's chapter
    [The wheel](https://filnix.org/course/the-wheel/). The chapter asks
    whether a dispute can be settled by calculating. For one small
    language the answer is yes, and this file writes the calculation down
    and proves that it gives the right answer.

    The language has letters, each of which stands for a sentence that is
    true or false, and the words "not", "and" and "or". A claim in it
    mentions finitely many letters, so there are finitely many ways to
    make them true or false. The calculation tries them all. *)

From Stdlib Require Import Bool List Arith ZArith Lia.
Import ListNotations.

(** ## Boole's odd law

    Boole wrote logic as algebra and found that his symbols obey a law
    that numbers in general do not, which is that x times x is x. He
    then asked which numbers do obey it. *)

(** Among the integers, zero and one are the only numbers that equal
    their own squares. *)
Theorem only_zero_and_one (x : Z) : (x * x = x <-> x = 0 \/ x = 1)%Z.
Proof. nia. Qed.

(** ## Claims and what they mean

    A claim has no truth of its own while its letters are open. It gets
    one when somebody says which letters are true, and that choice is
    called a position, after the position of a set of wheels. *)

(** A claim is a letter, or it is built from smaller claims. Letters are
    numbered, so there is always another one. *)
Inductive claim : Type :=
| Letter (n : nat)
| Not (c : claim)
| And (c d : claim)
| Or (c d : claim).

(** A position says of every letter whether it is true. *)
Definition position : Type := nat -> bool.

(** The meaning of a claim at a position is true or false, and it is
    worked out from the meanings of its parts. *)
Fixpoint meaning (p : position) (c : claim) : bool :=
  match c with
  | Letter n => p n
  | Not c => negb (meaning p c)
  | And c d => meaning p c && meaning p d
  | Or c d => meaning p c || meaning p d
  end.

(** ## The same meaning, as arithmetic

    If true is written 1 and false is written 0, then "and" is
    multiplication, and the other two words are simple sums. This is the
    sense in which logic is an algebra. *)

(** The number that stands for true is 1, and the one for false is 0. *)
Definition digit (b : bool) : Z := if b then 1%Z else 0%Z.

(** The reckoning reads a claim as a sum to be done on numbers. *)
Fixpoint reckon (x : nat -> Z) (c : claim) : Z :=
  match c with
  | Letter n => x n
  | Not c => 1 - reckon x c
  | And c d => reckon x c * reckon x d
  | Or c d => reckon x c + reckon x d - reckon x c * reckon x d
  end%Z.

(** Doing the sum gives 1 when the claim is true and 0 when it is
    false. *)
Theorem reckoning_is_meaning (p : position) (c : claim) :
  reckon (fun n => digit (p n)) c = digit (meaning p c).
Proof.
  induction c as [n | c IH | c IHc d IHd | c IHc d IHd]; simpl;
    [reflexivity | rewrite IH | rewrite IHc, IHd | rewrite IHc, IHd].
  - destruct (meaning p c); reflexivity.
  - destruct (meaning p c), (meaning p d); reflexivity.
  - destruct (meaning p c), (meaning p d); reflexivity.
Qed.

(** ## Turning through the positions

    There are endlessly many letters, so there are endlessly many
    positions. A claim cannot tell most of them apart, because it looks
    only at the letters it mentions. *)

(** These are the letters that a claim mentions, with repetitions. *)
Fixpoint mentions (c : claim) : list nat :=
  match c with
  | Letter n => [n]
  | Not c => mentions c
  | And c d | Or c d => mentions c ++ mentions d
  end.

(** This is the same list with every letter once. *)
Definition letters (c : claim) : list nat := nodup Nat.eq_dec (mentions c).

(** Turning one wheel changes one letter and leaves the others alone. *)
Definition turn (n : nat) (b : bool) (p : position) : position :=
  fun m => if m =? n then b else p m.

(** To turn through all positions of some letters, set the first letter
    to true and go through all positions of the rest, and then set it to
    false and go through them again. *)
Fixpoint positions (ls : list nat) : list position :=
  match ls with
  | [] => [fun _ => false]
  | n :: ls => map (turn n true) (positions ls) ++ map (turn n false) (positions ls)
  end.

(** The machine tries a claim at every position of its letters, and says
    yes when the claim holds at all of them. *)
Definition settle (c : claim) : bool :=
  forallb (fun p => meaning p c) (positions (letters c)).

(** ## Why the machine is right

    The machine visits a short list of positions, and a claim is about
    all of them. The gap closes in two steps. Two positions that agree on
    the letters a claim mentions give it the same meaning, and every
    position agrees with one that the machine visits. *)

(** A claim means the same at two positions that agree on its letters. *)
Lemma only_its_letters_matter (p q : position) (c : claim) :
  (forall n, In n (mentions c) -> p n = q n) -> meaning p c = meaning q c.
Proof.
  induction c as [n | c IH | c IHc d IHd | c IHc d IHd]; simpl; intros H.
  - apply H. left. reflexivity.
  - rewrite IH by exact H. reflexivity.
  - rewrite IHc, IHd by (intros n Hn; apply H, in_or_app; tauto). reflexivity.
  - rewrite IHc, IHd by (intros n Hn; apply H, in_or_app; tauto). reflexivity.
Qed.

(** Every position agrees, on the given letters, with a visited one. *)
Lemma every_position_is_visited (p : position) (ls : list nat) :
  exists q, In q (positions ls) /\ forall n, In n ls -> p n = q n.
Proof.
  induction ls as [| m ls [q [Hq E]]]; simpl.
  - exists (fun _ => false). split; [left; reflexivity | intros n []].
  - exists (turn m (p m) q). split.
    + apply in_or_app. destruct (p m); [left | right]; apply in_map; exact Hq.
    + intros n Hn. unfold turn. destruct (Nat.eqb_spec n m) as [-> | D];
        [reflexivity|].
      destruct Hn as [-> | Hn]; [contradiction | exact (E n Hn)].
Qed.

(** The machine says yes exactly when the claim is true at every
    position, including all those that it never visited. *)
Theorem settle_is_right (c : claim) :
  settle c = true <-> forall p, meaning p c = true.
Proof.
  unfold settle. rewrite forallb_forall. split; [| intros H p _; apply H].
  intros H p. destruct (every_position_is_visited p (letters c)) as [q [Hq E]].
  rewrite (only_its_letters_matter p q c); [exact (H q Hq)|].
  intros n Hn. apply E, nodup_In, Hn.
Qed.

(** So every dispute in this language ends. Either the claim is true at
    every position, or there is a position to point at where it fails. *)
Theorem every_dispute_ends (c : claim) :
  (forall p, meaning p c = true) \/ (exists p, meaning p c = false).
Proof.
  destruct (settle c) eqn:E; [left; apply settle_is_right, E | right].
  unfold settle in E. induction (positions (letters c)) as [| p ps IH];
    [discriminate E|].
  simpl in E. destruct (meaning p c) eqn:M; [exact (IH E) | exists p; exact M].
Qed.

(** ## What it costs

    The machine is right, and it is slow. Each new letter doubles the
    work, because everything has to be tried once with the letter true
    and once with it false. *)

(** One more letter means twice as many positions. *)
Theorem one_more_letter_doubles (n : nat) (ls : list nat) :
  length (positions (n :: ls)) = 2 * length (positions ls).
Proof. simpl. rewrite length_app, !length_map. lia. Qed.

(** The number of positions is two to the number of letters. *)
Theorem how_many_positions (ls : list nat) :
  length (positions ls) = 2 ^ length ls.
Proof.
  induction ls as [| n ls IH]; [reflexivity|].
  rewrite one_more_letter_doubles, IH. reflexivity.
Qed.

(** ## The dispute on the page

    The page argues about a chain of sentences. The claim "if c then d"
    is written as "not c, or d", which is false only when c is true and
    d is not. *)

(** This is the usual reading of "if" by truth and falsehood alone. *)
Definition If (c d : claim) : claim := Or (Not c) d.

(** If the bell makes the dog bark and the barking wakes the baby, then
    the bell wakes the baby. The machine says yes. *)
Example forward :
  settle (If (And (If (Letter 0) (Letter 1)) (If (Letter 1) (Letter 2)))
             (If (Letter 0) (Letter 2))) = true.
Proof. reflexivity. Qed.

(** Under the same conditions the baby may wake with no bell. The machine
    says no. *)
Example backward :
  settle (If (And (If (Letter 0) (Letter 1)) (If (Letter 1) (Letter 2)))
             (If (Letter 2) (Letter 0))) = false.
Proof. reflexivity. Qed.

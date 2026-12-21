(** This file proves the facts behind the course's chapter
    [The tape](https://filnix.org/course/the-tape/). The question is what it
    means to follow a rule, and whether rules can always tell us where other
    rules lead. The answer has two parts: a machine simple enough that
    nobody can doubt what following its rules means, and a question about
    such machines that no such machine answers.

    The machine works on a tape of squares and looks at one square at a
    time. Its whole behaviour is a finite table of lines. The machines
    are close to the ones Alan Turing described in 1936, but they are not
    copied from his paper: his machines write out endless decimals, and
    ours are started on a word and may stop. *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

(** ## The tape and the table

    A person who computes on squared paper sees one symbol, remembers one
    of a few things, writes, and moves to a neighbouring square. The
    definitions here say that and nothing more. *)

(** A square is blank, or it holds a zero or a one. *)
Inductive symbol := Blank | Zero | One.

(** After writing, the computer moves one square to the left or right. *)
Inductive move := Left | Right.

(** A line of the table is read aloud as: in this state, seeing this
    symbol, write that symbol, move that way, and go on in that state.
    States are only numbers, so they carry no meaning of their own. *)
Record line := Line { state : nat; seen : symbol; written : symbol; way : move; next : nat }.

(** A machine is its table. Work begins in state 0. *)
Definition table := list line.

(** A moment in the work is the state, the square under the eye, and the
    squares on both sides, nearest first. Every square beyond the lists is
    blank, so the tape has no end. *)
Record moment := Moment { mind : nat; before : list symbol; here : symbol; after : list symbol }.

(** Two symbols are compared by looking at them. *)
Definition same (a b : symbol) : bool :=
  match a, b with Blank, Blank | Zero, Zero | One, One => true | _, _ => false end.

(** The computer uses the first line that has its state and its symbol. *)
Fixpoint find_line (t : table) (q : nat) (s : symbol) : option line :=
  match t with
  | [] => None
  | l :: rest => if (state l =? q) && same (seen l) s then Some l else find_line rest q s
  end.

(** Doing what a line says changes one square and moves by one square. *)
Definition obey (l : line) (m : moment) : moment :=
  match way l with
  | Left => Moment (next l) (tl (before m)) (hd Blank (before m)) (written l :: after m)
  | Right => Moment (next l) (written l :: before m) (hd Blank (after m)) (tl (after m))
  end.

(** One step finds the line and obeys it. When the table has no line for
    this moment there is nothing to do, and the machine has stopped. *)
Definition step (t : table) (m : moment) : option moment :=
  match find_line t (mind m) (here m) with
  | Some l => Some (obey l m)
  | None => None
  end.

(** The moment after [n] steps, or the last one if the machine has stopped
    before that. *)
Fixpoint run (t : table) (n : nat) (m : moment) : moment :=
  match n with
  | 0 => m
  | S n => match step t m with Some m' => run t n m' | None => m end
  end.

(** At the start a word is on the tape and the eye is on its first letter. *)
Definition start (word : list symbol) : moment := Moment 0 [] (hd Blank word) (tl word).

(** A machine stops on a word when, after some number of steps, no line of
    its table applies. *)
Definition stops (t : table) (word : list symbol) : Prop :=
  exists n, step t (run t n (start word)) = None.

(** ## Three machines

    These are machines that the reader of the chapter runs. For each of
    them we can say what it does, and each needs a proof of its own. *)

(** The first machine walks to the end of a number written in zeros and
    ones, turns, and carries. Its six lines never mention numbers. *)
Definition add_one : table :=
  [ Line 0 Zero Zero Right 0; Line 0 One One Right 0; Line 0 Blank Blank Left 1;
    Line 1 One Zero Left 1; Line 1 Zero One Left 2; Line 1 Blank One Left 2 ].

(** The letter for a binary digit. *)
Definition digit (b : bool) : symbol := if b then One else Zero.

(** The number that a row of digits stands for, last digit first. *)
Fixpoint value (l : list symbol) : nat :=
  match l with
  | One :: l => 1 + 2 * value l
  | Zero :: l => 2 * value l
  | _ => 0
  end.

(** Everything on the tape, read from the right end to the left. *)
Definition from_the_right (m : moment) : list symbol := rev (after m) ++ here m :: before m.

(** Blank squares at the right end do not belong to the number. *)
Fixpoint skip_blanks (l : list symbol) : list symbol :=
  match l with Blank :: l => skip_blanks l | _ => l end.

(** The number written on the tape. *)
Definition number (m : moment) : nat := value (skip_blanks (from_the_right m)).

Lemma run_more t a b m : run t (a + b) m = run t b (run t a m).
Proof.
  revert m. induction a as [|a IH]; intros m; simpl; [reflexivity|].
  destruct (step t m) eqn:E; [apply IH|]. destruct b; simpl; [reflexivity|]. now rewrite E.
Qed.

Lemma walk_right ds bs : 
  run add_one (S (length ds)) (Moment 0 bs (hd Blank (map digit ds)) (tl (map digit ds)))
  = Moment 1 (tl (rev (map digit ds) ++ bs)) (hd Blank (rev (map digit ds) ++ bs)) [Blank].
Proof.
  revert bs. induction ds as [|d ds IH]; intros bs; [reflexivity|].
  replace (run _ _ _) with
    (run add_one (S (length ds)) (Moment 0 (digit d :: bs) (hd Blank (map digit ds)) (tl (map digit ds))))
    by now destruct d.
  rewrite IH. simpl. now rewrite <- app_assoc.
Qed.

Lemma skip_zeros n l : skip_blanks (Blank :: repeat Zero n ++ One :: l) = repeat Zero n ++ One :: l.
Proof. now destruct n. Qed.

Lemma value_zeros n l : value (repeat Zero n ++ l) = 2 ^ n * value l.
Proof.
  induction n as [|n IH]; [simpl; lia|]. rewrite Nat.pow_succ_r', <- Nat.mul_assoc, <- IH. reflexivity.
Qed.

Lemma value_digits_end ds l : value (map digit ds ++ Blank :: l) = value (map digit ds).
Proof. induction ds as [|[] ds IH]; simpl; auto; now rewrite IH. Qed.

Lemma carry ds : forall k,
  exists n, step add_one (run add_one n (Moment 1 (tl (map digit ds)) (hd Blank (map digit ds)) (repeat Zero k ++ [Blank]))) = None
    /\ number (run add_one n (Moment 1 (tl (map digit ds)) (hd Blank (map digit ds)) (repeat Zero k ++ [Blank])))
       = 2 ^ k * S (value (map digit ds)).
Proof.
  assert (rz : forall k, rev (repeat Zero k) = repeat Zero k).
  { induction k as [|k IH]; [reflexivity|]. simpl. rewrite IH. symmetry. apply repeat_cons. }
  induction ds as [|[] ds IH]; intros k.
  - exists 1. split; [reflexivity|]. unfold number, from_the_right. cbn [run step find_line].
    simpl. rewrite rev_app_distr, rz. simpl. rewrite <- app_assoc. simpl.
    destruct k; simpl; [reflexivity|]. rewrite value_zeros. simpl. lia.
  - destruct (IH (S k)) as [n [H1 H2]]. exists (S n). split; [exact H1|].
    etransitivity; [exact H2|]. simpl. lia.
  - exists 1. split; [now destruct ds as [|[] ds]|]. unfold number, from_the_right.
    simpl. rewrite rev_app_distr, rz. simpl. rewrite <- app_assoc. simpl.
    assert (E : value (One :: hd Blank (map digit ds) :: tl (map digit ds)) = S (2 * value (map digit ds)))
      by now destruct ds as [|[] ds].
    destruct k; [etransitivity; [exact E|]; simpl; lia|].
    change (value (repeat Zero (S k) ++ One :: hd Blank (map digit ds) :: tl (map digit ds)) = 2 ^ S k * S (2 * value (map digit ds))).
    now rewrite value_zeros, E.
Qed.

(** Whatever number is written on the tape, the machine stops, and the
    number then on the tape is greater by one. The word [ds] is any list
    of binary digits, written with the first digit on the left. *)
Theorem add_one_adds_one (ds : list bool) :
  exists n, step add_one (run add_one n (start (map digit ds))) = None
    /\ number (run add_one n (start (map digit ds))) = S (value (rev (map digit ds))).
Proof.
  destruct (carry (rev ds) 0) as [n [H1 H2]]. exists (S (length ds) + n).
  unfold start. rewrite run_more, walk_right, app_nil_r, <- map_rev. split; [exact H1|].
  etransitivity; [exact H2|]. simpl. lia.
Qed.

(** The second machine paces between the ends of a row of ones and makes
    the row longer at each end. It would stop if it ever saw a zero. *)
Definition pacer : table :=
  [ Line 0 One One Right 0; Line 0 Blank One Left 1;
    Line 1 One One Left 1; Line 1 Blank One Right 0 ].

(** Started on the blank tape, the pacer never stops. Watching it cannot
    show this. The proof finds something that stays true for ever, which is
    that no zero is on the tape. *)
Theorem pacer_never_stops : ~ stops pacer [].
Proof.
  set (fine := fun m => mind m < 2 /\ here m <> Zero /\ ~ In Zero (before m) /\ ~ In Zero (after m)).
  assert (keep : forall m, fine m -> exists m', step pacer m = Some m' /\ fine m').
  { intros [q b h a] (Q & H & B & A). simpl in *.
    assert (hd_ok : forall l, ~ In Zero l -> hd Blank l <> Zero) by (intros [|x l] N; simpl in *; [discriminate|tauto]).
    assert (tl_ok : forall l, ~ In Zero l -> ~ In Zero (tl l)) by (intros [|x l] N; simpl in *; tauto).
    assert (cons_ok : forall l, ~ In Zero l -> ~ In Zero (One :: l)) by (intros l N [E|E]; [discriminate E|tauto]).
    destruct q as [|[|q]]; [| |lia]; destruct h; try tauto;
      (eexists; split; [reflexivity|]; refine (conj _ (conj _ (conj _ _)));
       [simpl; lia | apply hd_ok; assumption | first [apply cons_ok | apply tl_ok]; assumption
       | first [apply cons_ok | apply tl_ok]; assumption]). }
  intros [n H]. assert (F : fine (start [])) by (unfold fine; simpl; repeat split; auto; discriminate).
  revert F H. generalize (start []). induction n as [|n IH]; intros m F H.
  - destruct (keep m F) as [m' [E _]]. simpl in H. congruence.
  - destruct (keep m F) as [m' [E F']]. simpl in H. rewrite E in H. exact (IH m' F' H).
Qed.

(** The third machine has eight lines. In 1983 Allen Brady proved that no
    machine of this size, started on a blank tape, works longer than this
    one and still stops. State 4 has no lines. *)
Definition busy : table :=
  [ Line 0 Blank One Right 1; Line 0 One One Left 1;
    Line 1 Blank One Left 0; Line 1 One Blank Left 2;
    Line 2 Blank One Right 4; Line 2 One One Left 3;
    Line 3 Blank One Right 3; Line 3 One Blank Right 0 ].

(** Started on the blank tape, it is still working after 106 steps and has
    stopped after 107. The proof is to run it. *)
Theorem busy_stops_at_107 :
  step busy (run busy 106 (start [])) <> None /\ step busy (run busy 107 (start [])) = None.
Proof. split; [vm_compute; discriminate | vm_compute; reflexivity]. Qed.

(** ## The tester and its opposite

    A tester would read the text of a machine and say whether that machine
    stops. The argument against it needs very little, so it comes first
    without any tapes, about programs of any kind. *)

(** Take any programs, any way of writing a program as a text, and any
    account of which programs stop on which texts and what they answer.
    Suppose only that every program [t] has an opposite, which runs for ever
    on the texts where [t] answers yes and stops where [t] answers no.
    Then no program answers correctly, about every program, whether it
    stops on its own text. *)
Theorem no_tester (program text : Type) (write : program -> text)
  (halts : program -> text -> Prop) (answers : program -> text -> bool -> Prop)
  (has_opposite : forall t, exists o, forall x,
     (answers t x true -> ~ halts o x) /\ (answers t x false -> halts o x)) :
  ~ exists t, forall p,
      (halts p (write p) /\ answers t (write p) true) \/
      (~ halts p (write p) /\ answers t (write p) false).
Proof.
  intros [t right]. destruct (has_opposite t) as [o opp].
  destruct (opp (write o)) as [yes no].
  destruct (right o) as [[H A]|[H A]]; [exact (yes A H) | exact (H (no A))].
Qed.

(** ## Building the opposite

    For tables the assumption is not needed, because we can build the
    opposite. We keep every line of the tester and add lines below them
    that apply only where the tester would have stopped. *)

(** A machine answers when it stops. A one under the eye means yes, and
    anything else means no. *)
Definition says (t : table) (word : list symbol) (yes : bool) : Prop :=
  exists n, step t (run t n (start word)) = None
    /\ same (here (run t n (start word))) One = yes.

(** Every state that the table can start in or go to. *)
Definition states (t : table) : list nat := 0 :: map next t.

(** A state that the table never uses, in which the opposite will walk to
    the right for ever. *)
Definition fresh (t : table) : nat := S (list_max (states t ++ map state t)).

(** The opposite of a tester. Where the tester would stop on a one, the
    opposite begins an endless walk, and elsewhere it stops too. *)
Definition opposite (t : table) : table :=
  t ++ map (fun q => Line q One One Right (fresh t)) (states t)
    ++ map (fun s => Line (fresh t) s s Right (fresh t)) [Blank; Zero; One].

Lemma same_eq a b : same a b = true <-> a = b.
Proof. destruct a, b; simpl; split; congruence. Qed.

Lemma find_app t u q s :
  find_line (t ++ u) q s = match find_line t q s with Some l => Some l | None => find_line u q s end.
Proof. induction t as [|l t IH]; simpl; [reflexivity|]. destruct (_ && _); auto. Qed.

Lemma find_in t q s l : find_line t q s = Some l -> In l t.
Proof.
  induction t as [|k t IH]; simpl; [discriminate|]. destruct (_ && _); [|auto].
  intros [= ->]. now left.
Qed.

Lemma below_fresh t q : In q (states t ++ map state t) -> q < fresh t.
Proof.
  intros H. unfold fresh. apply le_n_S.
  exact (proj1 (Forall_forall _ _) (proj1 (list_max_le _ _) (le_n _)) q H).
Qed.

Lemma find_doors q s f qs : In q qs ->
  find_line (map (fun q => Line q One One Right f) qs) q s = (if same One s then Some (Line q One One Right f) else None).
Proof.
  induction qs as [|p qs IH]; simpl; [tauto|]. intros H.
  destruct (p =? q) eqn:E; simpl.
  - apply Nat.eqb_eq in E. subst p. destruct s; simpl; auto;
      clear; induction qs as [|p qs IH]; simpl; auto; now rewrite andb_false_r.
  - apply Nat.eqb_neq in E. destruct H; [congruence|auto].
Qed.

(** While the tester works, its opposite does exactly the same. *)
Lemma opposite_follows t m m' : step t m = Some m' -> step (opposite t) m = Some m'.
Proof.
  unfold step, opposite. rewrite find_app. now destruct (find_line t (mind m) (here m)).
Qed.

Lemma known_state t n : forall m, In (mind m) (states t) -> In (mind (run t n m)) (states t).
Proof.
  induction n as [|n IH]; intros m H; simpl; [exact H|].
  unfold step. destruct (find_line t (mind m) (here m)) as [l|] eqn:E; [|exact H].
  apply IH. right. apply find_in in E. unfold obey. destruct (way l); exact (in_map next _ _ E).
Qed.

Lemma opposite_runs t n : forall m, step t (run t n m) = None ->
  exists k, run (opposite t) k m = run t n m.
Proof.
  induction n as [|n IH]; intros m H; [now exists 0|]. simpl in *.
  destruct (step t m) as [m'|] eqn:E; [|now exists 0].
  destruct (IH m' H) as [k K]. exists (S k). simpl. now rewrite (opposite_follows _ _ _ E).
Qed.

(** Where the tester has stopped, its opposite stops or walks away. *)
Lemma opposite_at_the_end t m : In (mind m) (states t) -> step t m = None ->
  if same (here m) One
  then exists m', step (opposite t) m = Some m' /\ mind m' = fresh t
  else step (opposite t) m = None.
Proof.
  intros K H. unfold step, opposite in *. rewrite !find_app.
  destruct (find_line t (mind m) (here m)); [discriminate|]. rewrite find_doors by exact K.
  assert (N : (fresh t =? mind m) = false).
  { apply Nat.eqb_neq. assert (mind m < fresh t) by (apply below_fresh, in_or_app; now left). lia. }
  clear K H. generalize dependent (fresh t). intros f N.
  destruct (here m); simpl; rewrite ?N; simpl; auto. eexists. split; reflexivity.
Qed.

(** The walk to the right has no end. *)
Lemma walks_for_ever t n : forall m, mind m = fresh t -> step (opposite t) (run (opposite t) n m) <> None.
Proof.
  assert (go : forall m, mind m = fresh t -> exists m', step (opposite t) m = Some m' /\ mind m' = fresh t).
  { intros m E. unfold step, opposite. rewrite !find_app, E.
    assert (A : forall u, (forall l, In l u -> state l < fresh t) -> forall s, find_line u (fresh t) s = None).
    { induction u as [|l u IH]; intros B s; simpl; [reflexivity|].
      assert (F : (state l =? fresh t) = false) by (apply Nat.eqb_neq; specialize (B l (or_introl eq_refl)); lia).
      rewrite F. apply IH. intros k I. apply B. now right. }
    rewrite A by (intros l I; apply below_fresh, in_or_app; right; now apply in_map).
    rewrite A by (intros l I; apply in_map_iff in I as [q [<- I]]; apply below_fresh, in_or_app; now left).
    simpl. rewrite Nat.eqb_refl. destruct (here m); eexists; split; reflexivity. }
  induction n as [|n IH]; intros m E; destruct (go m E) as [m' [H F]]; simpl; rewrite H; [discriminate|auto].
Qed.

(** The opposite runs for ever on every word where the tester says yes,
    and stops on every word where it says no. *)
Theorem opposite_is_opposite (t : table) (word : list symbol) :
  (says t word true -> ~ stops (opposite t) word) /\ (says t word false -> stops (opposite t) word).
Proof.
  assert (K : forall n, In (mind (run t n (start word))) (states t)) by (intros; apply known_state; now left).
  split; intros [n [H A]]; destruct (opposite_runs t n _ H) as [k R];
    pose proof (opposite_at_the_end t _ (K n) H) as E; rewrite A in E.
  - destruct E as [m' [E F]]. intros [j S].
    destruct (le_lt_dec j k) as [L|L].
    + (* A machine that has stopped stays stopped. *)
      replace k with (j + (k - j)) in R by lia. rewrite run_more in R.
      assert (Q : run (opposite t) (k - j) (run (opposite t) j (start word)) = run (opposite t) j (start word))
        by (destruct (k - j); simpl; [reflexivity|now rewrite S]).
      rewrite Q in R. rewrite R in S. congruence.
    + replace j with (k + (1 + (j - k - 1))) in S by lia. rewrite run_more, R, run_more in S.
      cbn [run] in S. rewrite E in S. exact (walks_for_ever t _ m' F S).
  - exists k. now rewrite R.
Qed.

(** ## A machine as a text

    A table has to be written on a tape before a machine can be asked
    about it. We write each line as five numbers, and a number as that many
    ones and a zero. The argument would work for any way of writing, but
    this one loses nothing. *)

(** A number is written as a row of ones, closed by a zero. *)
Definition tally (n : nat) (rest : list symbol) : list symbol := repeat One n ++ Zero :: rest.

(** The number that stands for a symbol. *)
Definition symbol_number (s : symbol) : nat := match s with Blank => 0 | Zero => 1 | One => 2 end.

(** The number that stands for a move. *)
Definition move_number (m : move) : nat := match m with Left => 0 | Right => 1 end.

(** The text of a table is its lines, one after another. *)
Fixpoint text (t : table) : list symbol :=
  match t with
  | [] => []
  | l :: t => tally (state l) (tally (symbol_number (seen l)) (tally (symbol_number (written l))
                (tally (move_number (way l)) (tally (next l) (text t)))))
  end.

Lemma tally_inj a b x y : tally a x = tally b y -> a = b /\ x = y.
Proof.
  revert b. induction a as [|a IH]; intros [|b] H; simpl in H; try discriminate H.
  - now injection H.
  - injection H as H. destruct (IH b H). split; congruence.
Qed.

(** Two tables with the same text are the same table. *)
Theorem text_loses_nothing t u : text t = text u -> t = u.
Proof.
  revert u. induction t as [|[q s w m n] t IH]; intros [|[q' s' w' m' n'] u] H; simpl in H;
    [reflexivity | destruct q'; discriminate H | destruct q; discriminate H |].
  repeat (apply tally_inj in H as [? H]). apply IH in H. subst.
  destruct s, s'; try discriminate; destruct w, w'; try discriminate; destruct m, m'; try discriminate; reflexivity.
Qed.

(** ## No table is a tester

    The general argument now applies with nothing left to assume. *)

(** No machine, started on the text of any machine, always stops and says
    correctly whether that machine stops on its own text. *)
Theorem no_machine_is_a_tester :
  ~ exists t, forall p,
      (stops p (text p) /\ says t (text p) true) \/
      (~ stops p (text p) /\ says t (text p) false).
Proof.
  apply (no_tester table (list symbol) text stops says).
  intros t. exists (opposite t). exact (opposite_is_opposite t).
Qed.

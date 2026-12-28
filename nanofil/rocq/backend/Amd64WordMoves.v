(** Many loads and stores can use a single [[check]].
    We consider functions that copy a word
    between two offsets and then move words in any order.
    Every load replaces the current value. Every store
    writes the most recently loaded value.

    The [[validator]] accepts just one load because every load defines
    the same temporary. The native audit can still check the bounds of
    longer sequences when we run the emitter directly. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Import IRNotation.
From Backend Require Import Amd64Patch Amd64ReusedEvidence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Record move := Move {
  direction : rights;
  displacement : Z
}.

Definition word_move m :=
  match direction m with
  | Read => ir{ %"y" : L = (RawLoad LdL (displacement m)) %"span" }
  | Write => ir{ store Wl [%"span" + (displacement m)] <- %"y" }
  end.

Definition moves s d ms := Move Read s :: Move Write d :: ms.

Definition move_insts n s d ms :=
  ir[ %"span" : A = (Check 0 n Write 1) %"p";
      (Touch (TAtom "span")) ] ++ map word_move (moves s d ms).

Definition move_function n s d ms :=
  ir_fn{ "export" "patch"(P %"p") -> RVoid {
    @"entry": code (move_insts n s d ms) => ret void
  } }.

Definition move_module n s d ms := [IFunc (move_function n s d ms)].

Definition word_moves md :=
  exists n s d ms, n <= 2147483647 /\ md = move_module n s d ms.

Definition slide := [Move Read 8; Move Write 0; Move Read 2; Move Write 8].

Example slide_valid :
  valid (move_module 16 0 1 slide) = Some false /\
  valid (move_module 16 0 1 [Move Write 8]) = Some true /\
  valid (move_module 15 0 1 slide) = Some false /\
  valid (move_module 16 9 1 []) = Some false /\
  valid (move_module 16 0 (-1) []) = Some false.
Proof. vm_compute. repeat split. Qed.

(** ## What one move needs

    Each access asks for eight bytes at its own displacement.
    Even when the validator tries the hull of several checks,
    it sees only the original span. A load can change the
    value temporary without invalidating the [[live-fact|live fact]]. *)

Definition fits_move n m := 0 <= displacement m /\ displacement m + 8 <= n.

Definition move_test n m :=
  (0 <=? displacement m) && (displacement m + 8 <=? n).

Lemma move_hull once n m :
  hull_covered (word_move m) (TAtom "span") (Tmp (TAtom "p")) 0 1
    [authority n] once = true ->
  move_test n m = true.
Proof.
  pose proof (self_distance once (TAtom "p")) as Dist.
  unfold hull_covered. revert Dist. generalize pointer_distance.
  intros distance Dist. destruct m as [[] d]; unfold move_test;
    cbn [word_move direction displacement raw_access access_size_align width_bytes
         flat_map authority f_lo f_hi f_r f_p].
  all: destruct Dist as [Absent|Same].
  all: try (rewrite Absent; cbn [app existsb]; rewrite !andb_false_r; discriminate).
  all: rewrite Same, !Z.add_0_r;
       destruct (near_offset 0 && near_offset 0 && near_offset n);
       cbn [app existsb].
  all: try (rewrite !andb_false_r; discriminate).
  all: rewrite !orb_false_r, !andb_true_iff; tauto.
Qed.

Lemma move_rest st m rest n :
  checked_inst_rest st (word_move m) rest [authority n] =
    if move_test n m then Some (rest,[authority n]) else None.
Proof.
  set (i := word_move m).
  assert (Test :
    covered_access i (TAtom "span") 0 n Write 1 = move_test n m).
  { unfold i, covered_access, move_test. destruct m as [[] d];
      cbn [word_move direction displacement raw_access access_size_align width_bytes];
      rewrite !Z.mod_1_r, !andb_true_r; reflexivity. }
  assert (Hull : covered_access i (TAtom "span") 0 n Write 1 ||
    hull_covered i (TAtom "span") (Tmp (TAtom "p")) 0 1 [authority n] (s_once st) =
    move_test n m).
  { rewrite Test. destruct (hull_covered _ _ _ _ _ _ _) eqn:H.
    - rewrite (move_hull _ _ _ H). reflexivity.
    - apply orb_false_r. }
  rewrite <- Hull. unfold i. now destruct m as [[] d].
Qed.

Lemma move_walk st n ms fuel :
  (List.length ms <= fuel)%nat ->
  checked_insts st fuel (map word_move ms) [authority n] =
    if forallb (move_test n) ms then Some [authority n] else None.
Proof.
  revert fuel. induction ms as [|m ms IH]; intros fuel Enough.
  - now destruct fuel.
  - destruct fuel as [|fuel]; [inversion Enough|].
    cbn [map checked_insts forallb]. rewrite move_rest.
    destruct (move_test n m); [apply IH; now apply le_S_n|reflexivity].
Qed.

Lemma move_tests n ms :
  forallb (move_test n) ms = true <-> Forall (fits_move n) ms.
Proof.
  rewrite forallb_forall, Forall_forall. unfold move_test, fits_move.
  split; intros Good m InList; specialize (Good _ InList);
    rewrite andb_true_iff, !Z.leb_le in *; assumption.
Qed.

Lemma move_pass st n s d ms :
  evidence_pass st (move_function n s d ms) =
    forallb (move_test n) (moves s d ms).
Proof.
  set (xs := moves s d ms).
  assert (Walk : checked_insts st (S (List.length (move_insts n s d ms)))
    (move_insts n s d ms) [] =
    if forallb (move_test n) xs then Some [authority n] else None).
  { unfold move_insts. fold xs.
    cbn [app List.length checked_insts].
    change (checked_insts st (S (S (List.length (map word_move xs))))
      (map word_move xs) [authority n] =
      if forallb (move_test n) xs then Some [authority n] else None).
    apply move_walk. rewrite length_map. lia. }
  unfold evidence_pass. cbn [move_function fn_blocks fold_left b_insts].
  match goal with
  | |- context [checked_insts _ _ _ ?start] => change start with (@nil fact)
  end.
  rewrite Walk. now destruct (forallb _ _).
Qed.

(** The native audit needs only the bounds. The first load witnesses
    that the span contains at least one word. *)
Definition move_bounds n s d ms := 8 <= n /\ Forall (fits_move n) (moves s d ms).

Lemma move_bounds_of_fit n s d ms :
  Forall (fits_move n) (moves s d ms) -> move_bounds n s d ms.
Proof.
  intro Good. split; [|exact Good]. apply Forall_inv in Good.
  unfold fits_move in Good. cbn [displacement] in Good. lia.
Qed.

Theorem moves_bounded n s d ms :
  valid (move_module n s d ms) = Some true ->
  8 <= n /\ Forall (fits_move n) (moves s d ms).
Proof.
  intro Valid.
  destruct (validated_evidence _ (move_function n s d ms) Valid eq_refl (or_introl eq_refl))
    as (st & Pass).
  rewrite move_pass, move_tests in Pass. now apply move_bounds_of_fit.
Qed.

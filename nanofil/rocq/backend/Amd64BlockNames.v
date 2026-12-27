(** A function can contain both an integer block name and an atom
    spelling the same number. It can also contain punctuation that
    the compiler uses to name the target of a [[check]]. We prove
    that distinct blocks get distinct assembly labels and keep the
    same [[phi]] nodes when the compiler assigns block numbers. *)

From Stdlib Require Import String Ascii ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Text Plan Layout Amd64Flow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## Printing a block number

    The backend writes a number in decimal whenever it cannot keep
    a block name verbatim. Reading the digits back shows why two
    different numbers cannot share a spelling. *)

Local Fixpoint read_number (n : Z) (s : string) : Z :=
  match s with
  | EmptyString => n
  | String c rest => read_number (n * 10 + (Z.of_nat (nat_of_ascii c) - 48)) rest
  end.

Local Lemma read_digit n d s :
  0 <= d < 10 ->
  read_number n (digit (Z.to_nat d) ++ s) = read_number (n * 10 + d) s.
Proof.
  intro H. assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
                     d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
  repeat destruct H0 as [->|H0]; try reflexivity. now subst d.
Qed.

Local Lemma read_digits fuel n s :
  0 <= n < 10 ^ Z.of_nat fuel ->
  read_number 0 (digits fuel n s) = read_number n s.
Proof.
  revert n s. induction fuel as [|fuel IH]; intros n s Range.
  - change (0 <= n < 1) in Range. replace n with 0 by lia. reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Range by lia.
    cbn [digits]. unfold ten.
    destruct (Z.div_eucl n 10) as [q r] eqn:Div.
    assert (Q : n / 10 = q) by (unfold Z.div; now rewrite Div).
    assert (R : n mod 10 = r) by (unfold Z.modulo; now rewrite Div).
    pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as Mod.
    pose proof (Z.div_mod n 10 ltac:(lia)) as Eq.
    rewrite Q, R in Eq. rewrite R in Mod.
    destruct (q =? 0) eqn:Zero.
    + apply Z.eqb_eq in Zero. rewrite read_digit by assumption. f_equal. lia.
    + rewrite IH by lia. rewrite read_digit by assumption. f_equal. lia.
Qed.

Local Lemma digits_bound p :
  Z.pos p < 10 ^ Z.of_nat (Pos.size_nat p).
Proof.
  induction p; cbn [Pos.size_nat].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
  - reflexivity.
Qed.

Local Lemma decimal_number n :
  0 <= n -> read_number 0 (decimal n) = n.
Proof.
  intro N. unfold decimal. rewrite (proj2 (Z.ltb_ge n 0) N), read_digits.
  - reflexivity.
  - split; [assumption|]. unfold digits_fuel. destruct (n <? eighteen_digits) eqn:B.
    + now apply Z.ltb_lt in B.
    + destruct n; [reflexivity|apply digits_bound|lia].
Qed.

(** ## Giving each block a number

    The table records the position and the original phi nodes in
    one pass. Each insertion uses the next free number, so two
    different names cannot receive the same number. *)

Local Definition numbering (m : nmap (Z * list phi)) limit :=
  (forall l i ps, nm_find l m = Some (i,ps) -> 0 <= i < limit) /\
  (forall l r i ps qs, nm_find l m = Some (i,ps) -> nm_find r m = Some (i,qs) -> l = r).

Local Lemma number_blocks bs start m :
  0 <= start -> numbering m start ->
  exists limit, numbering (block_table bs start m) limit.
Proof.
  revert start m. induction bs as [|b bs IH]; intros start m N H.
  - now exists start.
  - destruct H as [Range Unique]. cbn [block_table].
    apply IH; [lia|]. split.
    + intros l i ps. rewrite nm_find_add. destruct (name_eqb l (pb_label b)).
      * intros E. injection E as <- _. lia.
      * intro E. specialize (Range _ _ _ E). lia.
    + intros l r i ps qs. rewrite !nm_find_add.
      destruct (name_eqb l (pb_label b)) eqn:L, (name_eqb r (pb_label b)) eqn:R;
        intros X Y.
      * apply term_eqb_eq in L, R. congruence.
      * injection X as <- _. specialize (Range _ _ _ Y). lia.
      * injection Y as <- _. specialize (Range _ _ _ X). lia.
      * exact (Unique _ _ _ _ _ X Y).
Qed.

(** The phi table used by both emitters gives the same answer
    as the original index of block names and phi nodes. *)
Theorem block_table_phis bs l :
  option_map snd (nm_find l (block_table bs 0 nm_empty)) =
    nm_find l (nm_of_list (map (fun b => (pb_label b,pb_phis b)) bs)).
Proof.
  assert (Same : forall bs i m old,
    option_map snd (nm_find l m) = nm_find l old ->
    option_map snd (nm_find l (block_table bs i m)) =
      nm_find l (fold_left (fun m p => nm_add (fst p) (snd p) m)
        (map (fun b => (pb_label b,pb_phis b)) bs) old)).
  { induction bs0 as [|b tail IH]; intros i m old H; [exact H|].
    cbn [block_table map fold_left fst snd]. apply IH.
    rewrite !nm_find_add. now destruct (name_eqb l (pb_label b)). }
  apply Same. now rewrite !nm_find_empty.
Qed.

Local Lemma table_entry bs i m l :
  In l (map pb_label bs) \/ (exists entry, nm_find l m = Some entry) ->
  exists entry, nm_find l (block_table bs i m) = Some entry.
Proof.
  revert i m. induction bs as [|b tail IH]; intros i m.
  - intros [[]|H]. exact H.
  - cbn [map In block_table]. intros H. apply IH.
    destruct (name_eqb l (pb_label b)) eqn:E.
    + right. rewrite nm_find_add, E. eexists. reflexivity.
    + destruct H as [[X|InTail]|Found].
      * subst l. rewrite term_eqb_refl in E. discriminate.
      * now left.
      * right. now rewrite nm_find_add, E.
Qed.

(** ## Distinct spellings

    Ordinary atoms keep their original spelling. Every other name
    starts with a dollar sign, which an ordinary atom cannot contain.
    This separates the two groups even if an atom looks like a number. *)

Local Lemma plain_block_origin l s :
  plain_block l = Some s -> l = TAtom s /\ forall r, s <> String "$"%char r.
Proof.
  destruct l as [|[|c rest]| |]; try discriminate.
  cbn [plain_block]. destruct (IrText.is_alnum (nat_of_ascii c)) eqn:H;
    [|discriminate]. cbn [andb]. destruct (plain_tail rest); [|discriminate].
  intros E. injection E as <-. split; [reflexivity|].
  intros r Eq. injection Eq as -> _. discriminate.
Qed.

Lemma block_component_injective cx bs l r :
  cx_blocks cx = block_table bs 0 nm_empty ->
  In l (map pb_label bs) -> In r (map pb_label bs) ->
  block_component cx l = block_component cx r -> l = r.
Proof.
  intros Table L R. unfold block_component. rewrite Table.
  destruct (table_entry bs 0 nm_empty l (or_introl L)) as [[i ps] X].
  destruct (table_entry bs 0 nm_empty r (or_introl R)) as [[j qs] Y].
  rewrite X, Y.
  destruct (plain_block l) as [s|] eqn:A, (plain_block r) as [t|] eqn:B.
  - intros ->. rewrite (proj1 (plain_block_origin _ _ A)), (proj1 (plain_block_origin _ _ B)).
    reflexivity.
  - intro E. exact (False_rect _ (proj2 (plain_block_origin _ _ A) _ E)).
  - intro E. exact (False_rect _ (proj2 (plain_block_origin _ _ B) _ (eq_sym E))).
  - assert (Empty : numbering nm_empty 0).
    { split; intros; rewrite nm_find_empty in *; discriminate. }
    destruct (number_blocks bs 0 nm_empty ltac:(lia) Empty) as [limit [Range Unique]].
    intro E. injection E as Eq. apply (f_equal (read_number 0)) in Eq.
    rewrite !decimal_number in Eq by (pose proof (Range _ _ _ X); pose proof (Range _ _ _ Y); lia).
    subst j. exact (Unique _ _ _ _ _ X Y).
Qed.

(** The same function prefix precedes every block name. Removing
    it reduces equality of the emitted labels to the result above. *)
Theorem block_labels_injective cx bs l r :
  cx_blocks cx = block_table bs 0 nm_empty ->
  In l (map pb_label bs) -> In r (map pb_label bs) ->
  block_label cx l = block_label cx r -> l = r.
Proof.
  intros Table L R E. apply (block_component_injective _ _ _ _ Table L R).
  apply String.eqb_eq in E. unfold block_label in E.
  repeat rewrite label_prefix in E. now apply String.eqb_eq.
Qed.

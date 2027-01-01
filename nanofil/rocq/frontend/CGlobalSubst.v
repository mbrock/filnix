(** Substituting the representatives of copied temporaries can affect
    instructions, jumps and phis. The same argument applies when
    simplification removes trivial phis after merging blocks. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Copy GetterSource GetterCopies.
From Opt Require Import Provenance OptCopy.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalAddress CGlobalReps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Substitute.
Variable reps : nmap term.
Hypothesis M : table clean reps.

Local Ltac replace_values E := repeat match type of E with
  | (match value_reps _ ?v with _ => _ end) = _ =>
    let D := fresh in destruct (value_reps reps v) eqn:D; [pose proof (value _ v _ M ltac:(assumption) D)|discriminate]
  end.

Lemma pairs xs ys : Forall clean xs ->
  map_option (fun a => match pair_parts a with
     | Some lv => match value_reps reps (snd lv) with Some v => Some (TApp "-" [fst lv;v]) | None => None end
     | None => None end) xs = Some ys -> Forall clean ys.
Proof.
  apply mapped. intros a b A E. destruct (pair_parts a) as [[l v]|] eqn:P; [|discriminate].
  destruct (pair _ _ _ A P). cbn [snd fst] in E. replace_values E. injection E as <-. assemble.
Qed.

Local Ltac values E :=
  match type of E with (match map_option _ ?xs with _ => _ end) = _ =>
    let D := fresh in destruct (map_option (value_reps reps) xs) eqn:D; [|discriminate];
    pose proof (mapped clean clean _ xs _ (fun x y => value reps x y M) ltac:(assumption) D) end.

Lemma inst i j : clean i -> inst_reps reps i = Some j -> clean j.
Proof.
  intros H E. destruct i as [s| |f xs|]; try discriminate.
  { cbn [inst_reps] in E. destruct (String.eqb _ _); [now injection E as <- |discriminate]. }
  cbn [inst_reps] in E. destruct (String.eqb _ _); [destruct (arity _ _); [now injection E as <- |discriminate]|].
  destruct (String.eqb _ _).
  - destruct xs as [|d [|k [|op [|[| | |vs] [|]]]]]; try discriminate. unpack. values E. injection E as <-. assemble.
  - destruct (_ || _).
    + destruct xs as [|w [|v [|a [|]]]]; try discriminate. unpack. replace_values E. injection E as <-. assemble.
    + destruct (String.eqb _ _).
      * destruct xs as [|k [|a [|s [|al [|]]]]]; try discriminate. unpack. replace_values E. injection E as <-. assemble.
      * destruct (String.eqb _ _).
        -- destruct xs as [|m [|[| | |ins] [|outs [|]]]]; try discriminate. unpack.
           destruct (map_option _ ins) eqn:D; [|discriminate]. injection E as <-.
           pose proof (pairs ins _ ltac:(assumption) D). assemble.
        -- destruct (String.eqb _ _); [|discriminate]. destruct xs as [|r [|g [|[| | |args] [|]]]]; try discriminate.
           unpack. replace_values E. destruct (map_option _ args) eqn:D; [|discriminate]. injection E as <-. assemble.
           refine (mapped clean clean _ args _ _ ltac:(assumption) D).
           intros [| |h [|k [|v [|]]]|] y C Y; try discriminate. destruct (String.eqb _ _); [|discriminate].
           unpack. replace_values Y. injection Y as <-. assemble.
Qed.

Lemma jump j t : clean j -> jump_reps reps j = Some t -> clean t.
Proof.
  intros H E. destruct j as [s| |f xs|]; try discriminate.
  { cbn [jump_reps] in E. destruct (_ || _); [now injection E as <- |discriminate]. }
  cbn [jump_reps] in E. destruct (String.eqb _ _); [destruct (arity _ _); [now injection E as <- |discriminate]|].
  destruct (String.eqb _ _).
  - destruct xs as [|v [|a [|b [|]]]]; try discriminate. unpack. replace_values E. injection E as <-. assemble.
  - destruct (String.eqb f "ret") eqn:F.
    + apply String.eqb_eq in F. subst f. destruct xs as [|v [|]]; try discriminate. unpack. replace_values E. injection E as <-. assemble.
    + destruct (String.eqb f "rets") eqn:G; [|discriminate]. apply String.eqb_eq in G. subst f.
      destruct xs as [|[| | |vs] [|]]; try discriminate. unpack. values E. injection E as <-. assemble.
Qed.

Lemma insts lbl old new xs acc mv ys sm : Forall clean xs -> Forall clean acc ->
  insts_reps_map reps lbl old new xs acc mv = Some (ys,sm) -> Forall clean ys.
Proof.
  intro A. revert old new acc mv. induction A as [|i xs H A IH]; intros old new acc mv U E.
  - injection E as <- _. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - cbn [insts_reps_map] in E. destruct (replaced _ _); [eapply IH; eassumption|].
    destruct (inst_reps _ _) eqn:D; [|discriminate]. destruct (emission_sites_rev _ _ _ _ _).
    eapply IH; [|exact E]. constructor; [exact (inst _ _ H D)|exact U].
Qed.

Lemma replace bs out sm : Forall body bs -> reps_blocks_map reps bs = Some (out,sm) -> Forall body out.
Proof.
  intros A E. unfold reps_blocks_map in E. destruct (map_option _ _) eqn:D; [|discriminate]. injection E as <- _.
  apply Forall_map. refine (mapped _ _ _ _ _ _ A D). intros b y (L & P & U & J) Y. unfold reps_block_map in Y.
  destruct (map_option _ (filter _ _)) eqn:F; [|discriminate].
  destruct (insts_reps_map _ _ _ _ _ _ _) as [[ins mv]|] eqn:I; [|discriminate].
  destruct (jump_reps _ _) eqn:G; [|discriminate]. injection Y as <-.
  split; [exact L|]. split; [|exact (conj (insts _ _ _ _ _ _ _ _ U (Forall_nil _) I) (jump _ _ J G))].
  refine (mapped _ clean _ _ _ _ (filtered _ _ _ P) F). intros [| |h [|d [|k [|[| | |xs] [|]]]]|] q C Q; try discriminate.
  destruct (String.eqb _ _); [|discriminate]. destruct (map_option _ xs) eqn:X; [|discriminate]. injection Q as <-.
  unpack. pose proof (pairs xs _ ltac:(assumption) X). assemble.
Qed.
End Substitute.

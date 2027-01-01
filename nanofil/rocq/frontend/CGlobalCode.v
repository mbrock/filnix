(** Only functions contribute executable operands. We follow the five
    fields of each function through the conversion of legacy source
    locations. The separate context records need no name invariant. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate TermCfg GetterSource GetterCopies.
From Opt Require Import Provenance Inline.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalInline.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition code i := match i with TApp _ [_;_;_;_;_] => clean i | _ => True end.
Definition program m := match m with TApp _ [TList xs] => Forall code xs | _ => True end.
Definition result (p : term * list term) := clean (fst p).

Lemma from_terms m : clean m -> program m.
Proof.
  destruct m as [| |h [|[| | |xs] [|]]|]; try easy. intro H. unpack.
  eapply Forall_impl with (P:=clean); [|assumption]. intros [| |f [|? [|? [|? [|? [|? [|]]]]]]|] C; easy.
Qed.

Lemma records fn rs : clean fn -> Forall code (with_context fn rs).
Proof.
  intro H. assert (K : code fn) by (destruct fn as [| |h [|? [|? [|? [|? [|? [|]]]]]]|]; easy).
  unfold with_context. destruct rs; [now constructor|].
  destruct fn as [| |f [|n [|l [|r [|ps [|bs [|]]]]]]|]; try now constructor.
  destruct (String.eqb _ _); constructor; [exact K|constructor; [exact I|constructor]|exact K|constructor].
Qed.

Lemma groups xs f ys : Forall code xs -> map_option f xs = Some ys ->
  (forall i group, code i -> f i = Some group -> Forall code group) -> Forall code (List.concat ys).
Proof. intros A E Step. apply Forall_concat. exact (mapped code (Forall code) _ _ _ Step A E). Qed.

Lemma locations xs lbl i j loc ids acc rs mv : Forall clean xs -> Forall clean acc ->
  Forall clean (fst (fst (fst (fst (legacy_insts xs lbl i j loc ids acc rs mv))))).
Proof.
  intro A. revert i j loc ids acc rs mv. induction A as [|x xs C A IH]; intros i j loc ids acc rs mv B.
  - cbn [legacy_insts fst]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - destruct x as [| |h [|a1 [|a2 [|]]]|]; cbn [legacy_insts]; try (apply IH; now constructor).
    destruct (String.eqb _ _); [destruct (fresh_origin_add _ _); apply IH; assumption|apply IH; now constructor].
Qed.

Lemma converted bs ids : Forall body bs -> Forall clean (map block_term (fst (fst (fst (legacy_blocks bs ids))))).
Proof.
  intro A. revert ids. induction A as [|b bs (L & P & U & J) A IH]; intro ids; [constructor|].
  cbn [legacy_blocks]. pose proof (locations _ (tb_label b) 0 0 None ids [] [] [] U (Forall_nil _)) as C.
  destruct (legacy_insts _ _ _ _ _ _ _ _ _) as [[[[ins rs] loc] next] m]. specialize (IH next).
  destruct (legacy_blocks _ _) as [[[rest fin] recs] moves]. cbn [fst] in C,IH |- *.
  constructor; [unfold block_term; cbn [tb_label tb_phis tb_insts tb_jump]; assemble|exact IH].
Qed.

Lemma legacy src dst : program src -> legacy_context src = Some dst -> program dst.
Proof.
  intros H E. destruct src as [| |f [|[| | |xs] [|]]|]; try discriminate.
  cbn [legacy_context] in E. destruct (negb _); [discriminate|]. destruct (_ || _); [now injection E as <- |].
  destruct (map_option _ _) eqn:M; [|discriminate]. injection E as <-. refine (groups _ _ _ H M _).
  intros i g K G. destruct i as [| |h args|]; try (injection G as <-; now constructor).
  destruct (String.eqb h "func").
  - destruct args as [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]; try discriminate.
    cbn [code] in K. unpack. destruct (map_option _ bs) eqn:D; [|discriminate].
    match type of G with context [legacy_blocks ?bl ?ids] =>
      pose proof (converted bl ids (blocks bs _ ltac:(assumption) D)) as C;
      destruct (legacy_blocks bl ids) as [[[? ?] ?] ?] end.
    injection G as <-. apply records. cbn [fst] in C. assemble.
  - destruct (String.eqb h "context"); [destruct (arity _ _); [|discriminate]|]; injection G as <-; now constructor.
Qed.

Lemma round round_n sizes m dst : program m -> inline_round round_n sizes m = Some dst -> program dst.
Proof.
  intros H E. destruct m as [| |f [|[| | |xs] [|]]|]; try discriminate.
  cbn [inline_round] in E. destruct (negb _); [discriminate|].
  destruct (map_option _ (filter _ _)) as [pairs|] eqn:D; [|discriminate].
  assert (T : table good (nm_of_list pairs)).
  { apply build. refine (mapped code _ _ _ _ _ (filtered _ _ _ (filtered _ _ _ H)) D).
    intros [| |h [|n [|lk [|r [|ps [|bs [|]]]]]]|] y K Y; try discriminate.
    destruct (func_term_size _); [|discriminate]. injection Y as <-. exact K. }
  clear D. destruct (map_option _ _) eqn:M; [|discriminate]. injection E as <-. refine (groups _ _ _ (filtered _ _ _ H) M _).
  intros i g K G. destruct i as [| |h [|n [|lk [|r [|ps [|bs [|]]]]]]|]; try (injection G as <-; now constructor).
  destruct (String.eqb h "func"); [|injection G as <-; now constructor]. destruct (nm_find n sizes); [|discriminate].
  destruct (eligible_caller _ _ _); [|injection G as <-; now apply records].
  match type of G with (match ?run with _ => _ end) = _ =>
    assert (R : success result run) by (apply inline; [exact T|exact K]); destruct run as [[? ?]|]; [|discriminate] end.
  injection G as <-. apply records. exact R.
Qed.

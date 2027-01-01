(** Initializing one local must leave every earlier local intact.
    We first bound the machine writes by two ranges in the [[frame]].
    The same bounds cover a later store into the payload. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Dominance.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  SelectRep SelectLocalFrame SelectLocalState SelectLocalInit SelectLocalZero SelectLocalPayload.
Import ListNotations.
Local Open Scope Z_scope.

Definition occupies s obj root a :=
  at_slot s (ls_aux obj) <= a < at_slot s (ls_aux obj) + 8 + 2*ls_padded obj \/
  at_slot s root <= a < at_slot s root + 8.

Lemma apart s f pl rc x n obj root y size other slot' :
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
  In (y,size) (local_objects f) -> x <> y -> storage rc y = Some (other,slot') ->
  forall a, occupies s other slot' a -> ~ occupies s obj root a.
Proof.
  unfold layout_ok. intros Test X Y Ne Found a. rewrite X in Test.
  apply andb_true_iff in Test as [_ All]. apply forallb_forall with (x:=(y,size)) in All; [|exact Y].
  cbn [fst] in All. rewrite Found,(proj2 (name_eqb_false _ _) Ne) in All.
  cbn [orb separate ranges forallb fst snd] in All.
  rewrite !andb_true_iff,!orb_true_iff,!Z.leb_le in All. unfold occupies,at_slot. lia.
Qed.

(** A store to either array leaves every root word alone. In particular,
    a root that the function has not yet installed must still read zero. *)
Lemma pending_root s f pl rc x n obj root y k u v :
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
  In (y,k) (local_objects f) ->
  (forall a, a < at_slot s (ls_aux obj) \/ at_slot s (ls_payload obj) + n <= a ->
    bytes v a = bytes u a) ->
  uninstalled rc s u y -> uninstalled rc s v y.
Proof.
  intros Test X Other Same Zero F o r Y. rewrite <- (Zero F o r Y).
  apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same.
  assert (Outside : ~ (at_slot s (ls_aux obj) <= at_slot s r+i < at_slot s (ls_aux obj)+8+2*ls_padded obj)).
  { destruct (name_eqb x y) eqn:Eq.
    - apply name_eqb_true in Eq. subst y. rewrite X in Y. injection Y as <- <-.
      unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff,!Z.eqb_eq in Test.
      destruct Test as [[[[[[[[[[_ _] _] _] Order] _] Apart] _] _] _] _].
      cbn [separate forallb fst snd] in Apart. rewrite !andb_true_r,orb_true_iff,!Z.leb_le in Apart.
      unfold at_slot. lia.
    - intro Inside. eapply (apart s _ _ _ _ _ _ _ _ _ _ _ Test X Other (proj1 (name_eqb_false _ _) Eq) Y
        (at_slot s r+i)); [right; lia|now left]. }
  unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
  unfold at_slot in *. lia.
Qed.

Lemma writes_inside f pl rc x size obj root s u t v :
  let d := ls_aux obj in let n := ls_padded obj / 8 in
  layout_ok f pl rc x size = true -> storage rc x = Some (obj,root) ->
  cleared s u t (ls_payload obj) n -> cleared s t v (d-8) n ->
  forall a, ~ occupies s obj root a -> bytes (published s v d root n) a = bytes u a.
Proof.
  intros d n Test X [_ [_ P]] [_ [_ A]] a Out. unfold layout_ok in Test. rewrite X in Test.
  rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
  pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)).
  cbn [published set_bytes set_reg bytes]. unfold write_at.
  unfold occupies,at_slot,d,n in *.
  rewrite !write_bytes_outside by (change (Z.of_nat (size_bytes S64)) with 8; lia).
  rewrite A,P by lia. reflexivity.
Qed.

Lemma unchanged_local space f pl rc s u v m x n b obj root :
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
  (forall a, occupies s obj root a -> bytes v a = bytes u a) ->
  installed space rc s u m x n b -> installed space rc s v m x n b.
Proof.
  unfold layout_ok. intros Test X Same (Lo & Hi & Al & Reg & Ex & o & r & Obj & Size & Root & Ptr & Count & Data).
  rewrite X in Test. unfold storage in X. rewrite Obj,Root in X. injection X as -> ->.
  rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
  split; [exact Lo|]. split; [exact Hi|]. split; [exact Al|]. split; [exact Reg|]. split; [exact Ex|].
  exists obj,root. split; [exact Obj|]. split; [exact Size|]. split; [exact Root|].
  split; [rewrite <- Ptr; apply bytes_agree; intros i I; change (0 <= i < 8) in I; rewrite Same; [reflexivity|unfold occupies,at_slot; lia]|].
  split; [rewrite <- Count; apply bytes_agree; intros i I; change (0 <= i < 8) in I; rewrite Same; [reflexivity|unfold occupies,at_slot; lia]|].
  intros i I. rewrite Same; [now apply Data|unfold occupies,at_slot; lia].
Qed.

Lemma allocated_local space rc s u m x n b q base :
  fresh m q base -> installed space rc s u m x n b -> installed space rc s u (allocated m q base) x n b.
Proof.
  intros Fresh (Lo & Hi & Al & Reg & Ex & Rest).
  split; [exact Lo|]. split; [exact Hi|]. split; [exact Al|]. split.
  - rewrite (lookup_old _ _ _ _ _ Reg). unfold retire,victim. destruct (req_kind q); reflexivity.
  - split; [intros i I; exact (proj1 (old_byte _ _ _ _ _ _ Fresh Reg eq_refl eq_refl (Ex i I)))|].
    destruct Rest as (o & root & Obj & Size & Root & Ptr & Count & Data).
    exists o,root. repeat split; try assumption. intros i I.
    rewrite (proj1 (proj2 (old_byte _ _ _ _ _ _ Fresh Reg eq_refl eq_refl (Ex i I)))). now apply Data.
Qed.

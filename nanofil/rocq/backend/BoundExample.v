(** A support library replaces the weak [[thunk]] for inner. Its helper
    returns nine. The second file keeps its own thunk for abs, so a
    replay that redirects every weak symbol would fail this example. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File SelectCrossEdge FunctionImage ImageSightings SelectRuntime.
From Backend Require SelectLinkExample SelectStubExample FoldExample OverrideExample SelectCrossPair SelectCrossRun.
Import ListNotations FoldExample.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition base := SelectLinkExample.a.
Definition rt0 := SelectStubExample.runtime SelectLinkExample.fallback.
Definition rt1 := mkLinkage (fun n => match symbol_address rt0 n with
  | Some x => Some x | None => Some 5000 end) (call_helper rt0) (helper_stop rt0).
Definition caller : addresses rt1 SelectStubExample.code.
Proof.
  refine (Build_addresses _ _ (address_of base) (line_at base) (address_word _ _ base)
    (located _ _ base) (covers _ _ base)
    (Amd64File.returns_to _ _ base) (enters_at _ _ base) (external_at base) _ _).
  - intros x n H. cbn [base SelectLinkExample.a SelectStubExample.link exact_addresses external_at] in H.
    destruct (Z.eqb_spec x 8193); [subst|discriminate]. injection H as <-. now split.
  - intros n p Label. cbn [rt1 rt0 SelectStubExample.runtime symbol_address]. now rewrite Label.
Defined.
Definition image i := if Fin.eq_dec i a then File SelectStubExample.md _ rt1 caller
  SelectStubExample.env SelectLinkExample.table else files b.
Definition where_at x := match line_at caller x with
  | Some p => Some (a,p) | None => option_map (fun p => (b,p)) (index b x) end.
Definition seen : @sightings 2 :=
  [(a,33%nat,12544,8193);(a,81%nat,24832,5000);(a,145%nat,41216,5000);
   (a,183%nat,50944,5000);(a,192%nat,53248,5000);(b,22%nat,1022,1125);
   (b,70%nat,1070,5000);(b,134%nat,1134,5000);(b,172%nat,1172,5000);(b,181%nat,1181,5000)].
Definition route := relocate_of image seen.

Lemma replay : replayed image seen.
Proof.
  split.
  - intros i p n At.
    assert (All : forallb (fun q => match called image i q with
      | Some _ => existsb (fun '(j,r,_,_) => if Fin.eq_dec i j then Nat.eqb q r else false) seen
      | _ => true end) (seq 0 (List.length (code (image i)))) = true)
      by (destruct (either i) as [->| ->]; vm_compute; reflexivity).
    apply forallb_forall with (x:=p) in All.
    + rewrite At in All. apply existsb_exists in All as ([[[j r] pc] x] & Member & Test).
      destruct (Fin.eq_dec i j) as [->|]; [|discriminate]. apply Nat.eqb_eq in Test. subst. eauto.
    + rewrite in_seq. split; [lia|]. apply nth_error_Some. unfold called in At.
      destruct (nth_error _ _); discriminate.
  - intros i p pc x Member. unfold seen in Member.
    repeat destruct Member as [Eq|Member]; try contradiction;
      injection Eq as <- <- <- <-; (split; [reflexivity|eexists; split; reflexivity]).
Qed.

Lemma placement : placed image where_at units route.
Proof.
  split.
  - intros x i p. unfold where_at. destruct (line_at caller x) eqn:First.
    + intros [= <- <-]. exact First.
    + destruct (index b x) eqn:Second; [|discriminate]. intros [= <- <-]. exact Second.
  - intros x i p At. left. unfold where_at. destruct (either i) as [->| ->].
    + change (line_at caller x = Some p) in At. now rewrite At.
    + change (index b x = Some p) in At. rewrite At.
      destruct (line_at caller x) as [q|] eqn:E; [|reflexivity].
      apply Amd64File.located in E as [_ <-]. apply find_some in At. rewrite in_seq,Z.eqb_eq in At.
      change ((0 <= p < 0 + 191)%nat /\ 1000 + Z.of_nat p = 4096 + 256 * Z.of_nat q) in At. lia.
Qed.

Lemma no_override i n j q : ~ overrides image units i n j q.
Proof.
  intros (Ne & _ & (p & Weak) & Global & _).
  destruct (either i) as [->| ->]; destruct (either j) as [->| ->]; try contradiction.
  - destruct (OverrideExample.weak SelectCrossPair.source_id n p Weak) as [_ [-> _]].
    assert (No : forall l, In l (code (image b)) -> match l with
      | Dir (DGlobl (LSym s)) => negb (String.eqb s OverrideExample.symbol) | _ => true end = true)
      by (apply forallb_forall; vm_compute; reflexivity).
    specialize (No _ Global). discriminate.
  - destruct (weak b n p Weak) as [-> _].
    assert (No : forall l, In l (code (image a)) -> match l with
      | Dir (DGlobl (LSym s)) => negb (String.eqb s symbol) | _ => true end = true)
      by (apply forallb_forall; vm_compute; reflexivity).
    specialize (No _ Global). discriminate.
Qed.

Lemma bound : bound_outside image where_at units route a OverrideExample.symbol 8193.
Proof.
  exists 136%nat,SelectStubExample.impl. split.
  - split; [|split; [|reflexivity]]; vm_compute; repeat first [left; reflexivity|right].
  - split; [apply no_override|]. split; [reflexivity|]. split; [discriminate|].
    split; [reflexivity|]. split; [intro k; destruct (either k) as [->| ->]; reflexivity|].
    split; [reflexivity|discriminate].
Qed.

Lemma resolved : image_linked image where_at units route.
Proof.
  split.
  - intros i n. right. destruct (Fin.eq_dec i a) as [->|Ne].
    { destruct (String.eqb_spec n OverrideExample.symbol) as [->|Other]; [right; exists 8193; exact bound|].
      left. split; [apply no_override|]. unfold route,relocate_of.
      destruct (find _ _) as [[[[j p] pc] x]|] eqn:Found; [|reflexivity].
      apply find_some in Found as [Member Test]. destruct (Fin.eq_dec a j) as [<-|]; [|discriminate].
      unfold seen in Member. repeat destruct Member as [Eq|Member]; try contradiction; try discriminate;
        injection Eq as <- <- <-; apply String.eqb_eq in Test; subst n; first [reflexivity|contradiction]. }
    destruct (either i) as [->| ->]; [contradiction|]. left. split; [apply no_override|].
    unfold route,relocate_of. destruct (find _ _) as [[[[j p] pc] x]|] eqn:Found; [|reflexivity].
    apply find_some in Found as [Member Test]. destruct (Fin.eq_dec b j) as [<-|]; [|discriminate].
    unfold seen in Member. repeat destruct Member as [Eq|Member]; try contradiction; try discriminate;
      injection Eq as <- <- <-; apply String.eqb_eq in Test; subst n; reflexivity.
  - assert (Unique : forall i j n p q, weak_entry image i n p -> weak_entry image j n q -> i = j).
    { intros i j n p q I J. destruct (either i) as [->| ->]; destruct (either j) as [->| ->]; try reflexivity.
      - destruct (OverrideExample.weak SelectCrossPair.source_id n p I) as [_ [-> _]].
        destruct (weak b _ q J) as [Bad _]. discriminate.
      - destruct (OverrideExample.weak SelectCrossPair.source_id n q J) as [_ [-> _]].
        destruct (weak b _ p I) as [Bad _]. discriminate. }
    split.
    + intros i j n p q _ I J. rewrite (Unique i j n p q I J) in I |- *.
      destruct I as (_ & _ & P), J as (_ & _ & Q). rewrite P in Q. now injection Q as <-.
    + intros i j n x q _ H J. destruct H as (p & key & I & Rest).
      rewrite <- (Unique i j n p q I J). now exists p,key.
Qed.

(** The call at line 33 must return directly to line 34. Both the
    helper and the final return leave the crossing log empty. *)
Fixpoint follows fuel p u : Prop := match fuel with
  | O => False
  | S n => match nth_error (code (image a)) p with
    | Some (Label (LSym _)) => follows n (S p) u
    | Some (Ins op suf args) =>
      match step image where_at route a p (SelectCrossRun.quiet 0 p) (Ins op suf args) u with
      | Some (next j q None,v) => j = a /\ (p = 33%nat -> q = 34%nat /\ get_reg S64 RDX v = 9) /\ follows n q v
      | Some (done (Procedure (Returned x)),v) => p = 43%nat /\ x = 0 /\ get_reg S64 RDX v = 9
      | _ => False end
    | _ => False end end.

Definition complete := exists u v,
  reaches image where_at route a SelectLinkExample.call [] a 43 u /\
  step image where_at route a 43 (SelectCrossRun.quiet 0 43) (Ins "ret" None []) u =
    Some (done (Procedure (Returned 0)),v) /\ get_reg S64 RDX v = 9.

Lemma finish n p u : reaches image where_at route a SelectLinkExample.call [] a p u ->
  follows n p u -> complete.
Proof.
  revert p u. induction n as [|n IH]; intros p u Run; cbn [follows]; [contradiction|].
  destruct (nth_error _ _) as [[name|fixed|op suf args|dir]|] eqn:At; try contradiction.
  - destruct name; try contradiction. intro Path. eapply IH; [eapply skip; eassumption|exact Path].
  - destruct (step _ _ _ _ _ _ _ _) as [[[j q [e|]|why] v]|] eqn:Step; try contradiction.
    + intros [-> [_ Path]]. eapply IH; [eapply FunctionImage.execute with (change:=None); eassumption|exact Path].
    + destruct why as [reason| | | | |]; try contradiction. destruct reason; try contradiction.
      intros [-> [-> Result]]. change (Some (Ins "ret" None []) = Some (Ins op suf args)) in At.
      injection At as <- <- <-. exists u,v. auto.
Qed.

Example helper_return : replayed image seen /\ placed image where_at units route /\
  image_linked image where_at units route /\ bound_outside image where_at units route a OverrideExample.symbol 8193 /\ complete.
Proof.
  split; [exact replay|]. split; [exact placement|]. split; [exact resolved|]. split; [exact bound|].
  refine (finish 42 5 SelectLinkExample.input _ _).
  - apply begin_at. reflexivity.
  - vm_compute. repeat split; intros; discriminate.
Qed.

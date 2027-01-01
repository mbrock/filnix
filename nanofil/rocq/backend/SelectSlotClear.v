(** Between the two groups of argument moves the prologue clears the
    unoccupied roots and publishes the frame. Neither operation may
    disturb a pointer bound that the first group already installed. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Machine SelectInstall
  SelectImageHeader SelectSlotInputs SelectSlotMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma test d xs : existsb (Z.eqb d) xs = true <-> In d xs.
Proof.
  rewrite existsb_exists. split.
  - intros (x & I & E). apply Z.eqb_eq in E. now subst x.
  - intro I. exists d. now rewrite Z.eqb_refl.
Qed.

Section Clear.
Context (rc : rctx) (f : func) (names : list string) (base j : Z) (skip : list Z).
Let d := base - 16 - 8*j.

Local Lemma stores n i im out :
  (rlower_entry_stores n i base skip = [] \/ registers im RAX = Low Zero) ->
  compute rc f names im (rlower_entry_stores n i base skip) = Some out ->
  registers out = registers im /\
  (In d skip \/ j < i \/ i + Z.of_nat n <= j -> slots out d = slots im d) /\
  (~ In d skip -> i <= j < i + Z.of_nat n -> slots out d = Low Zero).
Proof.
  revert i im. induction n as [|n IH]; intros i im Clear Run.
  - injection Run as <-. repeat split; intros; try reflexivity; lia.
  - cbn [rlower_entry_stores] in Clear,Run. unfold sixteen,eight in Clear,Run.
    set (off := base - 16 - 8*i). replace (16 + 8*i - base) with (-off) in Clear,Run by (unfold off; lia).
    assert (Skip : existsb (fun x => -x =? -off) skip = true <-> In off skip).
    { rewrite existsb_exists. split.
      - intros (x & I & E). apply Z.eqb_eq in E. replace off with x by lia. exact I.
      - intro I. exists off. now rewrite Z.eqb_refl. }
    rewrite Nat2Z.inj_succ. destruct (existsb _ _) eqn:E.
    + destruct (IH _ _ Clear Run) as (Reg & Keep & Fill). split; [exact Reg|]. split.
      * intro H. apply Keep. intuition lia.
      * intros N Range. apply Fill; [exact N|]. assert (i <> j) by
          (intro Eq; apply N; unfold d; rewrite <- Eq; now apply Skip). lia.
    + destruct Clear as [Bad|Zeroed]; [discriminate|]. cbn [app compute] in Run.
      destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
      destruct (store _ _ _ _ _ _ _ T) as (r & R & Eq). change (Some RAX = Some r) in R.
      injection R as <-. change (mid = put_slot im off (registers im RAX)) in Eq. rewrite Zeroed in Eq. subst mid.
      destruct (IH (i+1) (put_slot im off (Low Zero)) (or_intror Zeroed) Run) as (Reg & Keep & Fill).
      split; [exact Reg|]. split.
      * intro H. rewrite Keep by intuition lia. cbn [slots put_slot]. destruct (Z.eqb_spec d off) as [Eq|N]; [|reflexivity].
        assert (j = i) by (unfold d,off in Eq; lia). assert (~ In d skip) by (rewrite Eq; intuition discriminate). intuition lia.
      * intros N Range. destruct (Z.eq_dec i j) as [Eq|Ne]; [|apply Fill; [exact N|lia]].
        rewrite Keep by (right; left; lia). cbn [slots put_slot]. unfold d,off. now rewrite Eq,Z.eqb_refl.
Qed.

Lemma clear count im out : 0 <= j < count ->
  compute rc f names im (rlowers_zeroing count base skip) = Some out ->
  (forall r, public r -> registers out r = registers im r) /\
  slots out d = if existsb (Z.eqb d) skip then slots im d else Low Zero.
Proof.
  intro Range. unfold rlowers_zeroing.
  assert (Run : exists mid, (forall r, public r -> registers mid r = registers im r) /\ slots mid = slots im /\
    (rlower_entry_stores (Z.to_nat count) 0 base skip = [] \/ registers mid RAX = Low Zero) /\
    compute rc f names mid (rlower_entry_stores (Z.to_nat count) 0 base skip) =
    compute rc f names im (rlowers_zeroing count base skip)).
  { unfold rlowers_zeroing. destruct (rlower_entry_stores _ _ _ _) as [|a ls].
    - exists im. auto.
    - exists (put_reg im RAX (Low Zero)). split; [intros r [->|[->|[->| ->]]]; reflexivity|].
      split; [reflexivity|]. split; [now right|reflexivity]. }
  destruct Run as (mid & Bank & Slots & Zeros & Eq). unfold rlowers_zeroing in Eq. rewrite <- Eq. intro Exec.
  destruct (stores _ _ _ _ Zeros Exec) as (Reg & Keep & Fill). rewrite Reg. split; [exact Bank|].
  destruct (existsb _ _) eqn:E; [rewrite Keep,Slots; [reflexivity|left; now apply test]|].
  apply Fill; [rewrite <- test,E; discriminate|lia].
Qed.
End Clear.

Lemma header rc im d : d <= cx_base (rc_cx rc) - 16 -> slots (publish rc im) d = slots im d /\
  forall r, public r -> registers (publish rc im) r = registers im r.
Proof.
  intro B. unfold publish. destruct (rc_framed rc); [|now split]. split.
  - cbn [slots put_link put_reg put_slot]. destruct (Z.eqb_spec d (cx_base (rc_cx rc)-8)); [lia|].
    destruct (Z.eqb_spec d (cx_base (rc_cx rc))); [lia|reflexivity].
  - intros r [->|[->|[->| ->]]]; reflexivity.
Qed.

(** Folding an instruction can emit a copy, reuse a numbered value or
    keep a rewritten operation. In each case the next instruction sees
    clean operands in every table that can supply a value. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalAddress CGlobalArithmetic CGlobalFold CGlobalFacts CGlobalOperands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition output {X} (P : X -> Prop) (r : X * simp_avail * walk_state) :=
  P (fst (fst r)) /\ available (snd (fst r)) /\ valid (snd r).
Lemma inst l cls filc a s i : available a -> valid s -> clean i -> output clean (fold_inst l cls filc a s i).
Proof.
  intros A S I. pose proof (instruction _ _ (proj1 S) I) as U.
  assert (Z : output clean (inst_subst (ws_reps s) i,a,s)) by (split; [exact U|now split]).
  unfold fold_inst. destruct (let_parts i) as [[[[dt k] o] xs]|] eqn:E; [|exact Z].
  destruct (parts _ _ _ _ _ I E) as (T & K & O & X). pose proof (CGlobalAddress.temps _ T) as N.
  destruct (tmp_name dt) as [|d [|]]; try exact Z. assert (D : clean d) by exact (Forall_inv N).
  destruct S as (R & B & F & W).
  assert (Y : Forall clean (map (subst_val (ws_reps s)) xs)) by (apply Forall_map; eapply Forall_impl; [intro; apply sub; exact R|exact X]).
  pose proof (operation 16 k _ _ cls filc _ _ B F O Y) as P.
  destruct (simplified _ _ _ _ _ _ _ _) as [v|o1 ys]; cbn [simplified_ok] in P.
  - split; [cbn [fst let_term]; assemble|]. split; [exact A|]. unfold valid. cbn [snd ws_reps ws_bools ws_defs ws_out].
    split; [pose proof (replacement cls k v P) as V; destruct (replacement_val _ _ _); [now apply add|exact R]|].
    split; [destruct (is_boolean _ _); [apply add; [exact B|constructor; [exact D|constructor]]|exact B]|now split].
  - destruct P as [O1 Y1]. remember (based_addr _ _ _ _ _ _) as base.
    pose proof (rebase k _ _ l base _ A O1 Y1) as H. destruct (rebased_op _ _ _ _ _ _) as [e|op vs]; cbn [rebased] in H.
    + split; [cbn [fst let_term tmp]; assemble|]. split; [now apply based|]. unfold valid. cbn [snd ws_reps ws_bools ws_defs ws_out].
      split; [apply add; [exact R|unfold tmp; assemble]|]. split; [|now split].
      destruct (nm_find e _) eqn:G; [apply add; [exact B|constructor; [exact D|exact (B _ _ G)]]|exact B].
    + destruct H as [V Q]. pose proof (record _ k _ _ _ _ D V Q B F) as H.
      destruct (record_facts _ _ _ _ _ _) as [bs defs]. destruct H as [B1 F1].
      split; [cbn [fst let_term]; assemble|]. split; [apply based; [exact D|apply numbered; [exact D|now apply numbered]]|].
      split; [exact R|split; [exact B1|split; [exact F1|exact W]]].
Qed.

Lemma insts l cls filc a s xs acc : available a -> valid s -> Forall clean xs -> Forall clean acc ->
  output (Forall clean) (fold_insts l cls filc a s xs acc).
Proof.
  intros A S X. revert a s acc A S. induction X as [|i xs I X IH]; intros a s acc A S C; cbn [fold_insts].
  - split; [cbn [fst]; unfold rev'; rewrite <- rev_alt; now apply Forall_rev|now split].
  - pose proof (inst l cls filc _ _ _ A S I) as H. destruct (fold_inst _ _ _ _ _ _) as [[j b] t].
    destruct H as (J & B & T). apply IH; [exact B|exact T|constructor; [exact J|exact C]].
Qed.

Lemma jump reps bs defs flag j : table clean reps -> facts defs -> clean j -> clean (fst (fold_jump reps bs defs flag j)).
Proof.
  intros R [M _] H. destruct j as [| |f xs|]; try exact H. cbn [fold_jump]. destruct (String.eqb _ _).
  - destruct xs as [|v [|x [|y [|]]]]; try exact H. unpack. pose proof (sub _ v R ltac:(assumption)) as V.
    destruct (const_int _); [destruct (negb _); cbn [fst]; assemble|]. destruct (term_eqb _ _); [cbn [fst]; assemble|].
    destruct (tmp_name _) as [|t [|]]; try solve [cbn [fst]; assemble].
    destruct (nm_find _ _) as [[|b|]|] eqn:E; try solve [cbn [fst]; assemble].
    assert (K : clean b) by exact (M _ _ E). destruct (nm_mem _ _); cbn [fst tmp]; assemble.
  - destruct (String.eqb _ _); [destruct xs as [|v [|]]; try exact H; unpack; cbn [fst]; assemble; now apply sub|].
    destruct (String.eqb _ _); [|exact H]. destruct xs as [|[| | |vs] [|]]; try exact H. unpack. cbn [fst]. assemble.
    apply Forall_map. eapply Forall_impl; [intro; apply sub; exact R|assumption].
Qed.

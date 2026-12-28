(** We relate the scheduler's output to the form of
    the two word stores that the emitter recognizes.
    The second check can move into the first one's
    interval. The proof allows either check to widen
    and allows either one to become a renewal. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64Patch Amd64Overlay Amd64OverlayPipeline
  Amd64TwinWords Amd64TwinFinal Amd64ScheduleLayout Amd64WriteChecks.
From Backend Require Schedule ScheduleProof Amd64OverlayFuse.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma scheduled_test to t :
  scheduled_point (write_test AtStore 8 to) t ->
  exists n note, 8 <= n <= 2147483647 /\ t = write_test note n to.
Proof.
  intro Step.
  destruct (scheduled_check (twin_name to) 0 8 Write 1 (operand to) t ltac:(lia) Step)
    as (n & Low & High & [Here|[Ahead|[src Prior]]]).
  - exists n,AtStore. split; [lia|exact Here].
  - exists n,BeforeUse. split; [lia|exact Ahead].
  - exists n,(FromEarlier src). split; [lia|exact Prior].
Qed.

Lemma scheduled_store w t : scheduled_point (twin_store w) t -> t = twin_store w.
Proof.
  intros (a & b & fuel & moved & Wide & Renew & ->).
  destruct Wide as [<-|(? & ? & ? & ? & ? & ? & ? & Bad & _)]; [|discriminate].
  destruct Renew as [<-|(? & ? & ? & ? & ? & ? & ? & ? & Bad & _)]; [reflexivity|discriminate].
Qed.

Lemma scheduled_sum d t : scheduled_point (flight d) t -> t = flight d.
Proof.
  intros (a & b & fuel & moved & Wide & Renew & ->).
  destruct Wide as [<-|(? & ? & ? & ? & ? & ? & ? & Bad & _)]; [|discriminate].
  destruct Renew as [<-|(? & ? & ? & ? & ? & ? & ? & ? & Bad & _)]; [reflexivity|discriminate].
Qed.

Lemma scheduled_later ws ins :
  Forall2 scheduled_point (map twin_store ws) ins -> ins = map twin_store ws.
Proof.
  revert ins. induction ws as [|w ws IH]; intros ins Steps; inversion Steps; subst.
  - reflexivity.
  - cbn [map]. f_equal; [now apply scheduled_store|now apply IH].
Qed.

Lemma scheduled_pair x d y ws ins :
  Forall2 scheduled_point (twin_insts x d y None ws) ins ->
  exists n m a b, 8 <= n <= 2147483647 /\ 8 <= m <= 2147483647 /\
    ins = write_insts x d y n m a b (map (Action false) ws).
Proof.
  intro Pair.
  change (Forall2 scheduled_point
    (write_test AtStore 8 Base :: twin_store (Base,x) :: flight d ::
     write_test AtStore 8 Derived :: twin_store (Derived,y) :: map twin_store ws)
    ins) in Pair.
  inversion Pair as [|i a xs tail A P1]; subst.
  inversion P1 as [|i w xs rest W P2]; subst.
  inversion P2 as [|i op xs part Op P3]; subst.
  inversion P3 as [|i b xs last B P4]; subst.
  inversion P4 as [|i v xs stores V End]; subst.
  destruct (scheduled_test Base a A) as (n & left & First & ->).
  destruct (scheduled_test Derived b B) as (m & right & Second & ->).
  exists n,m,left,right. split; [exact First|]. split; [exact Second|].
  unfold write_insts.
  rewrite (scheduled_store (Base,x) _ W), (scheduled_sum d _ Op), (scheduled_store (Derived,y) _ V).
  now rewrite (scheduled_later _ _ End), writes_reused.
Qed.

(** ## The input to lowering

    Neither reordering within a block nor changing the
    block graph is part of scheduling here. We use the
    correspondence of instructions to recover the
    complete output function. *)

Theorem scheduled_writes x d y ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  full_writes (optimized_stores CMSchedule x d (twin_changes y ws)).
Proof.
  intros Fits Apart. rewrite scheduled_twins by exact Apart.
  pose proof (scheduled_layout (twin_function x d y None ws)) as (N & Lk & R & P & Bs).
  unfold twin_module, Schedule.schedule_checks_module.
  cbn [map Schedule.schedule_checks_item].
  destruct (Schedule.schedule_checks_func _) as [nf lk retTy parameters bs].
  cbn [twin_function fn_name fn_linkage fn_ret fn_params fn_blocks] in N, Lk, R, P, Bs.
  subst nf lk retTy parameters.
  inversion Bs as [|b c rest more First Empty]; subst.
  inversion Empty; subst.
  destruct c as [l phis body j]. destruct First as (Label & Phis & Jump & Pair).
  cbn [b_label b_phis b_jump b_insts] in Label, Phis, Jump, Pair.
  subst l phis j.
  destruct (scheduled_pair _ _ _ _ _ Pair) as (n & m & a & b & Size & Other & ->).
  exists x,d,y,n,m,a,b,(map (Action false) ws).
  exact (conj Fits (conj Size (conj Other eq_refl))).
Qed.

Definition half_words md :=
  exists x d y b ws, -2147483648 <= d <= 2147483647 /\ d <> 0 /\
    md = twin_module x d y (Some b) ws.

(** ## What remains across all modes

    At distance zero, any optimizing mode can fold the
    stores into the first word. At any other distance,
    a mode keeps full checks or uses one earlier bound.
    Reference mode always checks at every store. *)

Lemma checks_mode_eq_dec (x y : checks_mode) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Theorem all_write_modes mode x d y ws :
  -2147483648 <= d <= 2147483647 ->
  let md := optimized_stores mode x d (twin_changes y ws) in
  full_writes md \/ half_words md \/ Amd64OverlayFuse.overlays md.
Proof.
  intros Fits md. unfold md.
  destruct (checks_mode_eq_dec mode CMReference) as [->|Other].
  - left. rewrite write_reference. exists x,d,y,8,8,AtStore,AtStore,(map (Action true) ws).
    split; [exact Fits|]. split; [lia|]. split; [lia|reflexivity].
  - destruct (Z.eq_dec d 0) as [->|Apart].
    + right. right.
      rewrite (Amd64OverlayFinal.one_check mode x 0 _ Other (zero_offset y ws)).
      exists x,0,LongField,y,(map (written_field 0) (map whole ws)). reflexivity.
    + destruct (checks_mode_eq_dec mode CMSchedule) as [->|NonSched].
      { left. now apply scheduled_writes. }
      rewrite (two_checks _ _ _ _ _ (conj Other NonSched) Fits Apart).
      destruct (saved_bound mode d) as [side|].
      * right. left. exists x,d,y,side,ws. exact (conj Fits (conj Apart eq_refl)).
      * left. exists x,d,y,8,8,AtStore,AtStore,(map (Action false) ws).
        split; [exact Fits|]. split; [lia|]. split; [lia|].
        unfold write_module, write_function, write_insts. rewrite writes_reused. reflexivity.
Qed.

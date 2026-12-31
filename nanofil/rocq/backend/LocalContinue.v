(** A store or a call to free can change memory before execution
    continues in the same block. We show that these changes spare
    the suspended caller's local objects. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import SelectLocalFrame.
Local Open Scope Z_scope.
From Backend Require Import LocalWrite.
From Backend Require Import LocalBind.
(** Binding the result of free leaves the memory after deallocation alone. *)
Lemma free_away b m r res cv e ls u v ls' t : object_region b (m_regions m) = Some r -> r_kind r = Stack ->
  avoids b e -> free_return res cv e ls u = Some (IContinue v ls' t) -> u = t /\ avoids b v.
Proof.
  intros At K Env. unfold free_return. destruct (short_fixed _ _); [discriminate|].
  destruct cv as [[cw kw]|]; [destruct (converted_outcome _ _ _) eqn:X; [|discriminate]|];
    destruct (returned_env _ _ _) eqn:B; [|discriminate| |discriminate]; intros [= <- _ <-]; split; try reflexivity.
  all: eapply return_away; [exact At|exact K|exact Env| |exact B].
  - exact (Marked.converted LocalNested.clear m cw kw RetVoid _ I X).
  - exact I.
Qed.
(** Each continuing instruction preserves the protected bytes and the exclusion on temporaries. *)
Lemma stores ge fr m i e ls t b r : valid (ge_module ge) = Some true -> In (IFunc (fr_fn fr)) (ge_module ge) ->
  ge_free ge = free_res -> r_kind r = Stack -> object_region b (m_regions m) = Some r ->
  ~ In (Some b) (map snd (fr_locals fr)) -> sources_ok ge [] m -> avoids b (fr_env fr) ->
  incl (inst_temp_defs i) (temp_defs (fr_fn fr)) -> valid_inst (ge_module ge) (temp_defs (fr_fn fr)) i = true ->
  inst_step ge fr m i = Some (IContinue e ls t) -> Marked.safe_env LocalNested.clear (fr_fn fr) t e ->
  object_region b (m_regions t) = Some r -> protected b m t /\ avoids b e.
Proof.
  intros V M Free K At No S Env Def U E New Later.
  pose proof (read_away ge b m (fr_env fr)) as Read.
  assert (Val : forall k v p, value_x ge (fr_env fr) k v = Some (WPtr p) -> apart b (ptr_cap p)).
  { intros k v p X. exact (Read _ _ _ Env S (ex_intro _ r (conj At K)) X p eq_refl). }
  destruct i.
  { eapply LocalBind.bind; try eassumption. apply Def. now left. }
  { unfold inst_step,flight_cap in E. cases E; inversion E; subst. split; [intros a _; now split|].
    apply put_away; [exact Env|]. intros pp H. injection H as <-. destruct lower as [|v]; [injection Heqo2 as <-; split; discriminate|].
    destruct (value_x ge (fr_env fr) P v) as [[|p|]|] eqn:X; try discriminate. injection Heqo2 as <-. exact (Val _ _ _ X). }
  { unfold inst_step,store_out in E. cases E; inversion E; subst. split; [|exact Env]. intros a0 Ex.
    match goal with X : value_x _ _ A _ = Some (WPtr ?p), H : store_res _ _ _ _ _ = Some (?u,_) |- _ =>
      destruct u as [[]| |]; try discriminate; exact (store_other _ _ _ _ _ _ _ _ Ex (proj1 (Val _ _ _ X)) H) end. }
  { unfold inst_step in E. cases E; inversion E; subst. split; [|exact Env]. intros a0 Ex.
    match goal with X : value_x _ _ A _ = Some (WPtr ?p), H : access_res _ _ _ _ _ _ = Some (RVal ?z),
        Y : pointer_store_effects _ _ _ _ = Some _ |- _ =>
      destruct z; eapply ptr_store; [intro I; apply (proj1 (Val _ _ _ X)); exact (write_owner _ _ _ _ _ _ _ Ex H I)|exact Y] end. }
  { unfold inst_step,external_call in E. rewrite Free in E. cases E; inversion E; subst. split; [|exact Env].
    match goal with H : free_res _ _ = Some _ |- _ => destruct (free_stack _ _ _ _ _ _ At K H) as (_ & B & C); intros a _; unfold unchanged_at; rewrite B,C; now split end. }
  { unfold inst_step,indirect_free in E. rewrite Free in E. cases E.
    destruct (free_away _ _ _ _ _ _ _ _ _ _ _ At K Env E) as [-> Good]. split; [|exact Good].
    match goal with H : free_res _ _ = Some _ |- _ => destruct (free_stack _ _ _ _ _ _ At K H) as (_ & B & C); intros a _; unfold unchanged_at; rewrite B,C; now split end. }
  all: unfold inst_step in E; cases E; inversion E; subst. all: split; [intros a0 _; now split|exact Env].
Qed.

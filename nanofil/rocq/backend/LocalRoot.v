(** A callee can allocate local objects even when its caller allocates
    none. The loader reserves one interval above the initial objects.
    A call can spend the largest single allocation budget plus the
    distance the machine stack can still descend. *)
From Stdlib Require Import List ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Flow Amd64File SelectTerms SelectRep SelectRuntime
  SelectLocalSpace SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require InitialCaps Ownership DirectGrants BufferedOrigin.
Import ListNotations SelectLocalSpace.
Local Open Scope Z_scope.

Section Image.
Context {count : nat} (files : Fin.t count -> file) (V : @views count) (first : function_call).
Let w := shared_world V.
Let m := call_memory first.
Let R := bound files first.

(** An empty object still occupies its base. We check both the base
    and the exclusive end of each live region. Every file shares the
    same arena and memory representation. *)
Definition reserve start := let lo := fst (local_space w) in let hi := snd (local_space w) in
  2^47 <= lo /\ lo mod 16 = 0 /\ lo + R <= hi /\ hi <= 2^48 /\ stable w /\
  (forall i r, object_region i (m_regions m) = Some r -> r_life r = Live ->
    Values.addr i < 2^47 /\ r_end r <= 2^47) /\
  identities files m /\ InitialCaps.sources_ok (env (files start)) (call_arguments first) m.

(** Every file inherits the high address bound and stability of the shared world. *)
Lemma laws start : reserve start -> forall j, view_laws files V j.
Proof. intros (High & _ & _ & _ & Stable & _) j. split; intros _; [exact High|exact Stable]. Qed.

(** The initial address bounds leave the entire reserve free at ordinary entry. *)
Lemma root L start : reserve start -> ready (at_file V start) (program (files start)) first ->
  globals files V m -> entry_account files V L first start first BufferedOrigin.ordinary.
Proof.
  intros (High & Align & End & Fit & _ & Low & All & Sources) Ready Rows. split.
  - split; [|exact Rows]. exact (room_of_requirements files V start (registered_frame w) first (initial_locals _ _ _ Ready)).
  - intros _. split; [|exact (conj Sources (conj All I))].
    change (room (local_space w) m R). destruct (local_space w) as [lo hi].
    cbn [fst snd] in High,Align,End,Fit. split; [lia|]. split; [exact Align|].
    split; [exact End|]. split; [exact Fit|]. intros x X i r At LiveAt.
    destruct (Low i r At LiveAt). right. lia.
Qed.

(** The maximum covers each item even when the list contains duplicates. *)
Local Lemma maximum {A} (f:A -> Z) xs x : In x xs -> f x <= fold_right Z.max 0 (map f xs).
Proof. induction xs as [|a xs IH]; [contradiction|]. intros [<-|InX]; cbn [map fold_right]; [apply Z.le_max_l|]. specialize (IH InX). lia. Qed.

(** Neither part of the reserve can be negative. *)
Lemma positive : 0 <= R.
Proof.
  unfold R,bound. cbv zeta. apply Z.add_nonneg_nonneg; [|apply Z.le_max_l].
  assert (H : forall xs, 0 <= fold_right Z.max 0 xs) by (induction xs; cbn [fold_right]; lia).
  apply H.
Qed.

(** Only the selected function spends its own budget. The rest of the
    interval covers the nested calls in its file. *)
Lemma credit j c : In (IFunc (call_function c)) (program (files j)) ->
  DirectGrants.frame first (call_machine c) -> local_credit c <= R.
Proof.
  intros Member Frame. unfold R,bound,local_credit. cbv zeta. apply Z.add_le_mono.
  - eapply Z.le_trans; [|exact (maximum _ _ j (Ownership.full count j))].
    exact (maximum (fun it => match it with IFunc f => budget (local_objects f) | _ => 0 end) _ _ Member).
  - destruct Frame as [->|(Lim & _ & Range & _)]; [apply Z.le_refl|lia].
Qed.

(** A free interval also supplies every shorter prefix. *)
Local Lemma prefix space t n : room space t R -> n <= R -> room space t n.
Proof.
  destruct space. intros (Pos & Align & End & Fit & Clean) Le.
  split; [exact Pos|]. split; [exact Align|]. split; [lia|]. split; [exact Fit|].
  intros x X. apply Clean. lia.
Qed.

(** A local declaration or a nested allocation suffices to request the reserve. *)
Lemma entry L j c : In (IFunc (call_function c)) (program (files j)) ->
  DirectGrants.frame first (call_machine c) -> globals files V (call_memory c) ->
  (needs files L j -> room (local_space w) (call_memory c) R /\
    InitialCaps.sources_ok (env (files j)) (call_arguments c) (call_memory c) /\ identities files (call_memory c)) ->
  entry_account files V L first j c BufferedOrigin.ordinary.
Proof.
  intros Member Frame Rows More. pose proof (credit j c Member Frame) as Credit. split.
  - split; [|exact Rows]. split.
    + intros Has. apply prefix; [exact (proj1 (More (own files L j _ Member Has)))|]. unfold local_credit in Credit. lia.
    + intros (f & blk & g & d & args & _ & _ & Called & Has & _).
      exact (prefix _ _ _ (proj1 (More (own files L j g Called Has))) Credit).
  - intro Need. destruct (More Need) as (Space & S & G). exact (conj Space (conj S (conj G I))).
Qed.
End Image.

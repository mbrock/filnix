(** A store cannot modify a suspended local without its [[capability]].
    We check both the bytes and their shadow slots, including writes
    by atomic operations and variable argument reads. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import SelectLocalFrame.
Local Open Scope Z_scope.
(** A pointer operand must exclude the protected identity. *)
Definition away b x := forall p, x = WPtr p -> apart b (ptr_cap p).
(** Saving a pointer requires preserving both its payload and its shadow. *)
Definition unchanged_at m t a := m_bytes t a = m_bytes m a /\ m_aux t a = m_aux m a.
(** The protected region retains every byte that belongs exclusively to it. *)
Definition protected b m t := forall a, exclusive m b a -> unchanged_at m t a.
(** A read can obtain a pointer from a temporary or a global. *)
Lemma read_away ge b m e k v x : avoids b e -> sources_ok ge [] m ->
  (exists r, object_region b (m_regions m) = Some r /\ r_kind r = Stack) ->
  value_x ge e k v = Some x -> away b x.
Proof.
  intros Env [G _] (r & At & K) X p ->. destruct v; cbn [value_x] in X.
  - destruct (lookup _ _) as [[|q|]|] eqn:L; try discriminate; destruct k; try discriminate; injection X as <-; exact (Env _ _ L).
  - cases X; injection X as <-; split; discriminate.
  - destruct (lookup _ _) eqn:L; injection X as <-; [|split; discriminate].
    destruct (lookup_some_in _ _ _ _ L) as (n & _ & I). apply in_map with (f:=@snd name ptr) in I.
    specialize (G _ I). cbn [snd] in G. split; intro Bad; rewrite Bad in G; destruct G as (reg & S & T); congruence.
Qed.
(** Reading several operands preserves the exclusion for each word. *)
Lemma args_away ge b m e cs vs xs : avoids b e -> sources_ok ge [] m ->
  (exists r, object_region b (m_regions m) = Some r /\ r_kind r = Stack) ->
  map2_option (value_x ge e) cs vs = Some xs -> Forall (away b) xs.
Proof.
  intros A S B. revert vs xs. induction cs; intros [|v vs] xs X; try discriminate; try solve [injection X as <-; constructor].
  cbn [map2_option] in X. cases X. injection X as <-. constructor; [eapply read_away; eassumption|eapply IHcs; eassumption].
Qed.
(** Even a successful compare-and-swap must write through its own capability. *)
Lemma cas t k m a c e n x u b : c <> Obj b -> cas_res t k m a c e n = Some (RVal x,u) -> protected b m u.
Proof.
  intros N E i Ex. unfold cas_res in E. destruct (access_res _ _ _ _ _ _) as [[[]| |]|] eqn:H; try discriminate.
  assert (Out : ~ a <= i < a+cas_bytes t) by (intro In; apply N; exact (write_owner _ _ _ _ _ _ _ Ex H In)).
  cases E; injection E as _ <-; unfold unchanged_at; cbn [store_atomic store_bytes m_bytes m_aux cas_bytes] in *;
    try now split.
  all: destruct (_ && _) eqn:T; [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in T; tauto|]; try now split.
  destruct (Z.eqb_spec i a); [lia|now split].
Qed.
(** A pointer store changes only its destination slot. *)
Lemma ptr_store a p m es t i : ~ a <= i < a+8 -> pointer_store_effects a p m es = Some t -> unchanged_at m t i.
Proof.
  intros N. assert (Off : (a <=? i) && (i <? a+8) = false) by (apply andb_false_iff; rewrite Z.leb_gt,Z.ltb_ge; lia).
  assert (Ne : (i =? a) = false) by (apply Z.eqb_neq; lia).
  unfold pointer_store_effects. revert m. induction es as [|op es IH]; intros m E; [injection E as <-; now split|].
  cbn [fold_left] in E. destruct op; cbn [pointer_store_effect] in E;
    try solve [specialize (IH _ E); unfold unchanged_at in *; cbn [store_aux store_atomic store_bytes m_aux m_bytes] in IH; rewrite ?Ne,?Off in IH; exact IH].
  all: clear IH; induction es; [discriminate|exact (IHes E)].
Qed.
(** Reading a variable argument can update the cursor, but not a suspended local. *)
Lemma va k p m x u b : ptr_cap p <> Obj b -> va_arg_res k p m = Some (RVal x,u) -> protected b m u.
Proof.
  intros N E i Ex. unfold va_arg_res in E. destruct (access_res _ _ _ _ _ _) as [[]|]; try discriminate.
  destruct (va_cell k) as [[step align]|]; [|discriminate]. destruct (class_width _) as [w|]; [|discriminate].
  destruct (access_res _ _ _ _ _ _) as [[]|]; try discriminate.
  destruct (store_res _ _ _ _ _) as [[[[]| |] t]|] eqn:S; try discriminate.
  destruct k; injection E as _ <-; exact (store_other _ _ _ _ _ _ _ _ Ex N S).
Qed.
(** Each operation that changes memory respects the exclusion on its operands. *)
Lemma op_write o k m xs x t b : Forall (away b) xs -> op_res o k xs m = Some (OpRes (RVal x) t) -> protected b m t.
Proof.
  intros A E. destruct o; unfold op_res,op_res_int,float_integer in E; cases E; inversion E; subst;
    try solve [intros i _; now split].
  all: inversion A as [|w ws Head Tail]; subst; specialize (proj1 (Head _ eq_refl)) as N.
  - destruct p0 as [[u| |] t]; cbn in *; try discriminate. eapply cas; eassumption.
  - destruct p0 as [[u| |] t]; cbn in *; try discriminate. eapply va; eassumption.
  - destruct p0 as [[[]| |] t]; cbn [fst snd checked_res] in *; try discriminate. intros i Ex. exact (store_other _ _ _ _ _ _ _ _ Ex N Heqo).
Qed.

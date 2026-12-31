(** An outside function can follow pointers from its arguments, from
    globals and from memory. If a [[capability]] in any of those places
    names a future allocation, the function might gain access to a
    caller's local object as soon as the caller allocates it. We require
    each such identity to have a region before execution starts.

    A caller can then keep a pointer in a local cell while a library
    function runs. Only the theorems that cover these calls require
    this extra condition at entry. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Identity ExternalCalls.
From Backend Require Import SelectTerms OpenIR SelectLocalFrame SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Definition registered_cap m (allowed : kind -> Prop) c :=
  match c with
  | Obj i | Ro i => exists r, object_region i (m_regions m) = Some r /\ allowed (r_kind r)
  (* An unnamed function carries no allocation identity. The heap
     relation still excludes it from retained objects. *)
  | OpaqueFn _ => True
  | _ => True
  end.
Definition ordinary m := registered_cap m (fun k => k <> Stack).
Definition sources_ok ge xs m :=
  (forall p, In p (map snd (ge_globals ge)) -> registered_cap m (eq GlobalData) (ptr_cap p)) /\
  (forall a, ordinary m (m_aux m a)) /\
  (forall p, In (WPtr p) xs -> ordinary m (ptr_cap p)).

(** Two pointers to the same object must agree on whether the object
    accepts writes. The flag belongs to an identity, so reusing an
    address does not reuse the old object's flag. *)
Definition flavour (flag : oid -> bool) c :=
  match c with Obj i => flag i = false | Ro i => flag i = true | _ => True end.
Definition flavoured flag ge xs m :=
  (forall p, In p (map snd (ge_globals ge)) -> flavour flag (ptr_cap p)) /\
  (forall a, flavour flag (m_aux m a)) /\
  (forall p, In (WPtr p) xs -> flavour flag (ptr_cap p)).

Definition initially ge c := sources_ok ge (call_arguments c) (call_memory c) /\
  exists flag, flavoured flag ge (call_arguments c) (call_memory c).

Lemma not_future m k c b : registered_cap m k c -> c <> Obj (new_id m b) /\ c <> Ro (new_id m b).
Proof. intros H. split; intro E; subst c; destruct H as (r & F & _); now rewrite unused_id in F. Qed.

Lemma offered_ordinary ge xs m c : sources_ok ge xs m ->
  supplied xs (map snd (ge_globals ge)) m c -> ordinary m c.
Proof.
  intros (G & A & X) H. destruct H as [p I|p I|c a H Read]; auto.
  specialize (G p I). unfold ordinary,registered_cap in *. destruct (ptr_cap p); auto;
    destruct G as (r & At & Eq); exists r; split; congruence.
Qed.

(** An outside function can write only through a pointer it can obtain
    or by releasing a heap object. Neither route reaches a byte that
    belongs exclusively to a live local. *)
Theorem library_local ge site xs m o t b r x : sources_ok ge xs m ->
  object_region b (m_regions m) = Some r -> r_kind r = Stack -> r_life r = Live ->
  exclusive m b x -> E_safe ge site xs m o t ->
  m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x.
Proof.
  intros Good Found Kind Life Own (born & extended & src & wr & rel & ys & Grow & Offered & _ & (_ & _ & Writes & _) & _).
  destruct (grow_other _ _ _ _ _ _ Grow Found Kind Life Own) as (Same & Still & Bytes & Aux).
  rewrite <- Bytes, <- Aux. apply Writes.
  intros [(s & Member & (_ & d & obj & Eq & At & _ & Access) & Range)|
          (d & obj & _ & At & Heap & _ & Range)].
  - pose proof (write_owner _ _ _ _ _ _ _ Still Access Range) as Owner.
    pose proof (offered_ordinary _ _ _ _ Good (Offered s (in_or_app _ _ _ (or_intror Member)))) as Allowed.
    rewrite Eq,Owner in Allowed. destruct Allowed as (r' & F & N). congruence.
  - pose proof (proj2 Still _ _ At Range) as Eq. subst d. congruence.
Qed.

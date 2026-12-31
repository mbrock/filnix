(** Two accounts of the same machine call can disagree about an empty
    stack object at the start of the local arena. The caller cannot
    retire an object that none of its frames owns. A later callee that
    needs a local would therefore have nowhere to put it. *)
From Stdlib Require Import List ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import LinkedIR LocatedMemory SelectTerms SelectCrossEdge
  ImageViews ImageExtended SelectLocalSpace SelectRuntime SelectImport.
From Backend Require LinkedRows DirectPolicy.
Import ListNotations.
Local Open Scope Z_scope.

(** The earlier offer preserves every stack object that was already
    live on entry. Even an empty one occupies its base address. *)
Lemma no_offer {count : nat} (files : Fin.t count -> file) (V : @views count) i D j L ge c m b xs u k :
  let w := active_world V i D in
  LinkedRows.environments L -> ge_free ge = free_res -> canonical_environment ge ->
  canonical_memory (call_memory c) -> freed_empty (m_regions (call_memory c)) ->
  (exists a, object_region a (m_regions (call_memory c)) = Some (mkRegion a (Values.addr a) Stack Live) /\
      Values.addr a = fst (local_space w)) ->
  DirectPolicy.at_offer w L ge c m -> local_objects (callee b) <> [] ->
  ~ entry_facts files V j (invoke b xs m u k).
Proof.
  intros w Envs Free Env Canon Empty (a & At & Base) [(d & (fr & fuel & F & Run) & <-) _] Has [[Own _] _].
  assert (Sub : LinkedRows.preserves (E_link L)).
  { intros g s vs v o t [n E]. exact (LinkedRows.nested L n Envs _ _ _ _ _ _ E). }
  assert (Book : LinkedRows.book (call_memory c) (call_memory c) [fr_locals fr]).
  { eapply (LinkedRows.enter_book _ _ [] _ (call_arguments c,call_arguments c) fr);
      [apply LinkedRows.begin_book; [exact Empty|intros z (? & [] & _)]|exact F]. }
  destruct (LinkedRows.path_book _ _ _ _ _ Sub Free Env Run (conj Canon Book)) as [_ New].
  assert (N : r_kind (mkRegion a (Values.addr a) Stack Live) <> Heap) by discriminate.
  destruct (LinkedRows.untouched _ _ _ New a _ At (or_introl N)) as [Still _].
  specialize (Own Has). change (room (local_space w) (c_mem d) (budget (local_objects (callee b)))) in Own.
  destruct (local_space w) as [lo hi]. cbn [fst] in Base. destruct Own as (_ & _ & _ & _ & Room).
  destruct (local_objects (callee b)) as [|[x n] rest]; [contradiction|].
  pose proof (budget_nonnegative rest). cbn [budget] in Room. unfold stride in Room.
  specialize (Room lo ltac:(lia) a _ Still eq_refl). lia.
Qed.

(** The entry account rules out this second explanation before the
    caller runs, even if the caller itself has no local objects. *)
Lemma refused {count : nat} (files : Fin.t count -> file) (V : @views count) L first j c how b :
  ImageExtended.needs files L j -> 0 < ImageExtended.bound files first ->
  Values.addr b = fst (local_space (at_file V j)) ->
  object_region b (m_regions (call_memory c)) = Some (mkRegion b (Values.addr b) Stack Live) ->
  ~ ImageExtended.entry_account files V L first j c how.
Proof.
  intros N Size Base At [_ More]. destruct (More N) as [Room _].
  destruct (local_space (at_file V j)) as [a h]. cbn [fst] in Base.
  destruct Room as (_ & _ & _ & _ & Free).
  specialize (Free a ltac:(lia) b _ At eq_refl). lia.
Qed.

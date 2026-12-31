(** A named call can enter a leaf that allocates local objects. The
    selector has checked that no suspended caller owns a local. We
    recover the full reserve and follow the argument pointers through
    the caller's execution before giving the callee its share. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Steps ExternalMachine.
From Backend Require Import Amd64File Gimso SelectRuntime SelectTerms SelectRep SelectImport SelectCrossEdge
  FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest DirectPolicy DirectGrants DirectNarrow DirectNoLocals BufferedOrigin
  LocalNested LocalSite LocalRoot SelectInv.

Section Image.
Context {count : nat} (raw : Fin.t count -> file) (V : @views count) (providers : list (name * Fin.t count)).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Hypothesis Good : forall i, built (files i).
Hypothesis Free : forall i, ge_free (env (raw i)) = free_res.

(** The link table returns a function from the provider's own module.
    This also identifies the global table whose pointers we must check. *)
Lemma targets : LocalNested.targets files L.
Proof.
  intros ge n dst f Hit. pose proof (DirectManifest.environments raw V providers Good Free ge n dst f Hit) as Env.
  unfold L,DirectManifest.lookup,DirectManifest.binding_at in Hit.
  destruct (find_fn ge n); [discriminate|]. destruct (DirectManifest.owner providers n) as [i|]; [|discriminate].
  destruct (fast_object _ _) as [[tag x]|]; [|discriminate].
  destruct (find_fn _ _) as [[g|]|] eqn:Found; try discriminate. injection Hit as <- <-.
  split; [exists i; reflexivity|]. split.
  - change (validated (ge_module (env (files i)))).
    rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good i)))))). exact (proj1 (Good i)).
  - exact (conj (find_fn_in _ _ _ Found) Env).
Qed.

(** The selected call lowers the stack pointer without changing the thread or limit. *)
Lemma down first i D origin site b xs m p u F thread B name :
  DirectGrants.frame first (call_machine origin) ->
  direct_ask (active_world V i D) (files i) origin site b xs m p u F thread B name ->
  DirectGrants.frame first (call_machine (invoke b xs m u (address_of (addr (files i)) (S p)))).
Proof.
  intros Frame (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Lo & Align & _ & _ & Lim & Thread & _) & (_ & _ & Base & _ & Less & _) & _).
  rewrite Base in Lim,Thread. exact (DirectGrants.down _ _ _ Frame Lim Thread Lo Less Align).
Qed.

(** When the callee can reach an allocation, this call is itself a
    path to that allocation. The caller therefore holds the reserve
    even when its own file declares no local objects. *)
Lemma offer first start i D origin site b xs m p u F thread B name j q :
  LocalRoot.reserve files V first start -> entry_account files V L first i origin BufferedOrigin.ordinary ->
  ready (active_world V i D) (program (files i)) origin ->
  direct_ask (active_world V i D) (files i) origin site b xs m p u F thread B name ->
  direct_route L (files i) (files j) site b q -> DirectGrants.frame first (call_machine origin) ->
  DirectPolicy.picked (active_world V i D) L (files i) origin site xs m ->
  entry_account files V L first j (invoke b xs m u (address_of (addr (files i)) (S p))) BufferedOrigin.ordinary.
Proof.
  intros (High & _ & _ & _ & Stable & _) [[_ Rows] Parent] Ready Ask [Found _] Frame
    [[(d & Path & Eq) Keep] (l & Reach & Mem & Site & Read)].
  apply LocalRoot.entry.
  - exact (DirectNarrow.linked raw V providers Good _ _ j b Found).
  - exact (down _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Ask).
  - subst m. exact (DirectNoLocals.live raw V providers Good Free i origin d
      (initial_bytes _ _ _ Ready) (proj2 (initial_regions _ _ _ Ready)) Rows Path).
  - intros Need. destruct Ask as (_ & [(f & blk & dest & args & Member & Block & Call) _] & _).
    assert (Edge : body_edge files L i j).
    { exists f,blk,(site_name site),(callee b). split; [exact Member|]. split; [exact Block|].
      split; [exists dest,args; now left|exact Found]. }
    destruct (Parent (later files L i j Edge Need)) as (Space & Sources & All & _).
    split; [exact (Keep High Stable _ (LocalRoot.positive files first) Space)|].
    destruct (Good i) as (Valid & [Plain Reads] & _ & Env).
    pose proof (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) as Program.
    destruct (LocalSite.call_sources files L _ _ _ _ _ _ _ Program Ready targets (Free i) All Sources Reach Site Read)
      as (_ & _ & Globals & (_ & Aux & Args) & _).
    rewrite <- Mem. exact (conj (conj (Globals j) (conj Aux Args)) Globals).
Qed.
End Image.

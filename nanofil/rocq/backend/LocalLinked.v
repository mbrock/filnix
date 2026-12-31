(** A callee can call another file before it returns. Induction on
    the depth of linked calls preserves the sources of pointers and
    the bytes of older locals across the entire execution. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import LocalPop LocalCore.
From Backend Require SelectLibraryLocals.
Section Image.
Context {count:nat} (files:Fin.t count -> file) (L:links).
(** The depth bound limits crossings between files, not instructions inside each file. *)
Theorem nested : targets files L -> forall n, protects files (E_n L n).
Proof. exact (fun T => nested_by files L (body files L (core files) T)). Qed.
(** Every finite execution satisfies the same contract regardless of its depth. *)
Theorem linked : targets files L -> protects files (E_link L).
Proof. exact (fun T => linked_by files L (body files L (core files) T)). Qed.
(** The caller can account for the returned pointers and all global identities. *)
Theorem keeps_sources ge s xs m o t : targets files L -> input files ge s xs m ->
  E_link L ge s xs m o t -> persists m t /\ ImageExtended.identities files t /\ sources_ok ge (returned_words o) t.
Proof.
  intros T Pre H. destruct (linked T _ _ _ _ _ _ H Pre) as (_ & Book & G & S & _).
  exact (conj (LinkedRows.kept_ids _ _ _ Book) (conj G S)).
Qed.
(** The memory after return protects every suspended caller's local objects. *)
Theorem protected_rows ge s xs m o t : targets files L -> input files ge s xs m ->
  E_link L ge s xs m o t -> intact m t /\ forall cs, SelectLibraryLocals.scoped cs m t.
Proof.
  intros T Pre H. destruct (linked T _ _ _ _ _ _ H Pre) as (_ & _ & _ & _ & R & _).
  exact (conj R (scoped _ _ R)).
Qed.
(** The next call inherits the input conditions from the path to its instruction. *)
Theorem reached ge c d m s xs : targets files L -> valid (ge_module ge) = Some true ->
  ge_free ge = free_res -> canonical_environment ge -> ImageExtended.identities files m -> state files ge m c ->
  open_reachable (E_link L) ge c d -> open_site ge d s ->
  map_option (arg_x ge (fr_env (c_frame d))) (site_args s) = Some xs -> input files ge s xs (c_mem d).
Proof.
  intros T V F Env G Start Run Site X. exact (site_input files _ _ _ _ _ V
    (path files (core files) _ _ _ _ _ V F Env (linked T) G Run Start) Site X).
Qed.
End Image.

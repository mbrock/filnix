(** A function can copy an imported address before its [[getter]] has
    filled the cache. The loader supplies a live object at startup.
    We follow the linked IR execution to show that the object still
    exists when the caller passes control to another file. The checker
    rules out local objects in every function without testing whether
    the loader pinned the imported address. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Amd64File SelectRuntime SelectTerms SelectRep SelectImport SelectCrossEdge
  FunctionImage ImageViews Gimso LinkedIR ImageExtended.
From Backend Require LinkedRows DirectManifest DirectPolicy Ownership DirectNarrow LocatedMemory OpenIR.
Import ListNotations.

Definition test it := match it with IFunc f => DirectNarrow.flat f | _ => true end.
Definition check md := forallb test md.
Lemma empty md f : check md = true -> In (IFunc f) md -> local_objects f = [].
Proof.
  intros Ok Member. pose proof (proj1 (forallb_forall _ _) Ok _ Member) as H.
  change (DirectNarrow.flat f = true) in H. unfold DirectNarrow.flat in H. destruct (local_objects f); congruence.
Qed.

Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Definition checked := forallb (fun i => check (program (files i))) (Ownership.enumerate count).
Hypothesis Good : forall i, built (files i).
Hypothesis Free : forall i, ge_free (env (raw i)) = free_res.

(** Each nested call must preserve the caller's global regions. The
    proof uses the path to the offered memory, even when two calls
    would put the same words in the machine registers. *)
Lemma live i origin d : LocatedMemory.canonical_memory (call_memory origin) ->
  freed_empty (m_regions (call_memory origin)) -> globals files V (call_memory origin) ->
  OpenIR.open_ir_reaches (E_link L) (env (files i)) origin d -> globals files V (c_mem d).
Proof.
  intros Bytes Empty Rows (fr & fuel & Frame & Run).
  assert (Sub : LinkedRows.preserves (E_link L)).
  { intros a s xs b o t [n Eff]. exact (LinkedRows.nested L n (DirectManifest.environments raw V providers Good Free) _ _ _ _ _ _ Eff). }
  assert (B : LinkedRows.book (call_memory origin) (call_memory origin) [fr_locals fr]).
  { eapply (LinkedRows.enter_book _ _ [] (call_function origin) (call_arguments origin,call_arguments origin) fr); [|exact Frame].
    apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)]. }
  pose proof (proj2 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good i)))))) as Env.
  destruct (LinkedRows.path_book _ _ (call_memory origin) _ _ Sub (Free i) Env Run (conj Bytes B)) as [_ End].
  intros j n g flag t Value No Row. destruct (Rows j n g flag Value No Row) as (r & Found & Kind & Live).
  exists r. split; [apply (LinkedRows.untouched _ _ _ End _ _ Found); left; congruence|auto].
Qed.

Hypothesis Ok : checked = true.
Let Flat j : check (program (files j)) = true := proj1 (forallb_forall _ _) Ok j (Ownership.full _ j).
Lemma laws j : view_laws files V j.
Proof. split; intros (g & Member & Locals); exfalso; exact (Locals (empty _ _ (Flat j) Member)). Qed.

(** The checker still rules out local objects. This discharges both
    the callee's own reservation and the credit for calls within its file. *)
Lemma offer i w origin j site b xs m u k q : ready w (program (files i)) origin ->
  globals files V (call_memory origin) -> direct_route L (files i) (files j) site b q ->
  DirectPolicy.at_offer w L (env (files i)) origin m -> entry_facts files V j (invoke b xs m u k).
Proof.
  intros Ready Rows [Found _] [(d & Path & <-) _]. split.
  - split.
    + intros Bad. exfalso. exact (Bad (empty _ _ (Flat j) (DirectNarrow.linked raw V providers Good _ _ j b Found))).
    + intros (f & block & g & dest & args & _ & _ & Member & Bad & _). exfalso. exact (Bad (empty _ _ (Flat j) Member)).
  - exact (live i origin d (initial_bytes _ _ _ Ready) (proj2 (initial_regions _ _ _ Ready)) Rows Path).
Qed.
End Image.

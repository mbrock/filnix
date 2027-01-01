(** A caller can reach a [[getter]] after other files have allocated
    and freed objects. The table still comes from the loader's memory.
    We follow the framed IR path before the machine cursor forgets
    which library effects preserved that table. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine.
From Backend Require Import Located LocatedAllocation OpenLocated Gimso SelectTerms SelectCrossEdge
  FunctionImage ImageViews SelectDriver.
From Backend Require ColdLinked ColdWalk ColdContents ColdTable ColdExclusive ColdPublication
  Frozen FrozenCold BufferedOrigin PacketRun JointInvariant DirectManifest NextChoice LinkedIR.
Import ListNotations.
Local Open Scope Z_scope.

Section Carry.
Context {count : nat} (extra : list ptr) (raw : Fin.t count -> file) (V : @views count)
  (providers : list (name * Fin.t count)) (i : Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let A := files i.
Let ge := env A.
Let E := ColdLinked.framed extra L.

(** A packet may retain a snapshot that differs from its converted
    arguments. The initial frame records both lists. An ordinary
    call uses its arguments for both. *)
Definition path how c l := exists first, JointInvariant.initial raw V providers i c how first /\
  open_lreachable E ge (layout_of (program A)) first l.

Lemma ordinary c l : open_reached E (program A) ge c l -> path BufferedOrigin.ordinary c l.
Proof.
  intros (fuel & init & first & Neg & (fr & st & Frame & Load & _ & Eq) & Steps).
  exists first. split; [exists fr,st,fuel; auto|exact Steps].
Qed.

(** The entry keeps the loader's protected bytes through earlier
    calls. The cursor starts at the current call's own memory, which
    need not equal the loader's memory. *)
Definition entry how c p initial :=
  ColdContents.preserves p initial (call_memory c) /\ ColdWalk.catalog p L (call_memory c) /\
  forall fr fuel, fuel < 0 -> BufferedOrigin.entry_frame how (call_function c) (call_arguments c) = Some fr ->
    ColdWalk.cursor p extra ge (call_memory c) (mkConfig fr [] (call_memory c) fuel).

Theorem at_cut how c l data hs s frames gs md resolve table n its p :
  built A -> In (IFunc (call_function c)) (program A) -> ge_free ge = free_res -> ColdLinked.targets L ->
  FrozenCold.start data hs s frames gs md resolve table n its p = true ->
  ColdExclusive.check (map Frozen.region_of data) p (p + 8 * Z.of_nat (List.length its)) = true ->
  entry how c p (FrozenCold.logical data hs s (Some (p,map (FrozenCold.target resolve) its))) ->
  path how c l -> ColdPublication.contents (lc_mem l) p resolve its.
Proof.
  intros (Valid & [Plain Reads] & _ & Env) Member Free Targets Test Scan (Before & Catalog & Cursor)
    (first & (fr & st & fuel & Neg & Frame & Load & ->) & Path).
  destruct (environment_base _ _ _ Env) as [Module Canon].
  pose (args := match how with BufferedOrigin.ordinary => (call_arguments c,call_arguments c)
    | BufferedOrigin.packet ys xs => (ys,xs) end).
  assert (F : packet_frame (call_function c) args = Some fr) by (destruct how; exact Frame).
  destruct (PacketRun.packet_run E _ Valid Plain Reads ge _ _ _ _ _ _ Module Member F Load l Path)
    as (ir & Run & Inv & _).
  assert (Checked : Validate.valid (ge_module ge) = Some true) by (unfold ge; now rewrite Module).
  destruct (ColdWalk.path p extra L E ge (call_memory c) _ _ Checked Free Canon (ColdLinked.returns extra L p Targets)
    Catalog Run (Cursor fr fuel Neg Frame)) as (_ & _ & _ & After).
  assert (Memory : c_mem ir = lc_mem l) by (destruct Inv; reflexivity).
  rewrite <- Memory. exact (ColdTable.carried _ _ _ _ _ _ _ _ _ _ _ _ Test Scan (ColdContents.compose _ _ _ _ Before After)).
Qed.
End Carry.

(** A function can call a [[getter]] in another file even if it never
    names the table itself. Each function therefore keeps the proof for
    every table that a caller in the image can request. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Gimso SelectTerms
  SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdCarry ColdEntry ColdExclusive ColdGetter ColdPolicy ColdProvider
  DirectManifest DirectProvider NextChoice Ownership Frozen FrozenCold ImageEnvironment BufferedOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Image.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let check := ColdGetter.check files locate relocate V T data hs s frames gs.
Let resolve j := ColdProvider.resolve T (Ownership.number count j) (program (files j)).
Let line n := ins0 "call" [plt (DirectProvider.sym_of n)].

(** The file that contains the call need not be the one running now.
    Each table keeps its own protected cells in the common memory. *)
Definition carries i how c := forall k n j q g a its pc,
  check k n = Some (j,q,g,a,its) -> nth_error (code (files k)) pc = Some (line n) ->
  let b := payload_base g in
  ColdExclusive.check (map Frozen.region_of data) b (b + 8 * Z.of_nat (List.length its)) = true /\
  In (IFunc (call_function c)) (program (files i)) /\
  ColdCarry.entry extra raw V providers i how c b
    (FrozenCold.logical data hs s (Some (b,map (FrozenCold.target (resolve j)) its))).

(** One framed call carries all the tables into the child. The adapter
    need not repeat its argument conversion for each table. *)
Theorem child i how c j bound next :
  (forall k, built (files k)) -> (forall k, ge_free (env (files k)) = free_res) ->
  carries i how c -> ColdEntry.handoff extra raw V providers i how c j bound next ->
  carries j bound next.
Proof.
  intros Good Free All Sent k n dst q g a its pc Test At.
  destruct (All _ _ _ _ _ _ _ _ Test At) as (Scan & Member & Entry).
  split; [exact Scan|]. exact (ColdEntry.child_entry extra raw V providers Good Free
    _ _ _ _ _ _ _ _ Member Entry Sent).
Qed.

(** Two explanations can give different receipts for the same body.
    The second can reuse the first if its memory agrees and every
    frame it admits was already covered by the first. *)
Theorem competing i how c other d : carries i how c ->
  call_function d = call_function c -> call_memory d = call_memory c ->
  (forall fr, BufferedOrigin.entry_frame other (call_function d) (call_arguments d) = Some fr ->
    BufferedOrigin.entry_frame how (call_function c) (call_arguments c) = Some fr) ->
  carries i other d.
Proof.
  intros All Body Mem Frames k n j q g a its pc Test At.
  destruct (All _ _ _ _ _ _ _ _ Test At) as (Scan & Member & Keep & Catalog & Cursor).
  split; [exact Scan|]. split; [now rewrite Body|]. unfold ColdCarry.entry. rewrite Mem.
  split; [exact Keep|]. split; [exact Catalog|]. intros fr fuel Neg Frame.
  exact (Cursor fr fuel Neg (Frames _ Frame)).
Qed.

(** The [[getter]] needs only its own row. The caller supplies that
    row even if the cache missed after an earlier visit. *)
Theorem saved i how c n j q pc u : carries i how c ->
  nth_error (code (files i)) pc = Some (line n) ->
  ColdPolicy.saved (extra:=extra) raw locate relocate V providers T data hs s frames gs i how c n j q u.
Proof.
  intros All At g a its Test _. destruct (All _ _ _ _ _ _ _ _ Test At) as (Scan & _ & Entry).
  exact (conj Scan Entry).
Qed.
End Image.

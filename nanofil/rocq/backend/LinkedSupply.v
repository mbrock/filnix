(** A library author should not have to reconstruct the execution that
    reached a call. The stack bounds tell us where suspended callers
    can keep private bytes. The compiled plan tells us which services
    the program can request. We use those two facts to discharge the
    obligations that depend on the call history. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require Joint BufferedOrigin DirectManifest DirectGrants DirectGetter DirectProvider
  NextChoice LibraryOffer LinkedStack LinkedLoans LinkedRequests.

Section Image.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.

(** A [[getter]] that the library supplies needs no compiled code. Once
    a file uses a compiled getter, [DirectProvider.contract] covers
    every checked getter route from that file. The lock helpers that
    fill a cold cache must respect the original caller's stack loan. *)
Definition getters := forall i n, provide i n = true ->
  DirectGetter.provided files locate relocate V i n = true /\
  (DirectGetter.library files V i n = false ->
   forall D c, LinkedStack.within V start first D -> DirectGrants.frame first (call_machine c) ->
   forall k j q, DirectProvider.check files locate relocate V i k = true -> getter_route files locate i j q k ->
     getter_binding files (active_world V i D) i j k ->
     cold_sites files locate relocate (active_world V i D) (active_world V j D) i (BufferedOrigin.lender c) j q k).

(** Each file needs one contract per service and calling convention.
    The contract still covers every argument packet and every allowed
    caller, including callers with private library [[root|roots]]. *)
Definition services := forall i D c how,
  LinkedStack.within V start first D -> DirectGrants.frame first (call_machine c) ->
  BufferedOrigin.source (active_world V i D) (program (files i)) c how ->
  forall r, In r (LinkedRequests.required raw units V providers locate relocate library marks i) ->
    LinkedRequests.contract (extra:=extra) raw V providers library i D c how r.

(** This rule suffices when a helper accepts the physical caller's
    shorter loan. A runtime that inspects the original parameter list
    can instead prove [Joint.Supply_roots] directly. *)
Theorem supply : LinkedStack.on_stack raw V providers start first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  (forall i, LinkedLoans.accepts_lender (at_file V i)) -> getters -> services ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.
Proof.
  intros Runtime Guarded Accept Get Serve i D c how A Called Frame Source.
  pose proof (LinkedStack.reached (extra:=extra) raw units V providers locate relocate start first i D c how Called) as Bound.
  split.
  { intros n N. destruct (Get i n N) as [Target Cold]. unfold DirectGetter.provided in Target.
    destruct (DirectGetter.library files V i n) eqn:Lib; [now left|].
    apply andb_true_iff in Target as [Agree Check]. right. split; [exact Agree|]. split; [exact Check|].
    exact (LinkedStack.getter (extra:=extra) raw units V providers locate relocate start first i D c how
      Runtime (Cold eq_refl D c Bound Frame) Called). }
  split.
  - intro Buffered. exact (LinkedLoans.loans raw V providers first locate relocate i D c how Guarded (Accept i) Frame Source).
  - exact (proj2 (LinkedRequests.exact_requests (extra:=extra) raw units V providers locate relocate library marks i D c how)
      (Serve i D c how Bound Frame Source)).
Qed.
End Image.

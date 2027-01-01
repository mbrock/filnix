(** A machine call records where its caller will resume. It does not
    record the caller's IR memory or the contract for its result.
    At each reached instruction we choose one explanation before we
    examine any return or access. We can still show that every other
    explanation names the same return destinations. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require ColdHistory ColdRequest BufferedOrigin DirectManifest NextChoice SelectReturn BufferEntry LinkedIR.
Import ListNotations.

Section Image.
Context {extra : list Values.ptr} {loader : option ColdRequest.snapshot} {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Let explains := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.

(** The same reachable IR state must justify every attempted access,
    either by ownership or by a [[capability]]. The machine can make
    any step that the original linked execution permits. *)
Definition memory_safe : Prop :=
  forall log i p u, reaches files locate relocate start first log i p u -> let A := files i in
    recognised (code A) p /\ progress files locate relocate i p u /\
    exists rest caller D c how, explains log rest i caller D c how /\
      (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
        step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
        rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
      (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
        step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
        exists frame previous tail, rest = (frame,previous) :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v) /\
      exists ir, BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env (files caller)) c ir /\
        forall access, amd64_attempts (addr A) p u access ->
          owns BufferEntry.owned (rt A) (code A) c ir u access \/ capability_permits ir access.

(** An image that satisfies every explanation's contract satisfies
    the contract of the explanation it supplies at each instruction. *)
Theorem extended : safe_with (extra:=extra) (loader:=loader) files locate units relocate V L start first -> memory_safe.
Proof.
  intros Safe log i p u Run. destruct (Safe _ _ _ _ Run) as (Rec & Prog & (r & a & d & c & how & Why) & Each).
  split; [exact Rec|]. split; [exact Prog|]. exists r,a,d,c,how. exact (conj Why (Each _ _ _ _ _ Why)).
Qed.

(** Calls save the instruction after the call site. Returns discard
    that address even when the caller lent its frame to a [[getter]]. *)
Fixpoint pending (log : list (@event count)) : list (id * nat) :=
  match log with
  | [] => []
  | into i p _ _ _ :: earlier => (i,S p) :: pending earlier
  | back _ _ _ _ :: earlier => tl (pending earlier)
  end.

Lemma addresses log rest i caller D c how : explains log rest i caller D c how ->
  pending log = map (fun pair => (owner (fst pair),resume (fst pair))) rest.
Proof.
  intro Why. induction Why; cbn [pending map]; [reflexivity|..];
    rewrite IHWhy; reflexivity.
Qed.

(** All explanations agree on when the machine returns to the host
    and where it resumes a caller. They need not use the same test
    for accepting the returned machine state. *)
Theorem destinations log i p u rest caller D c how : memory_safe ->
  reaches files locate relocate start first log i p u -> explains log rest i caller D c how ->
  let A := files i in
  (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
    rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
  (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
    exists frame previous tail, rest = (frame,previous) :: tail /\ j = owner frame /\ q = resume frame).
Proof.
  intros Safe Run Why. destruct (Safe _ _ _ _ Run) as (_ & _ & r & a & d & b & tag & Chosen & End & Back & _).
  pose proof (addresses _ _ _ _ _ _ _ Why) as Same. rewrite (addresses _ _ _ _ _ _ _ Chosen) in Same.
  split.
  - intros op suf args h x v At Step. destruct (End _ _ _ _ _ _ At Step) as [-> Pc].
    destruct rest; [now split|discriminate].
  - intros op suf args h j q v At Step. destruct (Back _ _ _ _ _ _ _ At Step) as (f & prev & tail & -> & -> & -> & _).
    destruct rest as [|[g way] more]; [discriminate|]. exists g,way,more. injection Same as Owner Pc _. auto.
Qed.
End Image.

(** The framed proof supplies its explanation before we forget the
    handoffs. We keep the same loader snapshot and private [[root|roots]]. *)
Theorem framed {extra loader count} (raw : Fin.t count -> file) locate units relocate V providers start first :
  let files := NextChoice.image raw (DirectManifest.owner providers) V in
  let L := NextChoice.links files (DirectManifest.owner providers) in
  ColdHistory.safety (extra:=extra) (loader:=loader) raw locate units relocate V providers start first ->
  memory_safe (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Proof.
  intros files L Safe log i p u Run.
  exact (ColdHistory.observable raw locate units relocate V providers start first log i p u Safe Run).
Qed.

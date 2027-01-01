(** The cursor carries the exit selected when the function started.
    If the function suspends, its continuation keeps that exit while
    checking the child's own site and binding. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require JointPolicy JointInvariant JointAudit DirectManifest NextChoice BufferEntry ColdRequest
  RemoteActual RemoteCell PushPlan Spine Push BufferedOrigin PacketRoot SelectReturn LinkedRows
  ConvertedDelivery LinkedIR StackWindow PacketDriver SharedExit PointerBinding.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Variable ptr : JointInvariant.test count.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := LinkedIR.E_link_roots extra L.
Let root := BufferedOrigin.lender first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable fallback : id -> footprint -> function_call -> FileCall.exit_contract.
Let actual := RemoteActual.actual (extra:=extra) raw locate relocate V providers fallback.
Let origin := RemoteActual.origin (extra:=extra) raw locate relocate V providers.
Let policy := JointInvariant.policy_by (extra:=extra) ptr raw locate units relocate V providers start first actual.
Let init := JointInvariant.initial raw V providers.
Let finish := JointInvariant.finish_by locate first actual.
Let visit := JointInvariant.visit_by (extra:=extra) raw locate relocate V providers first actual.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable route : forall i, footprint -> JointPolicy.policy raw locate relocate V providers i.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Definition cursor exit i D c how := JointPolicy.cursor (private:=extra) raw locate units relocate V providers i D how
  (route i D) Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (init i c).
Definition body_with rest i D c how p u := entry i D c how /\ exists exit : FileCall.exit_contract,
  (PointerBinding.valid c how -> exit = fallback i D c) /\
  (forall x v o m, exit c (Returned x) v o m -> x = SelectReturn.caller_pc (call_machine c)) /\
  finish exit rest i D c how /\ cursor exit i D c how p u.
Definition inv_with := PushPlan.invariant raw locate relocate V providers first body_with visit.

(** The return address belongs to the crossing even before we learn
    whether the machine has kept the entire root stack mapped. *)
Lemma location frame prev j d c how site : origin frame prev j d c how site ->
  locate (SelectReturn.caller_pc (call_machine c)) = Some (owner frame,resume frame).
Proof.
  intros (i & p & u & q & D & parent & recv & cfg & F & ys & words & pl & rc & -> & _ & Ask & _).
  destruct Ask as (_ & _ & _ & _ & [Pc _] & xs & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & [Ret _] & _). now rewrite Ret,Cont.
Qed.

(** One cursor suffices. Each other account reads its own result from
    the same cell after proving that it started with this packet. *)
Theorem converted_with rest frame prev j d c how site p v :
  let exit := ConvertedDelivery.returned E (active_world V j d) (env (files j)) site in
  LinkedRows.environments L -> entry (owner frame) (saved frame) (parent frame) prev ->
  entry j d c how -> origin frame prev j d c how site -> PacketRoot.adapter c = true ->
  cursor exit j d c how p v -> body_with ((frame,prev)::rest) j d c how p v.
Proof.
  intros exit Envs Parent Child Here Adapter Cursor. split; [exact Child|]. exists exit.
  split.
  { intro Valid. destruct Here as (i & p0 & u & q & D & b & receive & cfg & F & ys & words & pl & rc & _ & -> & _).
    specialize (Valid ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Adapter,Bool.andb_false_r)). discriminate. }
  split; [exact (RemoteCell.returning E _ _ site c)|]. split; [|exact Cursor].
  intros t (o & m & Out). rewrite (location _ _ _ _ _ _ _ Here). intro Full.
  refine (proj2 (RemoteActual.finish_with (extra:=extra) raw locate units relocate V providers start first fallback
    rest frame prev j d c how site t Envs Parent Child Here Adapter _ Full)).
  intros s Other. exists o,m.
  pose proof (RemoteCell.all_sites extra raw locate relocate V providers frame prev j d c how site s _ t o m Here Other Out) as Read.
  destruct Here as (i & r & u & q & D & parent & recv & cfg & F & ys & words & pl & rc & _ & -> & _).
  unfold RemoteActual.at_label. now rewrite Adapter.
Qed.
End Loaded.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let cur := JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services actual.
Definition body := @body_with None policy.
Definition inv := @inv_with None policy.
Definition Every := PushPlan.Every (extra:=extra) raw locate units relocate V providers start first body visit.
Definition converted := @converted_with None policy.

(** A call that does not need conversion uses the shared exit. *)
Lemma standard rest i D c how p u :
  (forall x v o m, fallback i D c c (Returned x) v o m -> x = SelectReturn.caller_pc (call_machine c)) ->
  entry i D c how -> finish (fallback i D c) rest i D c how -> cur (fallback i D c) i D c how p u ->
  body rest i D c how p u.
Proof. intros Pc Entry Finish Cursor. split; [exact Entry|]. exists (fallback i D c). split; [reflexivity|auto]. Qed.

(** The access proof still uses the entry binding. The exit proof uses
    the corresponding continuation, including after a nested call. *)
Theorem audit (Good : forall i, built (files i)) rest i caller D c how p u :
  inv rest i caller D c how p u -> StackWindow.full root u ->
  Spine.observe (extra:=extra) files locate relocate L first root actual rest i caller D c how p u.
Proof.
  intros [(-> & _ & (_ & _ & Source & _) & exit & Same & Pc & Finish & Current)|(_ & state & Now & Visit)] Full.
  2: exact (proj1 (Visit p u Now) Full).
  destruct (JointAudit.frame _ _ _ _ (proj1 (Good i)) (proj1 Source)) as [Member Frame].
  destruct (JointPolicy.audit (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) (init i c)
    (fun r t l => JointAudit.access (extra:=extra) raw V providers i c how r t l (Good i) Member)
    p u (Good i) Member Frame Current) as (Rec & Prog & Access).
  pose proof (JointPolicy.exiting (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) (init i c) Pc p u) as Exit.
  split; [exact Rec|]. split; [exact Prog|]. split.
  - intros op suf args h x v At Step. destruct (Exit op suf args h _ v Current At Step) as (-> & Gone & Report).
    specialize (Finish v Report). rewrite Gone in Finish. exact Finish.
  - split; [|exact Access]. intros op suf args h j q v At Step Space.
    destruct (Exit op suf args h _ v Current At Step) as [Hit Report].
    specialize (Finish v Report). rewrite Hit in Finish. exact (Finish Space).
Qed.

Lemma labels rest i caller D c how p u n : inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Label (LSym n)) -> inv rest i caller D c how (S p) u.
Proof.
  intros [(Eq & (Tie & Back & log & R & Depth) & Entry & exit & Same & Pc & Finish & Cur)|(Ne & state & Here & More)] At.
  - left. split; [exact Eq|]. split.
    + split; [exact Tie|]. split; [exact Back|]. exists log. split; [eapply skip; eassumption|exact Depth].
    + split; [exact Entry|]. exists exit. split; [exact Same|]. split; [exact Pc|]. split; [exact Finish|].
      exact (JointPolicy.label (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
        (fun _ => BufferEntry.owned) (fun _ => exit) (init i c) p u n Cur At).
  - right. split; [exact Ne|]. exists state. split; [exact (proj1 (proj2 (More p u Here)) n At)|exact More].
Qed.

Lemma inside rest i caller D c how p u op suf args h q v : inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> inv rest i caller D c how q v.
Proof.
  intros [(Eq & (Tie & Back & log & R & Depth) & Entry & exit & Same & Pc & Finish & Cur)|(Ne & state & Here & More)] At Step.
  - left. split; [exact Eq|]. split.
    + split; [exact Tie|]. split; [exact Back|]. exists log. split; [|exact Depth].
      exact (execute files locate relocate i c log i p u op suf args h i q None v R At Step).
    + split; [exact Entry|]. exists exit. split; [exact Same|]. split; [exact Pc|]. split; [exact Finish|].
      exact (JointPolicy.move (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
        (fun _ => BufferEntry.owned) (fun _ => exit) (init i c) p u op suf args h q v Cur At Step).
  - right. split; [exact Ne|]. exists state. split; [|exact More].
    exact (proj2 (proj2 (proj2 (More p u Here)) op suf args h i q None v At Step)).
Qed.

(** The child supplies its own actual return. Resuming the parent
    restores the exit that the parent selected before this push. *)
Theorem choose log i p u j q v : Push.crossing files locate relocate start first root log i p u j q v ->
  Spine.covers (extra:=extra) files locate units relocate V L start first inv log i p u ->
  Spine.suspend (extra:=extra) files locate units relocate V L start first root inv actual log i p u j q.
Proof.
  intros Cross Cover rest caller D c how Why.
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  destruct (Cover rest caller D c how Why) as [(Eq & (Tie & Back & Prefix) & Entry & exit & Same & Pc & Finish & Cur)|(Ne & state & Here & More)].
  2: { exact (False_rect _ (proj2 (proj2 (More p u Here)) op suf args h j q (Some (into i p u j q)) v At Step)). }
  subst caller. split; [reflexivity|].
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) (init i c) p u op suf args h j q v Cur At Step)
    as (accept & [[Bad _]|[Physical Offer]] & Resume); [exact (False_rect _ Bad)|].
  destruct (Offer log rest v Cross At Why Entry Prefix) as (receive & who & d & child & bound & Child & Answer).
  exists receive,who,d,child,bound. split; [exact Child|]. intros t Rec Actual Full Replay.
  left. split; [reflexivity|]. split.
  - split; [exact Tie|]. split; [exact Back|]. destruct Prefix as (l & Run & Depth). exact (Replay i c l O Run Depth).
  - split; [exact Entry|]. exists exit. split; [exact Same|]. split; [exact Pc|]. split; [exact Finish|]. exact (Resume t (Answer t Rec Actual Full Replay) Replay).
Qed.

(** Admission still owes a body for every account at every crossing. *)
Theorem safe : (forall i, built (files i)) -> (forall i, StackWindow.keeps root (rt (files i))) ->
  StackWindow.full root (call_machine first) ->
  (forall p, label_pc (code (files start)) (call_label first) = Some p ->
    inv [] start start (registered_frame (at_file V start)) first BufferedOrigin.ordinary p (call_machine first)) ->
  Every -> safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros Good Keeps Full Begin Handlers.
  exact (Spine.safe (extra:=extra) files locate units relocate V L start first root inv actual Keeps Full Begin
    (audit Good) labels inside (Push.push (extra:=extra) files locate units relocate V L start first root inv actual choose Handlers)).
Qed.
End Image.

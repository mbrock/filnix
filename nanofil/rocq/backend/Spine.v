(** Two callers can put the same words in the argument registers.
    As we follow the machine one instruction at a time, we keep both
    explanations of how it got there. Each call saves the arguments
    alongside the return address. Each caller resumes with the result
    of the function it chose. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectRuntime SelectCrossEdge FunctionImage ImageExtended.
From Backend Require ImageViews LinkedIR BufferedOrigin ImageHistory StackWindow SelectReturn BufferEntry ColdRequest.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr} {loader : option ColdRequest.snapshot}.
Section Prefix.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Local Abbreviation binding := BufferedOrigin.binding.
Local Abbreviation saved_frames := (list (@suspended count * binding)).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Variable stack_owner : function_call.
Let account := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let run := reaches files locate relocate start first.
Let replay := ImageHistory.replay files locate relocate.
Let returning := ImageHistory.returning files locate relocate.
Variable invariant : saved_frames -> id -> id -> footprint -> function_call -> binding -> nat -> machine -> Prop.
Variable actual : @suspended count -> binding -> id -> id -> footprint -> function_call -> binding -> machine -> Prop.
Definition seen log i := exists rest caller D c how, account log rest i caller D c how.
Definition same log later i := forall rest caller D c how,
  account log rest i caller D c how <-> account later rest i caller D c how.
Definition covers_with log i p u := forall rest caller D c how, account log rest i caller D c how ->
  invariant rest i caller D c how p u.
Local Abbreviation covers := covers_with.
Definition matched rest i caller D c how j q v := exists frame prev tail,
  rest = (frame,prev)::tail /\ j = owner frame /\ q = resume frame /\ accepts frame v /\
  actual frame prev i caller D c how v.
Definition accepts_all log i j q v := forall rest caller D c how, account log rest i caller D c how ->
  matched rest i caller D c how j q v.

(** The selector chooses one child for each caller. Its continuation
    receives the return evidence for that very child, including the
    binding under which the child ran. *)
Definition suspend_with log i p u j q := forall rest caller D c how, account log rest i caller D c how ->
  caller = i /\ exists receive who B child bound, let frame := Suspend i (S p) D c receive in
    account (into i p u j q :: log) ((frame,how)::rest) j who B child bound /\
    forall v, receive v -> actual frame how j who B child bound v -> StackWindow.full stack_owner v ->
      replay i p u i (S p) v -> invariant rest i i D c how (S p) v.
Local Abbreviation suspend := suspend_with.

Local Unset Elimination Schemes.
Inductive resumable : list (@event count) -> id -> nat -> machine -> Prop :=
| layer log i p u : seen log i -> covers log i p u ->
    (forall later j q v, same log later i -> accepts_all log i j q v -> StackWindow.full stack_owner v ->
       returning i p u j q v -> resumable (back i j q v :: later) j q v) -> resumable log i p u.

Lemma advance log i p u q v : resumable log i p u -> replay i p u i q v -> covers log i q v -> resumable log i q v.
Proof.
  intros Stack Steps Now. inversion Stack as [???? Seen _ Resume]; subst.
  constructor; [exact Seen|exact Now|]. intros later j r t Same All Full Return.
  apply Resume; [exact Same|exact All|exact Full|]. intros s a history n Run Depth.
  destruct (Steps _ _ _ _ Run Depth) as (more & Next & Size). exact (Return _ _ _ _ Next Size).
Qed.

Lemma enter log i p u op suf args h j q v :
  resumable log i p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  suspend log i p u j q -> covers (into i p u j q :: log) j q v -> resumable (into i p u j q :: log) j q v.
Proof.
  intros Stack At Step Push Cover. inversion Stack as [???? (r & a & d & f & how & Old) _ Resume]; subst.
  refine (ImageHistory.enter_with files locate relocate
    (fun l s k w D (x : function_call * binding) => account l s k w D (fst x) (snd x))
    (fun s k w D x => invariant s k w D (fst x) (snd x))
    (fun s k w D x dst pc t => matched s k w D (fst x) (snd x) dst pc t /\ StackWindow.full stack_owner t)
    resumable log i p u op suf args h j q v _ _ _ At Step _ _ _).
  - intros l k b t (s & w & D & [c way] & Why) Each Back. constructor.
    + now exists s,w,D,c,way.
    + intros rest who B child tag. exact (Each rest who B (child,tag)).
    + intros later dst pc y Same All Full. apply Back.
      * intros rest who B [child tag]. exact (Same rest who B child tag).
      * intros rest who B [child tag] X. split; [exact (All _ _ _ _ _ X)|exact Full].
  - now exists r,a,d,(f,how).
  - intros later dst pc y Same All Return. apply Resume.
    + intros s w D c way. exact (Same s w D (c,way)).
    + intros s w D c way X. exact (proj1 (All s w D (c,way) X)).
    + exact (proj2 (All r a d (f,how) Old)).
    + exact Return.
  - intros s w D [c way]. exact (Cover s w D c way).
  - intros rest caller D [c way] Was. cbn [fst snd] in Was |- *.
    destruct (Push _ _ _ _ _ Was) as (-> & g & e & R & z & tag & Child & Continue).
    exists ((Suspend i (S p) D c g,way)::rest),e,R,(z,tag). split; [exact Child|].
    intros later k b t New [(fr & prev & tail & Eq & K & B & Accept & Actual) Full].
    injection Eq as E H _. subst fr prev. split; [exact K|]. split; [exact B|]. intro Replay.
    split; [|now apply Continue].
    exact (resume_at files locate units relocate V L start first later rest (Suspend i (S p) D c g)
      way j e R z tag t New Accept).
  - intros later t Same rest caller D [c way] After. unfold account in After. inversion After; subst.
    match goal with H : @explains_with _ _ _ _ _ _ _ _ _ _ _ later ?s _ ?w ?B ?z ?tag |- _ =>
      pose proof (proj2 (Same s w B (z,tag)) H) as Earlier end.
    unfold account in Earlier. inversion Earlier; subst; assumption.
Qed.

(** Every retained account must justify the instruction. Only one
    account has to exist. The return proof supplies both the caller's
    receipt and any stronger result that its continuation needs. *)
Definition observe rest i caller D c how p u := let A := files i in
  recognised (code A) p /\ progress files locate relocate i p u /\
  (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
    rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
  (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
    StackWindow.full stack_owner v -> matched rest i caller D c how j q v) /\
  exists ir, BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env (files caller)) c ir /\
    forall access, amd64_attempts (addr A) p u access ->
      owns BufferEntry.owned (rt A) (code A) c ir u access \/ capability_permits ir access.

(** ## What each instruction must preserve *)

(** The induction needs one explanation to show that the machine can
    step. Each explanation must justify the memory accesses and the
    destination of a return. *)

(** Runtime helpers keep the root's stack addresses mapped. *)
Hypothesis HelpersKeepStack : forall i, StackWindow.keeps stack_owner (rt (files i)).
(** The initial machine maps the root's stack before execution starts. *)
Hypothesis RootStackMapped : StackWindow.full stack_owner (call_machine first).
(** The selector shows how execution starts at the first function's label. *)
Hypothesis Start : forall p, label_pc (code (files start)) (call_label first) = Some p ->
  invariant [] start start (registered_frame (ImageViews.at_file V start)) first BufferedOrigin.ordinary p (call_machine first).
(** The active instruction must justify its accesses and any return. *)
Hypothesis Audit : forall rest i caller D c how p u, invariant rest i caller D c how p u ->
  StackWindow.full stack_owner u -> observe rest i caller D c how p u.
(** Skipping a label preserves the invariant without changing registers. *)
Hypothesis Label : forall rest i caller D c how p u n, invariant rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Label (LSym n)) -> invariant rest i caller D c how (S p) u.
(** A step inside one file keeps the same explanation of the call log. *)
Hypothesis Inside : forall rest i caller D c how p u op suf args h q v, invariant rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> invariant rest i caller D c how q v.
(** A call must say how each caller will resume and how each possible
    callee starts running. *)
Hypothesis Push : forall log i p u op suf args h j q v, run log i p u -> covers log i p u ->
  StackWindow.full stack_owner u -> StackWindow.full stack_owner v ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  suspend log i p u j q /\ covers (into i p u j q :: log) j q v.

Lemma prefixes log i p u : run log i p u -> resumable log i p u /\ StackWindow.full stack_owner u.
Proof.
  intro Run. induction Run as [p At|log i p u n Run IH At|log i p u op suf args h j q change v Run IH At Step].
  - split; [|exact RootStackMapped]. constructor.
    + do 5 eexists. constructor.
    + intros rest caller D c how Why. inversion Why; subst. now apply Start.
    + intros later j q v Same All. destruct (All _ _ _ _ _ (start_at files locate units relocate V L start first))
        as (frame & prev & tail & Eq & _). discriminate.
  - destruct IH as [IH Full]. split; [|exact Full]. inversion IH as [???? _ Cover _]; subst.
    eapply advance; [exact IH| |].
    + intros s a history n0 Reach Depth. exists history. split; [eapply skip; eassumption|exact Depth].
    + intros rest caller D c how Why. eapply Label; [exact (Cover _ _ _ _ _ Why)|exact At].
  - destruct IH as [IH Full]. inversion IH as [???? (r & d & e & f & way & Why) Cover Resume]; subst.
    pose proof (proj1 (Audit _ _ _ _ _ _ _ _ (Cover _ _ _ _ _ Why) Full)) as Rec.
    pose proof (StackWindow.next_full files locate relocate stack_owner i p h _ u j q change v (HelpersKeepStack i)
      (Rec _ _ _ At) Step Full) as Next. split; [|exact Next].
    destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ Step) as [[Eq Evt]|[Evt|Evt]]; subst change.
    + subst j. eapply advance; [exact IH| |].
      * intros s a history n Reach Depth. exists history. split; [|exact Depth].
        exact (execute files locate relocate s a history i p u op suf args h i q None v Reach At Step).
      * intros rest caller D c how X. eapply Inside; [exact (Cover _ _ _ _ _ X)|exact At|exact Step].
    + destruct (Push _ _ _ _ _ _ _ _ _ _ _ Run Cover Full Next At Step) as [Chosen Every].
      exact (enter _ _ _ _ _ _ _ _ _ _ _ IH At Step Chosen Every).
    + apply Resume; [unfold same; intros; reflexivity| |exact Next|].
      * intros rest caller D c how X. destruct (Audit _ _ _ _ _ _ _ _ (Cover _ _ _ _ _ X) Full) as (_ & _ & _ & Back & _).
        exact (Back _ _ _ _ _ _ _ At Step Next).
      * intros s a history n Reach Depth. exists (back i j q v :: history). split.
        -- exact (execute files locate relocate s a history i p u op suf args h j q (Some (back i j q v)) v Reach At Step).
        -- now apply shallower.
Qed.

Theorem safe_with : ImageExtended.safe_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Proof.
  intros log i p u Run A. destruct (prefixes _ _ _ _ Run) as [Stack Full].
  inversion Stack as [???? Seen Cover _]; subst. pose proof Seen as (r & a & d & f & way & Why).
  destruct (Audit _ _ _ _ _ _ _ _ (Cover _ _ _ _ _ Why) Full) as (Rec & Prog & _).
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Seen|]. intros rest caller D c how X.
  destruct (Audit _ _ _ _ _ _ _ _ (Cover _ _ _ _ _ X) Full) as (_ & _ & End & Back & Allow).
  split; [exact End|]. split; [|exact Allow]. intros op suf args h j q v At Step.
  destruct (Back _ _ _ _ _ _ _ At Step (StackWindow.next_full files locate relocate stack_owner i p h _ u j q _ v
    (HelpersKeepStack i) (Rec _ _ _ At) Step Full)) as (frame & prev & tail & Eq & Owner & Pc & Accept & _).
  exists frame,prev,tail. auto.
Qed.
End Prefix.
End PrivateRoots.

(** Ordinary callers have no loader snapshot. They keep the same
    stack obligations and the same safety conclusion. *)
Definition covers {extra count} := @covers_with extra None count.
Definition suspend {extra count} := @suspend_with extra None count.
Definition safe {extra count} := @safe_with extra None count.

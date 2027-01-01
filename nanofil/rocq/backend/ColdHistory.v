(** Several calls can explain the same machine registers. When a call
    enters another body, we keep the caller's framed path to the exact
    arguments and memory of that child. Every machine step still needs
    an explanation, and every explanation we keep must justify all the
    memory accesses at that step. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require ColdEntry ColdEntryHistory ColdRequest BufferedOrigin DirectManifest NextChoice
  ImageHistory Spine StackWindow Push SelectReturn BufferEntry LinkedIR.
Import ListNotations.

Section History.
Context {extra : list Values.ptr} {loader : option ColdRequest.snapshot} {count : nat}.
Local Abbreviation id := (Fin.t count).
Local Abbreviation binding := BufferedOrigin.binding.
Local Abbreviation frames := (list (@suspended count * binding)).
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
Definition why := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let run := reaches files locate relocate start first.
Let replay := ImageHistory.replay files locate relocate.

(** A [[getter]] or a refusal borrows the caller's frame. A new body
    must receive the memory and argument binding of the framed call. *)
Definition pass i (D : footprint) c how j who d child bound :=
  (who = i /\ d = D /\ child = c /\ bound = how) \/
  (who = j /\ ColdEntry.handoff extra raw V providers i how c j bound child).

Local Unset Elimination Schemes.
(** The suspended frame identifies the very parent whose path justifies
    the push. On return we restore that frame's original binding. *)
Inductive account : list (@event count) -> frames -> id -> id -> footprint -> function_call -> binding -> Prop :=
| begin_at : account [] [] start start (registered_frame (at_file V start)) first BufferedOrigin.ordinary
| push log rest i p u j q D c how receive who d child bound :
    account log rest i i D c how ->
    why (into i p u j q :: log) ((Suspend i (S p) D c receive,how)::rest) j who d child bound ->
    pass i D c how j who d child bound ->
    account (into i p u j q :: log) ((Suspend i (S p) D c receive,how)::rest) j who d child bound
| pop log rest frame prev j who d child bound v :
    account log ((frame,prev)::rest) j who d child bound -> accepts frame v ->
    account (back j (owner frame) (resume frame) v :: log) rest (owner frame) (owner frame)
      (saved frame) (parent frame) prev.

Theorem erase log rest i caller D c how :
  account log rest i caller D c how -> why log rest i caller D c how.
Proof.
  revert rest i caller D c how. induction log as [|event log IH]; intros rest i caller D c how Why;
    inversion Why; subst; [constructor|assumption|].
  eapply resume_at; [eapply IH|]; eassumption.
Qed.

(** The argument applies to all tables at once. A return discards the
    child's proof and recovers the proof saved on the stack. *)
Theorem carried T data hs s fs gs log rest i caller D c how :
  let keep := ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s fs gs in
  (forall k, built (files k)) -> (forall k, ge_free (env (files k)) = free_res) ->
  keep start BufferedOrigin.ordinary first -> account log rest i caller D c how ->
  keep caller how c /\ Forall (fun pair => keep (owner (fst pair)) (snd pair) (parent (fst pair))) rest.
Proof.
  intros keep Good Free Root. revert rest i caller D c how.
  induction log as [|event log IH]; intros rest i caller D c how Why; inversion Why; subst.
  - split; [exact Root|constructor].
  - match goal with Parent : account log _ _ _ _ _ _, Pass : pass _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (IH _ _ _ _ _ _ Parent) as [Here Tail]; rename Pass into Transfer end.
    split; [|constructor; [exact Here|exact Tail]].
    destruct Transfer as [(-> & _ & -> & ->)|[-> Sent]]; [exact Here|].
    exact (ColdEntryHistory.child raw locate relocate V providers T data hs s fs gs
      _ _ _ _ _ _ Good Free Here Sent).
  - match goal with Child : account log _ _ _ _ _ _ |- _ =>
      exact (proj1 (Forall_cons_iff _ _ _) (proj2 (IH _ _ _ _ _ _ Child))) end.
Qed.

Variable root : function_call.
Variable inv : frames -> id -> id -> footprint -> function_call -> binding -> nat -> machine -> Prop.
Variable actual : @suspended count -> binding -> id -> id -> footprint -> function_call -> binding -> machine -> Prop.
Let cross := Push.crossing files locate relocate start first root.
Definition covers log i p u := forall rest caller D c how, account log rest i caller D c how ->
  inv rest i caller D c how p u.

(** The caller chooses a child whose receipt lets it resume. The child
    needs its own framed explanation at the assigned destination. *)
Definition suspend log i p u j q := forall rest caller D c how, account log rest i caller D c how ->
  caller = i /\ exists receive who d child bound, let frame := Suspend i (S p) D c receive in
    account (into i p u j q :: log) ((frame,how)::rest) j who d child bound /\
    forall v, receive v -> actual frame how j who d child bound v -> StackWindow.full root v ->
      replay i p u i (S p) v -> inv rest i i D c how (S p) v.

(** The handler checks every framed explanation of the crossing, even
    when the caller chose a different receipt for its own return. *)
Definition ordinary := forall log i p u j q v rest D c how receive who d child bound,
  cross log i p u j q v -> account log rest i i D c how -> inv rest i i D c how p u ->
  why (into i p u j q :: log) ((Suspend i (S p) D c receive,how)::rest) j who d child bound ->
  pass i D c how j who d child bound -> inv ((Suspend i (S p) D c receive,how)::rest) j who d child bound q v.

Hypothesis Keeps : forall i, StackWindow.keeps root (rt (files i)).
Hypothesis Full : StackWindow.full root (call_machine first).
Hypothesis Start : forall p, label_pc (code (files start)) (call_label first) = Some p ->
  inv [] start start (registered_frame (at_file V start)) first BufferedOrigin.ordinary p (call_machine first).
Hypothesis Audit : forall rest i caller D c how p u, inv rest i caller D c how p u ->
  StackWindow.full root u -> Spine.observe (extra:=extra) files locate relocate L first root actual rest i caller D c how p u.
Hypothesis LabelStep : forall rest i caller D c how p u n, inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Label (LSym n)) -> inv rest i caller D c how (S p) u.
Hypothesis Inside : forall rest i caller D c how p u op suf args h q v, inv rest i caller D c how p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> inv rest i caller D c how q v.
Hypothesis Choose : forall log i p u j q v, cross log i p u j q v -> covers log i p u -> suspend log i p u j q.
Hypothesis Every : ordinary.

(** Each layer remembers how to resume all its callers. Nested calls
    may extend the log, but they must restore exactly the explanations
    that awaited the return. *)
Let explained log rest i caller D (x : function_call * binding) := account log rest i caller D (fst x) (snd x).
Let valid rest i caller D (x : function_call * binding) := inv rest i caller D (fst x) (snd x).
Let receipt rest i caller D (x : function_call * binding) j q v :=
  Spine.matched actual rest i caller D (fst x) (snd x) j q v /\ StackWindow.full root v.
Inductive stack : list (@event count) -> id -> nat -> machine -> Prop :=
| layer log i p u : (exists r a d x, explained log r i a d x) ->
    (forall r a d x, explained log r i a d x -> valid r i a d x p u) ->
    (forall later j q v, (forall r a d x, explained log r i a d x <-> explained later r i a d x) ->
      (forall r a d x, explained log r i a d x -> receipt r i a d x j q v) ->
      ImageHistory.returning files locate relocate i p u j q v -> stack (back i j q v :: later) j q v) ->
    stack log i p u.

Lemma advance log i p u q v : stack log i p u -> replay i p u i q v -> covers log i q v -> stack log i q v.
Proof.
  intros Stack Steps Now. inversion Stack as [???? Seen _ Resume]; subst.
  constructor; [exact Seen|intros r a d [c how]; exact (Now r a d c how)|].
  intros later j t y Same All Return. apply Resume; [exact Same|exact All|].
  intros s a history n Run Depth. destruct (Steps _ _ _ _ Run Depth) as (more & Next & Size).
  exact (Return _ _ _ _ Next Size).
Qed.

(** The machine records the push only once. Each caller nevertheless
    selects its own child, and each return uses that child's receipt. *)
Lemma enter log i p u op suf args h j q v : stack log i p u -> cross log i p u j q v ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  stack (into i p u j q :: log) j q v.
Proof.
  intros Stack Cross At Step. inversion Stack as [???? Seen Cover Resume]; subst.
  refine (ImageHistory.enter_with files locate relocate explained valid receipt stack log i p u op suf args h j q v
    layer Seen Resume At Step _ _ _).
  - intros r a d [c how] Child. cbn [explained valid fst snd] in Child |- *.
    inversion Child; subst. eapply Every; [exact Cross|eassumption| |eassumption|eassumption].
    match goal with Parent : account log ?rest i i ?D ?o ?way |- _ => exact (Cover rest i D (o,way) Parent) end.
  - intros r a d [c how] Parent. cbn [explained fst snd] in Parent.
    destruct (Choose _ _ _ _ _ _ _ Cross (fun s w b z tag => Cover s w b (z,tag)) r a d c how Parent)
      as (-> & g & e & B & child & bound & Child & Continue).
    exists ((Suspend i (S p) d c g,how)::r),e,B,(child,bound). split; [exact Child|].
    intros later k b t New [(fr & prev & tail & Eq & K & Pc & Accept & Actual) Mapped].
    injection Eq as E H _. subst fr prev. split; [exact K|]. split; [exact Pc|]. intro Replay.
    split; [|exact (Continue t Accept Actual Mapped Replay)].
    exact (pop later r (Suspend i (S p) d c g) how j e B child bound t New Accept).
  - intros later t Same r a d [c how] After. unfold explained in After |- *. cbn [fst snd] in After |- *.
    inversion After; subst.
    match goal with H : account later ?s _ ?w ?B ?z ?tag |- _ =>
      pose proof (proj2 (Same s w B (z,tag)) H) as Earlier end.
    unfold explained in Earlier. cbn [fst snd] in Earlier. inversion Earlier; subst; assumption.
Qed.

(** We induct on the machine's original execution. A step without a
    crossing leaves the log alone. A return consumes exactly one layer. *)
Theorem prefixes log i p u : run log i p u -> stack log i p u /\ StackWindow.full root u.
Proof.
  intro Run. induction Run as [p At|log i p u n Run IH At|log i p u op suf args h j q change v Run IH At Step].
  - split; [|exact Full]. constructor.
    + exists [],start,(registered_frame (at_file V start)),(first,BufferedOrigin.ordinary). exact begin_at.
    + intros r a d [c how] Why. unfold explained in Why. cbn [fst snd] in Why. inversion Why; subst. now apply Start.
    + intros later j q v Same All.
      destruct (All [] start _ (first,BufferedOrigin.ordinary) begin_at) as [(frame & prev & tail & Eq & _) _]. discriminate.
  - destruct IH as [IH Mapped]. split; [|exact Mapped]. inversion IH as [???? _ Cover _]; subst.
    eapply advance; [exact IH| |].
    + intros s a history n0 Reach Depth. exists history. split; [eapply skip; eassumption|exact Depth].
    + intros r a d c how Why. exact (LabelStep _ _ _ _ _ _ _ _ _ (Cover r a d (c,how) Why) At).
  - destruct IH as [IH Mapped]. inversion IH as [???? (r & a & d & x & Why) Cover Resume]; subst.
    pose proof (proj1 (Audit _ _ _ _ _ _ _ _ (Cover r a d x Why) Mapped)) as Rec.
    pose proof (StackWindow.next_full files locate relocate root i p h _ u j q change v (Keeps i)
      (Rec _ _ _ At) Step Mapped) as Next. split; [|exact Next].
    destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ Step) as [[Eq Evt]|[Evt|Evt]]; subst change.
    + subst j. eapply advance; [exact IH| |].
      * intros s b history n Reach Depth. exists history. split; [|exact Depth].
        exact (execute files locate relocate s b history i p u op suf args h i q None v Reach At Step).
      * intros rest who D c how X. eapply Inside; [exact (Cover rest who D (c,how) X)|exact At|exact Step].
    + eapply enter; [exact IH| |exact At|exact Step]. split; [exact Run|]. split; [exact Mapped|].
      split; [exact Next|]. exists op,suf,args,h. now split.
    + apply Resume; [intros; reflexivity| |].
      * intros rest who D y X. split; [|exact Next].
        destruct (Audit _ _ _ _ _ _ _ _ (Cover rest who D y X) Mapped) as (_ & _ & _ & Back & _).
        exact (Back _ _ _ _ _ _ _ At Step Next).
      * intros s b history n Reach Depth. exists (back i j q v :: history). split.
        -- exact (execute files locate relocate s b history i p u op suf args h j q (Some (back i j q v)) v Reach At Step).
        -- now apply shallower.
Qed.

(** The observation uses the original return addresses, receipts and
    access predicate. It makes no assumption about which access the
    machine attempts or which result the procedure returns. *)
Definition observes rest i caller c how p u := let A := files i in
  (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
    rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
  (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
    exists frame (prev : binding) tail, rest = (frame,prev)::tail /\ j = owner frame /\ q = resume frame /\ accepts frame v) /\
  exists ir, BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env (files caller)) c ir /\
    forall access, amd64_attempts (addr A) p u access ->
      owns BufferEntry.owned (rt A) (code A) c ir u access \/ capability_permits ir access.

Definition safety := forall log i p u, run log i p u ->
  recognised (code (files i)) p /\ progress files locate relocate i p u /\
  (exists rest caller D c how, account log rest i caller D c how) /\
  forall rest caller D c how, account log rest i caller D c how -> observes rest i caller c how p u.

Theorem safe : safety.
Proof.
  intros log i p u Run. destruct (prefixes _ _ _ _ Run) as [Stack Mapped].
  inversion Stack as [???? (r & a & d & [f way] & Why) Cover _]; subst.
  destruct (Audit _ _ _ _ _ _ _ _ (Cover r a d (f,way) Why) Mapped) as (Rec & Prog & _).
  split; [exact Rec|]. split; [exact Prog|]. split; [now exists r,a,d,f,way|].
  intros rest caller D c how X.
  destruct (Audit _ _ _ _ _ _ _ _ (Cover rest caller D (c,how) X) Mapped) as (_ & _ & End & Back & Allow).
  split; [exact End|]. split; [|exact Allow]. intros op suf args h j q v At Step.
  destruct (Back _ _ _ _ _ _ _ At Step (StackWindow.next_full files locate relocate root i p h _ u j q _ v
    (Keeps i) (Rec _ _ _ At) Step Mapped)) as (frame & prev & tail & Eq & Owner & Pc & Accept & _).
  exists frame,prev,tail. auto.
Qed.

(** After we forget the handoffs, every reached state still has an
    ordinary explanation that accounts for its returns and accesses. *)
Corollary observable log i p u : safety -> run log i p u ->
  recognised (code (files i)) p /\ progress files locate relocate i p u /\
  exists rest caller D c how, why log rest i caller D c how /\ observes rest i caller c how p u.
Proof.
  intros Safe Run. destruct (Safe _ _ _ _ Run) as (Rec & Prog & (r & a & d & c & how & Why) & Each).
  split; [exact Rec|]. split; [exact Prog|]. exists r,a,d,c,how.
  exact (conj (erase _ _ _ _ _ _ _ Why) (Each _ _ _ _ _ Why)).
Qed.
End History.

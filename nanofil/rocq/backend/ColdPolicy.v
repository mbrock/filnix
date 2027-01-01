(** A caller that leaves its file for a table [[getter]] still owns
    the frame and the roots it lent. The policy saves the caller's
    exact IR path at the cut. A later visit can then recover the
    table without treating a nested call as a new program start. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditRegisters Amd64AuditTransfer Amd64Checks Amd64NativeHeap Located Gimso SelectTerms SelectRep
  SelectRuntime SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require ColdAlternative ColdCarry ColdDispatch ColdJoint ColdLocks ColdGetter ColdLinked
  ColdExclusive ColdProvider DirectManifest DirectGetter DirectProvider DirectGrants NextChoice
  JointPolicy JointInvariant JointAudit ImagePolicy LinkedStack NativeEntry BufferedOrigin Push BufferEntry ImageHistory
  SelectCold SelectRetained SelectGetterRoots SelectHelper SelectRun Ownership Frozen FrozenCold ImageEnvironment
  ImageExtended Spine StackWindow ColdRequest PushPlan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Policy.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let check := ColdGetter.check files locate relocate V T data hs s frames gs.
Let provide := ColdAlternative.provided files locate relocate V T data hs s frames gs.
Let line n := ins0 "call" [plt (DirectProvider.sym_of n)].

(** These are runtime promises about the physical stack of a reached
    caller. The provider owns the instructions, so its file supplies
    the helper permissions. A cache hit uses neither promise. *)
Definition loans := forall i D c how,
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  DirectGrants.frame first (call_machine c) -> BufferedOrigin.source (active_world V i D) (program (files i)) c how ->
  forall j q p u n g a its, check i n = Some (j,q,g,a,its) ->
  nth_error (code (files i)) p = Some (line n) -> foreign files locate relocate i (line n) u = Some (j,q) ->
  ImagePolicy.prefix files locate relocate i c p u -> SelectHelper.miss u g ->
  ColdLocks.locks raw locate relocate V providers i j D c q p u /\ ColdJoint.batch raw locate relocate V providers i j D c q p u.

Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let resolve j := ColdProvider.resolve T (Ownership.number count j) (program (files j)).

(** The entry carries the loader's proof of ownership forward to the
    current frame. Only the row knows the framed path from there to
    this instruction. Both facts must concern the same checked table. *)
Definition saved how c n j q u := forall g a its, check i n = Some (j,q,g,a,its) -> SelectHelper.miss u g ->
  let b := payload_base g in
  ColdExclusive.check (map Frozen.region_of data) b (b + 8 * Z.of_nat (List.length its)) = true /\
  ColdCarry.entry extra raw V providers i how c b (FrozenCold.logical data hs s (Some (b,map (FrozenCold.target (resolve j)) its))).

Definition cut j q how c p x u accept := exists n l K ro arr,
  x = line n /\ nth_error (code A) p = Some x /\ foreign files locate relocate i x u = Some (j,q) /\ pushable files i p u /\
  (value_only_import (program A) n \/ outside_name (program A) n) /\
  DirectGetter.provided files locate relocate V i n = false /\ provide i n = true /\
  ColdCarry.path extra raw V providers i how c l /\ saved how c n j q u /\
  room c u /\ SelectRetained.retained_on w (program A) c l u K ro arr /\ SelectCold.entry_roots w c l K u /\
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall z, ~ (limit (call_machine c) - stack_slack <= z < stack u) -> bytes t z = bytes u z) ->
    SelectCold.intact w (BufferedOrigin.lender c) u t) /\
  accept = SelectGetterRoots.getter_return w (program A) (env A) (BufferedOrigin.lender c) n u l K ro.

(** The original offers keep their evidence and their return rules.
    The extra arm records a table request only when the original
    decision refused that very name. *)
Variable pointer : JointInvariant.test count.
Variable evidence : @suspended count -> BufferedOrigin.binding -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> machine -> Prop.
Let prior := JointInvariant.selected_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D.
Definition offer j q how c p x u accept := prior j q how c p x u accept \/ cut j q how c p x u accept.
Definition policy := JointPolicy.Policy raw locate relocate V providers i (fun _ _ _ _ _ _ => False)
  (fun how c p x u accept => exists j q, foreign files locate relocate i x u = Some (j,q) /\ pushable files i p u /\
     offer j q how c p x u accept) offer (fun _ _ _ _ _ _ => iff_refl _).
Let request how := JointPolicy.request (private:=extra) raw locate units relocate V providers i D how policy.

Lemma previous how c p x u accept :
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D) c p x u accept ->
  request how c p x u accept.
Proof.
  intros [[[Bad _]|(j & q & Away & Push & Offer)]|Local]; [contradiction| |now right].
  left. right. exists j,q. split; [exact Away|]. split; [exact Push|now left].
Qed.

(** The caller can request exactly the postcondition it needs. It
    does not have to predict whether the provider finds a warm cache. *)
Theorem send how c p u n j q l K ro arr :
  nth_error (code A) p = Some (line n) -> (S p < List.length (code A))%nat ->
  foreign files locate relocate i (line n) u = Some (j,q) ->
  (value_only_import (program A) n \/ outside_name (program A) n) ->
  DirectGetter.provided files locate relocate V i n = false -> provide i n = true ->
  ColdCarry.path extra raw V providers i how c l -> saved how c n j q u ->
  room c u -> SelectRetained.retained_on w (program A) c l u K ro arr -> SelectCold.entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall z, ~ (limit (call_machine c) - stack_slack <= z < stack u) -> bytes t z = bytes u z) ->
    SelectCold.intact w (BufferedOrigin.lender c) u t) ->
  request how c p (line n) u (SelectGetterRoots.getter_return w (program A) (env A) (BufferedOrigin.lender c) n u l K ro).
Proof.
  intros At Size Away Kind Old New Path History Room State Roots Preserve.
  assert (Push : pushable files i p u).
  { destruct Room as ([Low _] & _ & _ & _ & _ & Access). split; [exact Size|]. split; [lia|apply Access; now left]. }
  left. right. exists j,q. split; [exact Away|]. split; [exact Push|]. right.
  exists n,l,K,ro,arr. repeat first [assumption|reflexivity|split].
Qed.

(** The crossing supplies the actual saved return address. The
    provider may stop or return. Every return that satisfies its
    receipt lets this caller resume with the checked pointer. *)
Theorem visit how c log rest j q p x u v accept :
  built A -> built (files j) -> ge_free (env A) = free_res -> ColdLinked.targets L ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> image_linked files locate units relocate -> services_at files locate V j ->
  DirectGrants.guarded_grants files V first locate relocate -> loans -> cut j q how c p x u accept ->
  exists receive, ColdDispatch.receipt raw locate relocate V providers i j D c T data hs s frames gs how p q u receive /\
    JointInvariant.visit (extra:=extra) raw locate relocate V providers first
    ((Suspend i (S p) D c receive,how)::rest) j i D c how q v /\ forall t, receive t -> accept t.
Proof.
  intros Caller Build Free Targets Entry Prefix Cross Runtime Linked Services Grants Loans
    (n & l & K & ro & arr & -> & At & Away & Push & Kind & Old & New & Path & History & Room & State & Roots & Preserve & ->).
  pose proof Entry as (Called & _ & [Src _] & Honest & _ & _ & Frame & _).
  refine (ColdDispatch.visit (extra:=extra) raw locate units relocate V providers start first i j D c T data hs s frames gs
    how log rest n q p u v l K ro arr Caller Build Entry Prefix Cross At Push Kind Away Old New Room State Roots Preserve
    Runtime Linked Services Grants _).
  intros g a its Check Miss. split.
  - destruct (History g a its Check Miss) as [Scan Saved].
    destruct (ColdAlternative.target files locate relocate V T data hs s frames gs i _ _ _ _ _ _ _ _ _ Check Kind Away) as (_ & _ & Value).
    pose proof Caller as (Valid & _ & _ & Env).
    destruct (ColdGetter.sound files locate relocate V T data hs s frames gs i D n j q g a its Check Value Env Honest)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Start).
    exact (ColdCarry.at_cut extra raw V providers i how c l _ _ _ _ _ _ _ _ _ _ _ Caller
      (proj1 (JointAudit.frame _ _ _ _ Valid Src)) Free Targets Start Scan Saved Path).
  - exact (Loans i D c how Called Frame Src j q p u n g a its Check At Away Prefix Miss).
Qed.

(** A crossing either keeps the earlier offer or starts the table
    visit. In both cases the suspended caller resumes only after
    the return has replayed the intervening machine steps. *)
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable exit : FileCall.exit_contract.
Let cur c how := JointPolicy.cursor (private:=extra) raw locate units relocate V providers i D how policy
  Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c).

Let relocated j c := ColdDispatch.relocated raw locate relocate V providers i j D c T data hs s frames gs.
Let why := ImageExtended.explains_extended_roots (extra:=extra) files locate units relocate V L start first.
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Let history := ImageExtended.explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.

(** Enabling the loader preserves every ordinary explanation. In
    particular, it does not replace a published pair with a miss. *)
Lemma enable log rest j caller d child bound :
  why log rest j caller d child bound -> history log rest j caller d child bound.
Proof.
  intro Past. induction Past; try contradiction; econstructor; eassumption.
Qed.

(** A later getter can run after another table has already returned.
    Neither kind of receipt requires erasing that earlier visit. *)
Lemma explain log rest j q p u c how receive :
  history log rest i i D c how ->
  ColdDispatch.receipt raw locate relocate V providers i j D c T data hs s frames gs how p q u receive ->
  history (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j i D c how.
Proof.
  intros Parent [(n & x & Route & At & Form & Getter)|Miss].
  - eapply ImageExtended.getter_call; eassumption.
  - exact (ImageExtended.relocated_getter files locate units relocate V L start first log rest i D c how p u j q receive Parent Miss).
Qed.

(** Every explanation of this miss must justify the provider's steps,
    even if the caller selected a different explanation. We recover
    the exact reply from the request and borrow only at that site. *)
Theorem every how c log rest j q p u v receive :
  built A -> built (files j) ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> DirectGrants.guarded_grants files V first locate relocate ->
  loans -> relocated j c how p q u receive ->
  i <> j /\ JointInvariant.visit (extra:=extra) raw locate relocate V providers first
    ((Suspend i (S p) D c receive,how)::rest) j i D c how q v.
Proof.
  intros Caller Build Entry Prefix Cross Runtime Grants Loans
    (n & l & K & ro & arr & g & a & its & At & Route & Push & Value & _ & Req & Src & Room & State & Roots & ->).
  pose proof Entry as (Called & _ & _ & _ & _ & _ & Frame & _).
  pose proof Req as (Check & Away & Miss & _).
  destruct (Loans i D c how Called Frame Src j q p u n g a its Check At Away Prefix Miss) as [Locks Batch].
  pose proof (ColdLocks.pair raw locate units relocate V providers first i j D c q p u Build Linked (Services j) Grants Frame Locks) as Pair.
  split; [exact (proj1 Route)|].
  exact (ColdJoint.visit (extra:=extra) raw locate units relocate V providers start first i j D c T data hs s frames gs
    how log rest n q p u v l K ro arr g a its Caller Build Entry Prefix Cross At Push Value Req Room State Roots Runtime Linked (Services j) Pair Batch).
Qed.

(** A getter cannot replace the body of its caller. The visit arm
    of the stack invariant therefore works for any body predicate. *)
Theorem handler body how c log rest j q p u v :
  built A -> built (files j) ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> DirectGrants.guarded_grants files V first locate relocate ->
  loans -> Push.relocated (loader:=loader) files locate relocate V
    (PushPlan.invariant raw locate relocate V providers first body
      (JointInvariant.visit (extra:=extra) raw locate relocate V providers first)) i p u j q v rest D c how.
Proof.
  intros Caller Build Entry Prefix Cross Runtime Grants Loans receive Miss. right.
  exact (every how c log rest j q p u v receive Caller Build Entry Prefix Cross Runtime Grants Loans Miss).
Qed.

Theorem classified how c log rest j q p u v :
  built A -> built (files j) -> ge_free (env A) = free_res -> ColdLinked.targets L ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> DirectGrants.guarded_grants files V first locate relocate ->
  loans -> cur c how p u ->
  exists receive, ((exists x, nth_error (code A) p = Some x /\ prior j q how c p x u receive) \/
    ColdDispatch.receipt raw locate relocate V providers i j D c T data hs s frames gs how p q u receive /\
    JointInvariant.visit (extra:=extra) raw locate relocate V providers first
      ((Suspend i (S p) D c receive,how)::rest) j i D c how q v) /\
    forall t, receive t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cur c how (S p) t.
Proof.
  intros Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Current.
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how policy Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c)
    p u op suf args h j q v Current At Step) as (accept & [[Bad _]|[Old|New]] & Resume); [contradiction| |].
  - exists accept. split; [left; exists (Ins op suf args); now split|exact Resume].
  - destruct (visit how c log rest j q p _ u v accept Caller Build Free Targets Entry Prefix Cross Runtime Linked
      (Services j) Grants Loans New) as (receive & Request & Child & Answer).
    exists receive. split; [right; now split|]. intros t Receipt. exact (Resume t (Answer t Receipt)).
Qed.

(** Existing clients need only the visit and the continuation. *)
Theorem choose how c log rest j q p u v :
  built A -> built (files j) -> ge_free (env A) = free_res -> ColdLinked.targets L ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> DirectGrants.guarded_grants files V first locate relocate ->
  loans -> cur c how p u ->
  exists receive, ((exists x, nth_error (code A) p = Some x /\ prior j q how c p x u receive) \/
    JointInvariant.visit (extra:=extra) raw locate relocate V providers first
      ((Suspend i (S p) D c receive,how)::rest) j i D c how q v) /\
    forall t, receive t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cur c how (S p) t.
Proof.
  intros Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Current.
  destruct (classified how c log rest j q p u v Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Current)
    as (receive & Choice & Resume).
  exists receive. split; [destruct Choice as [Old|[_ Child]]; auto|exact Resume].
Qed.

(** Existing calls keep their public explanations. A published pair
    uses the existing getter rule even when the loader checked a table.
    Only the unpublished case needs a new history edge. Its callee
    retains the caller's binding and the exact suspended receipt. *)
Theorem suspend how c log rest j q p u v :
  built A -> built (files j) -> ge_free (env A) = free_res -> ColdLinked.targets L ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> DirectGrants.guarded_grants files V first locate relocate ->
  loans -> why log rest i i D c how -> cur c how p u ->
  exists receive who d child bound, let stack := (Suspend i (S p) D c receive,how)::rest in
    (why (into i p u j q::log) stack j who d child bound \/
      (who = i /\ d = D /\ child = c /\ bound = how /\ relocated j c how p q u receive /\
       JointInvariant.visit (extra:=extra) raw locate relocate V providers first stack j i D c how q v)) /\
    forall t, Spine.matched evidence stack j who d child bound i (S p) t -> StackWindow.full (BufferedOrigin.lender first) t ->
      ImageHistory.replay files locate relocate i p u i (S p) t -> cur c how (S p) t.
Proof.
  intros Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Why Current.
  destruct (classified how c log rest j q p u v Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Current)
    as (accept & [(x & At & _ & Offer)|[Request Visit]] & Resume).
  - destruct (Offer log rest v Cross At Why Entry Prefix) as (receive & who & d & child & bound & Child & Answer).
    exists receive,who,d,child,bound. split; [now left|].
    intros t (frame & prev & tail & Stack & _ & _ & Receipt & Report) Full Replay.
    injection Stack as <- <- <-. exact (Resume t (Answer t Receipt Report Full Replay) Replay).
  - exists accept,i,D,c,how. split.
    + destruct Request as [(n & x & Route & At & Form & Getter)|Miss].
      * left. eapply ImageExtended.getter_call; eassumption.
      * right. repeat first [assumption|reflexivity|split].
    + intros t (frame & prev & tail & Stack & _ & _ & Receipt & _) _ Replay.
      injection Stack as <- <- <-. exact (Resume t Receipt Replay).
Qed.

(** The first checked miss extends the original public history. A
    matching return consumes exactly the receipt saved by that edge. *)
Theorem suspend_with how c log rest j q p u v :
  built A -> built (files j) -> ge_free (env A) = free_res -> ColdLinked.targets L ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> DirectGrants.guarded_grants files V first locate relocate ->
  loans -> why log rest i i D c how -> cur c how p u ->
  exists receive who d child bound, let stack := (Suspend i (S p) D c receive,how)::rest in
    history (into i p u j q::log) stack j who d child bound /\
    forall t, Spine.matched evidence stack j who d child bound i (S p) t -> StackWindow.full (BufferedOrigin.lender first) t ->
      ImageHistory.replay files locate relocate i p u i (S p) t -> cur c how (S p) t.
Proof.
  intros Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Why Current.
  destruct (suspend how c log rest j q p u v Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Why Current)
    as (receive & who & d & child & bound & Choice & Resume).
  exists receive,who,d,child,bound. split; [|exact Resume].
  destruct Choice as [Old|(-> & -> & -> & -> & Miss & _)].
  - now apply enable.
  - apply explain; [now apply enable|now right].
Qed.
End Policy.

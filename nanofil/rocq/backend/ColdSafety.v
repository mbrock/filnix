(** A call to a relocated table can return before another call begins.
    The linked stack therefore keeps the loader's snapshot even after
    it pops the [[getter]] frame. Each caller must be able to resume
    from its chosen receipt. Every explanation that passes the caller's
    memory to the child must justify the provider's instructions. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require JointPolicy JointInvariant JointAudit DirectManifest NextChoice BufferEntry
  PushPlan Spine Push BufferedOrigin SelectReturn StackWindow LinkedStack DirectGrants PointerBinding
  ColdLinked ColdPolicy ColdRequest Frozen ImageEnvironment ColdHistory ColdChosen ColdEntryHistory.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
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
Let root := BufferedOrigin.lender first.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Variable ptr : JointInvariant.test count.
Variable actual : @suspended count -> BufferedOrigin.binding -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> machine -> Prop.
Variable fallback : id -> footprint -> function_call -> FileCall.exit_contract.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let history := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D ptr actual.
Let init := JointInvariant.initial raw V providers.
Let finish := JointInvariant.finish_by locate first actual.
Definition cursor exit i D c how := JointPolicy.cursor (private:=extra) raw locate units relocate V providers i D how
  (policy i D) Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (init i c).

(** A converted packet can have its own exit contract. The caller
    saves the contract it chose and recovers it on every return. *)
Definition body rest i D c how p u := entry i D c how /\ exists exit : FileCall.exit_contract,
  (PointerBinding.valid c how -> exit = fallback i D c) /\
  (forall x v o m, exit c (Returned x) v o m -> x = SelectReturn.caller_pc (call_machine c)) /\
  finish exit rest i D c how /\ cursor exit i D c how p u.
Let visit := JointInvariant.visit_by (extra:=extra) raw locate relocate V providers first actual.
Definition inv := PushPlan.invariant raw locate relocate V providers first body visit.
Let cross := Push.crossing files locate relocate start first root.

(** A handler need not reconstruct the loader's table from the machine
    registers. The history of the call supplies the table at entry. *)
Let carries := ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s frames gs.
Definition guarded rest i caller D c how p u := carries caller how c -> inv rest i caller D c how p u.
Definition ordinary := forall log i p u j q v rest D c how,
  cross log i p u j q v -> history log rest i i D c how -> inv rest i i D c how p u ->
  Push.handlers (extra:=extra) files locate units relocate V L first guarded i p u j q v rest D c how.
Hypothesis Good : forall i, built (files i).
Hypothesis Runtime : LinkedStack.on_stack raw V providers start first.
Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Loans : ColdPolicy.loans_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first T data hs s frames gs.
Hypothesis Free : forall i, ge_free (env (files i)) = free_res.
Hypothesis Targets : ColdLinked.targets L.

(** A provider borrows the caller's frame. Its receipt establishes
    the result without claiming that the caller itself returned. *)
Hypothesis Foreign : forall frame prev j i D c how t, i <> j -> actual frame prev j i D c how t.
Lemma every : ordinary -> forall log i p u j q v rest D c how,
  cross log i p u j q v -> history log rest i i D c how -> inv rest i i D c how p u ->
  Push.handlers_with (extra:=extra) (loader:=loader) files locate units relocate V L first guarded i p u j q v rest D c how.
Proof.
  intros Other log i p u j q v rest D c how Cross Why Here.
  split; [exact (Other _ _ _ _ _ _ _ _ _ _ _ Cross Why Here)|].
  destruct Here as [(_ & (_ & _ & Prefix) & Entry & _)|[Bad _]]; [|contradiction].
  intros receive Miss _. right.
  destruct (ColdPolicy.every (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D
    Linked Services how c log rest j q p u v receive (Good i) (Good j) Entry Prefix Cross Runtime Grants Loans Miss)
    as (Ne & state & Begin & Run).
  split; [exact Ne|]. exists state. split; [exact Begin|]. intros r t At.
  destruct (Run r t At) as (Audit & More). split; [|exact More]. intro Full.
  destruct (Audit Full) as (Rec & Prog & Done & Back & Access).
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Done|]. split; [|exact Access].
  intros op suf args h k pc z Line Step Space.
  destruct (Back op suf args h k pc z Line Step Space) as (f & prev & tail & Stack & File & Pc & Receipt & _).
  exists f,prev,tail. split; [exact Stack|]. split; [exact File|]. split; [exact Pc|]. split; [exact Receipt|now apply Foreign].
Qed.

(** The chosen call proves that a handoff exists. A different account
    can explain the same machine state, but it must justify its own
    handoff before it can use the loader's tables. *)
Lemma enter : carries start BufferedOrigin.ordinary first -> ordinary ->
  ColdHistory.ordinary (extra:=extra) (loader:=loader) raw locate units relocate V providers start first root inv.
Proof.
  intros Root Other log i p u j q v rest D c how receive who d child bound Cross Parent Here Why Pass.
  pose proof (ColdHistory.push raw locate units relocate V providers start first log rest i p u j q D c how
    receive who d child bound Parent Why Pass) as Child.
  pose proof (proj1 (ColdHistory.carried raw locate units relocate V providers start first T data hs s frames gs
    _ _ _ _ _ _ _ Good Free Root Child)) as Tables.
  pose proof (ColdHistory.erase raw locate units relocate V providers start first _ _ _ _ _ _ _ Parent) as Old.
  destruct (every Other _ _ _ _ _ _ _ _ _ _ _ Cross Old Here) as [(Ovr & Th & Gen & Get & Fast & Miss & Ref & Buf & BufGet) Table].
  enough (H : guarded ((Suspend i (S p) D c receive,how)::rest) j who d child bound q v).
  { exact (H Tables). }
  inversion Why; subst.
  - eapply Ovr; eassumption.
  - eapply Th; eassumption.
  - eapply Gen; eassumption.
  - eapply Get; eassumption.
  - eapply Fast; eassumption.
  - eapply Miss; eassumption.
  - eapply Ref; eassumption.
  - eapply Buf; eassumption.
  - eapply BufGet; eassumption.
  - eapply Table; eassumption.
Qed.

(** The receipt identifies the frame that the machine just popped.
    Replay restores the caller's path up to its next instruction. *)
Theorem choose log i p u j q v : cross log i p u j q v ->
  ColdHistory.covers (extra:=extra) (loader:=loader) raw locate units relocate V providers start first inv log i p u ->
  ColdHistory.suspend (extra:=extra) (loader:=loader) raw locate units relocate V providers start first root inv actual log i p u j q.
Proof.
  intros Cross Cover rest caller D c how Why.
  destruct (Cover rest caller D c how Why) as [(Eq & (Tie & Back & Prefix) & Entry & exit & Same & Pc & Finish & Cur)|(Ne & state & Here & More)].
  2: { destruct Cross as (_ & _ & _ & op & suf & args & h & At & Step).
       exact (False_rect _ (proj2 (proj2 (More p u Here)) op suf args h j q (Some (into i p u j q)) v At Step)). }
  subst caller. split; [reflexivity|].
  destruct (ColdChosen.suspend_with (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs
    i D ptr actual Linked Services exit how c log rest j q p u v (Good i) (Good j) (Free i) Targets Entry Prefix
    Cross Runtime Grants Loans Why Cur) as (receive & who & d & child & bound & Child & Resume).
  exists receive,who,d,child,bound. split; [exact Child|]. intros t Rec Actual Full Replay.
  left. split; [reflexivity|]. split.
  - split; [exact Tie|]. split; [exact Back|]. destruct Prefix as (l & Run & Depth). exact (Replay i c l O Run Depth).
  - split; [exact Entry|]. exists exit. split; [exact Same|]. split; [exact Pc|]. split; [exact Finish|].
    exact (Resume t Rec Actual Full Replay).
Qed.

(** A visit supplies its own instruction proof. A body instead uses
    its entry binding for accesses and its saved exit for returns. *)
Lemma audit rest i caller D c how p u : inv rest i caller D c how p u -> StackWindow.full root u ->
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

(** Labels and local steps keep the same entry and exit. Only the
    path from the function label and the current cursor advance. *)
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

(** The root begins at its own label with an empty call stack. The
    remaining handlers can assume the exact enabled history there
    and at each later crossing. *)
Theorem safe : (forall i, StackWindow.keeps root (rt (files i))) -> StackWindow.full root (call_machine first) ->
  (forall p, label_pc (code (files start)) (call_label first) = Some p ->
    body [] start (registered_frame (at_file V start)) first BufferedOrigin.ordinary p (call_machine first)) ->
  carries start BufferedOrigin.ordinary first -> ordinary ->
  ColdHistory.safety (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Proof.
  intros Keeps Full Begin Root Handlers.
  refine (ColdHistory.safe (extra:=extra) (loader:=loader) raw locate units relocate V providers start first root inv actual Keeps Full _
    audit labels inside choose (enter Root Handlers)).
  intros p Label. left. split; [reflexivity|]. split; [|exact (Begin p Label)].
  split; [exact I|]. split; [reflexivity|]. exists []. split; [now apply begin_at|constructor].
Qed.
End Image.

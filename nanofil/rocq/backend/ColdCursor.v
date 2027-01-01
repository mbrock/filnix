(** The caller needs the child's history when it reads a cold table after
    a call. The machine cursor can forget the extra condition on each IR
    step as long as the cut and the return both retain that history. *)
From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler Amd64Compiled Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage
  ImageViews ImageExtended SelectDriver SelectRouting OpenLocated.
From Backend Require DirectManifest NextChoice LinkedIR ColdLinked JointPolicy JointInvariant JointAudit
  JointFamilies BufferedOrigin BufferEntry PacketRoot ProviderDelivery SharedExit Spine SendCut SelectReturn
  SelectRun AdapterNamed AdapterCases AdapterSplit AdapterTarget RootCut RootKind Ledger Push ImageHistory StackWindow.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr} {count : nat} {arms : JointFamilies.tests count}.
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
Let E := ColdLinked.framed extra L.
Let actual := SendCut.actual_by raw V providers E.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Let exit := SharedExit.at_label_by (ir_runs E) E w ge c.
Let pointer := JointFamilies.ptr arms.
Let policy := JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first actual i D.
Let cur := JointInvariant.cur_by (extra:=extra) pointer raw locate units relocate V providers start first Linked Services actual exit i D c.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c.

(** The old return rule identifies the waiting caller and proves that it
    accepts the machine. We give this caller the original report before
    erasure, with the same child, outcome and cleanup memory. *)
Lemma finish rest how : JointInvariant.finish (extra:=extra) raw locate V providers first rest i D c how ->
  JointInvariant.finish_by locate first actual exit rest i D c how.
Proof.
  intros Finish v Report.
  pose proof (SendCut.erase_actual (extra:=extra) raw V providers E (ColdLinked.linked extra L)
    (Suspend i O D c (fun _ => True)) how i i D c how v (fun _ => Report) eq_refl) as Old.
  specialize (Finish v Old). destruct (locate _) as [[j q]|]; [|exact Finish].
  intro Full. destruct (Finish Full) as (frame & prev & tail & Stack & File & Pc & Accept & _).
  exists frame,prev,tail. exact (conj Stack (conj File (conj Pc (conj Accept (fun _ => Report))))).
Qed.

Lemma returning x v o t : exit c (Returned x) v o t -> x = SelectReturn.caller_pc (call_machine c).
Proof.
  unfold exit,SharedExit.at_label_by. destruct (BufferedOrigin.fixed_buffer c).
  { intros (post & [(fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pc & _) _] & _). exact Pc. }
  destruct (PacketRoot.adapter c) eqn:Adapter.
  - unfold ProviderDelivery.result,PacketRoot.result. rewrite Adapter.
    intros [[(fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & Pc & _) _] _]. exact Pc.
  - intros (ls & [Base _] & _). exact (proj1 (proj2 Base)).
Qed.

(** The cursor supplies the report only on a return instruction that
    the processor executes. A return from the first call has no caller
    in the image and must leave through the original address. *)
Theorem observe rest how p u : built A -> entry how ->
  JointInvariant.finish (extra:=extra) raw locate V providers first rest i D c how -> cur how p u ->
  Spine.observe (extra:=extra) files locate relocate L first (BufferedOrigin.lender first) actual rest i i D c how p u.
Proof.
  intros Good (_ & _ & Source & _) Back Current.
  pose proof (finish rest how Back) as Finish.
  destruct (JointAudit.frame _ _ _ _ (proj1 Good) (proj1 Source)) as [Member Frame].
  pose (init := JointInvariant.initial raw V providers i c).
  destruct (JointPolicy.audit (private:=extra) raw locate units relocate V providers i D how policy Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) init
    (fun r t l => JointAudit.access (extra:=extra) raw V providers i c how r t l Good Member)
    p u Good Member Frame Current) as (Rec & Prog & Access).
  pose proof (JointPolicy.exiting (private:=extra) raw locate units relocate V providers i D how policy Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) init returning p u) as Exit.
  split; [exact Rec|]. split; [exact Prog|]. split.
  - intros op suf args h x v At Step.
    destruct (Exit op suf args h _ v Current At Step) as (-> & Gone & Report).
    specialize (Finish v Report). rewrite Gone in Finish. exact Finish.
  - split; [|exact Access]. intros op suf args h j q v At Step Space.
    destruct (Exit op suf args h _ v Current At Step) as [Hit Report].
    specialize (Finish v Report). rewrite Hit in Finish. exact (Finish Space).
Qed.

Let ordinary := BufferedOrigin.ordinary.
Let mode := SendCut.mode (extra:=extra) raw V providers pointer locate units relocate start first actual Linked Services i D ordinary.
Let tree := SelectRun.tree (addr A) E (policy_of mode) BufferEntry.owned exit ge (layout_of md) c.

(** The offer fixes the child before it runs. Matching the top frame
    on return gives the caller both its receipt and that child's report. *)
Theorem choose log rest p u j q v :
  let why := explains_extended_roots (extra:=extra) files locate units relocate V L start first in
  let lender := BufferedOrigin.lender first in
  Push.crossing files locate relocate start first lender log i p u j q v ->
  why log rest i i D c ordinary -> entry ordinary -> reaches mode c p u -> cur ordinary p u ->
  exists receive who d child bound, let stack := (Suspend i (S p) D c receive,ordinary)::rest in
    why (into i p u j q::log) stack j who d child bound /\
    forall t, Spine.matched actual stack j who d child bound i (S p) t -> StackWindow.full lender t ->
      ImageHistory.replay files locate relocate i p u i (S p) t -> cur ordinary (S p) t.
Proof.
  intros why lender Cross Why Entry Prefix Current.
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D ordinary policy Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c)
    p u op suf args h j q v Current At Step) as (accept & [[Bad _]|[_ Offer]] & Resume); [contradiction|].
  destruct (Offer log rest v Cross At Why Entry Prefix) as (receive & who & d & child & bound & Child & Answer).
  exists receive,who,d,child,bound. split; [exact Child|].
  intros t (frame & prev & tail & Stack & _ & _ & Receipt & Report) Full Replay.
  injection Stack as <- <- <-. exact (Resume t (Answer t Receipt Report Full Replay) Replay).
Qed.

(** Between cuts the cursor needs only the ordinary path. At a cut the
    leaf still carries the full invariant, so the next segment starts
    with its framed history intact. *)
Lemma handoff cut rep l p u :
  (forall m q v, reaches mode c q v -> cut q = true -> rep c m q v -> tree cut rep false m q v) ->
  reaches mode c p u -> open_reached E md ge c l -> tree cut rep false l p u -> cur ordinary p u.
Proof.
  intros Restart Prefix Path Run.
  assert (Forget : forall m q v, tree cut rep false m q v ->
    SelectRun.tree (addr A) (LinkedIR.E_link_roots extra L) (policy_of mode) BufferEntry.owned exit ge
      (layout_of md) c cut rep false m q v).
  { intros m q v T. exact (SelectRun.carry_path (addr A) E _ _ _ exit exit ge (layout_of md) c cut rep rep
      m false m q v (ColdLinked.linked extra L ge) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) T (rt_refl _ _ _)). }
  apply ProviderCursor.handoff. split; [exact Prefix|]. exists cut,rep,l. split.
  - intros m q v Reach T. change (SelectRun.tree (addr A) (LinkedIR.E_link_roots extra L) (policy_of mode)
      BufferEntry.owned exit ge (layout_of md) c cut rep (cut q) m q v) in T.
    destruct (cut q) eqn:Hit; [|exact T]. inversion T; subst. apply Forget. now apply Restart.
  - split; [|exact (Forget _ _ _ Run)].
    destruct (AdapterNamed.project (extra:=extra) raw V providers i c E (ColdLinked.linked extra L) l Path)
      as (fuel & initial & s & Neg & (fr & st & Frame & Load & _ & Eq) & Steps).
    exists s. split; [|exact Steps]. exists fr,st,fuel. split; [exact Neg|]. split; [exact Frame|]. now split.
Qed.

(** We use the packet row at the current instruction and again whenever
    a later cut selects a packet. The other cases must still handle
    erased copies, pending results and instructions outside this family. *)
Theorem packet library provide marks os (a : addresses (rt A) (output_lines os)) (m : routing a) x l p u inner :
  let rep := AdapterCases.at_cut E w md os a ge m c in
  let cut := cuts os md in
  let named := AdapterSplit.named (extra:=extra) raw locate units relocate V providers library marks i D c os in
  let choice := AdapterTarget.choice (extra:=extra) raw locate units relocate V providers library marks i D c in
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  JointFamilies.Pop (extra:=extra) raw V providers ->
  JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  JointFamilies.Generic (extra:=extra) raw locate units relocate V providers library marks start first Linked Services pointer ->
  entry ordinary -> PacketRoot.adapter c = true -> force_pieces (Regs.module_code_allocated md) = Some os ->
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of m = policy_of mode ->
  AdapterCases.silent E w md os a ge m c ->
  (forall d, AdapterCases.handles E w md os a ge m c [d] (fun _ _ => True)) ->
  (forall y s q v b, site os md y s q -> cut q = true -> reaches m c q v -> SelectFamilies.fam_silent y = false ->
    RootCut.current w md os a ge true (RootKind.support w md os a m) [] c b s q v ->
    open_reached E md ge c s -> Ledger.account w (call_memory c) (lc_mem s) ->
    (item_start os md q /\ named y /\ choice y) \/
    run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) cut
      (AdapterCases.either E w md os a ge m c) c false s q v) ->
  site os md x l p -> cut p = true -> reaches m c p u -> item_start os md p ->
  RootCut.current w md os a ge true (RootKind.support w md os a m) [] c inner l p u ->
  open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  named x -> choice x -> cur ordinary p u.
Proof.
  intros rep cut named choice Gates Pop Offer Runtime Entry Test Built Listing Policy Silent Pending Other Site Cut Reach Start Now Path Book Named Hit.
  pose proof (AdapterNamed.framed_row (extra:=extra) (arms:=arms) raw locate units relocate V providers i D c
      library provide marks start first Linked Services Gates Pop Offer Runtime Entry Test os a m Built Listing Policy) as Row.
  assert (Transfer : forall s q v,
    run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) cut rep c false s q v ->
    tree cut rep false s q v).
  { intros s q v Run. apply as_tree in Run. unfold tree,exit,SharedExit.at_label_by,BufferedOrigin.fixed_buffer.
    rewrite Test,Bool.andb_false_r,<- Policy.
    change (SelectRun.tree (addr (File md (output_lines os) (rt A) a ge (table A))) E (policy_of m)
      BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) c cut rep false s q v) in Run.
    rewrite <- Listing in Run. exact Run. }
  refine (handoff cut rep l p u _ _ Path _).
  - intros s q v Prefix At State. apply Transfer.
    refine (AdapterCases.again E w md os a ge m c Silent _ Pending s q v _ State); [|unfold reaches; now rewrite Policy].
    intros y t r z b Line IsCut Seen Active Current Past Paid.
    destruct (Other y t r z b Line IsCut Seen Active Current Past Paid) as [[Begin Call]|Run]; [|exact Run].
    exact (Row y t r z b Line IsCut Seen Begin Current Past Paid Call).
  - unfold reaches in Reach. now rewrite Policy in Reach.
  - apply Transfer. eapply settle_by; [exact (AdapterCases.settle E w md os a ge m c Silent)|].
    exact (Row x l p u inner Site Cut Reach Start Now Path Book (conj Named Hit)).
Qed.
End Image.

(** A root call has no suspended caller. A later crossing must justify
    each explanation of the child, even when the selector chose another
    explanation for the same machine step. We prove both obligations
    for the bindings that the current image check admits. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require JointAssembly.
From Backend Require JointInvariant DirectManifest NextChoice RemoteActual PushPlan Spine JointPolicy
  BufferedOrigin PointerBinding PacketRoot SharedExit PacketDriver RemoteJoint RemoteCompatible
  JointFamilies JointStart JointAdapter ProviderCursor SelectRun SelectReturn BufferEntry StackWindow
  FixedActivation Joint Push LinkedIR Rows.
Import ListNotations.

(** We change only the evidence that a caller receives on return.
    The caller resumes at the same instruction with the same access permissions. *)
Lemma tree {rt lines} (a : addresses rt lines) E prefix leaves choice (ask ask' : function_call -> nat -> line -> machine -> (machine -> Prop) -> Prop) own exit ge lo c cut rep :
  (forall p x u k, ask c p x u k -> ask' c p x u k) ->
  forall stop l p u,
  SelectRun.tree a E (SelectRun.Policy prefix leaves ask choice) own exit ge lo c cut rep stop l p u ->
  SelectRun.tree a E (SelectRun.Policy prefix leaves ask' choice) own exit ge lo c cut rep stop l p u.
Proof.
  intro Send. fix IH 5. intros stop l p u Run.
  destruct Run as [l p u Done|l m p u n At Move Tail|l p u op suf args x At Safe Stay Next Halt Progress|
    l p u op suf args accept x At Safe Away Ask Resume].
  - now apply SelectRun.leaf.
  - eapply SelectRun.label_step; [exact At|exact Move|exact (IH _ _ _ _ Tail)].
  - eapply SelectRun.local_step; [exact At|exact Safe|exact Stay| |exact Halt|exact Progress].
    intros h j v Pick Step. destruct (Next h j v Pick Step) as (m & Path & More).
    exists m. exact (conj Path (IH _ _ _ _ More)).
  - eapply SelectRun.transfer; [exact At|exact Safe|exact Away|exact (Send _ _ _ _ Ask)|].
    intros v Yes Prefix. destruct (Resume v Yes Prefix) as (m & Path & More).
    exists m. exact (conj Path (IH _ _ _ _ More)).
Qed.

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
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let old := PushPlan.actual (extra:=extra) raw V providers.
Let new := RemoteActual.actual (extra:=extra) raw locate relocate V providers shared.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable arms : JointFamilies.tests count.
Let ptr := JointFamilies.ptr arms.
Let request evidence i D how := JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
  (JointInvariant.policy_by (extra:=extra) ptr raw locate units relocate V providers start first evidence i D).
Let cur evidence i D c how := JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services
  evidence (shared i D c) i D c how.
Let inv := RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Let prior := JointInvariant.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services.
Lemma cursor a b i D c how :
  (forall p x u k, request a i D how c p x u k <-> request b i D how c p x u k) ->
  forall p u, cur a i D c how p u -> cur b i D c how p u.
Proof.
  intro Same. fix IH 3. intros p u Run.
  destruct Run as [p u (Reach & cut & rep & l & Restart & Path & Tree)|p u op suf args x At Stay Safe Next].
  - apply ProviderCursor.handoff. split; [exact Reach|]. exists cut,rep,l.
    split; [|split; [exact Path|]].
    + intros m q v Here Tail.
      refine (tree _ _ _ _ _ (request a i D how) (request b i D how) _ _ _ _ c cut rep
        (fun r y t k => proj1 (Same r y t k)) _ _ _ _ (Restart m q v Here _)).
      exact (tree _ _ _ _ _ (request b i D how) (request a i D how) _ _ _ _ c cut rep
        (fun r y t k => proj2 (Same r y t k)) _ _ _ _ Tail).
    + exact (tree _ _ _ _ _ (request a i D how) (request b i D how) _ _ _ _ c cut rep
        (fun r y t k => proj1 (Same r y t k)) _ _ _ _ Tree).
  - eapply ProviderCursor.local; [exact At|exact Stay|exact Safe|].
    intro h. destruct (Next h) as [(j & v & Step & More)|Stop]; [|now right].
    left. exists j,v. exact (conj Step (IH j v More)).
Qed.

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Hypothesis Gates : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first.

(** Under the current checks every possible explanation of a push
    has a standard binding. This is where variadic admission would
    require a stronger argument about the destination. *)
Lemma requests i D how c p x u k : request old i D how c p x u k <-> request new i D how c p x u k.
Proof.
  pose proof Gates as (_ & _ & _ & _ & _ & _ & _ & ([Pass _] & Local & _ & _ & Need) & _).
  assert (History : forall log rest j caller B b bound,
    explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest j caller B b bound ->
    PointerBinding.valid b bound).
  { intros log rest j caller B b bound Why.
    exact (proj1 (PointerBinding.history (extra:=extra) raw units V providers locate relocate library provide marks ptr
      (JointFamilies.local arms) (JointFamilies.abort arms) Local Pass Need start first log rest j caller B b bound Why)). }
  split; intros [[Legacy|(j & q & Away & Room & Physical & Offer)]|Answer];
    try (left; left; exact Legacy); try (right; exact Answer).
  all: left; right; exists j,q; split; [exact Away|]; split; [exact Room|]; split; [exact Physical|];
    apply (RemoteCompatible.offer (extra:=extra) raw locate units relocate V providers start first i D j q how c p x u k History); exact Offer.
Qed.

Lemma lift rest i caller D c how p u : prior rest i caller D c how p u -> inv rest i caller D c how p u.
Proof.
  intros [(Eq & Point & Entry & Finish & Cur)|(Ne & state & Now & Visit)].
  - left. split; [exact Eq|]. split; [exact Point|].
    pose proof (JointFamilies.bindings arms raw locate units relocate V providers library provide marks start first Gates
      i D c how (proj1 Entry)) as Valid.
    refine (RemoteJoint.standard (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared
      rest i D c how p u (PacketDriver.returning (extra:=extra) raw V providers i D c) Entry _ _).
    + exact (proj2 (RemoteCompatible.finish (extra:=extra) raw locate relocate V providers first rest i D c how Valid) Finish).
    + exact (cursor old new i D c how (requests i D how c) p u Cur).
  - right. split; [exact Ne|]. exists state. split; [exact Now|]. intros r t Here.
    destruct (Visit r t Here) as [Observe Steps]. split; [|exact Steps]. intro Full.
    destruct (Observe Full) as (Rec & Prog & Out & Back & Access).
    split; [exact Rec|]. split; [exact Prog|]. split; [exact Out|]. split; [|exact Access].
    intros op suf args h j q v At Step Space.
    destruct (Back op suf args h j q v At Step Space) as (f & prev & tail & Eq & Owner & Resume & Accept & _).
    exists f,prev,tail. do 4 (split; [assumption|]). intro Bad. contradiction.
Qed.

Lemma parent rest i D c how p u : inv rest i i D c how p u -> prior rest i i D c how p u.
Proof.
  intros [(_ & Point & Entry & exit & Same & Pc & Finish & Cur)|[Bad _]]; [|contradiction].
  pose proof (JointFamilies.bindings arms raw locate units relocate V providers library provide marks start first Gates
    i D c how (proj1 Entry)) as Valid.
  rewrite (Same Valid) in Finish,Cur. left. split; [reflexivity|]. split; [exact Point|].
  split; [exact Entry|]. split.
  - exact (proj1 (RemoteCompatible.finish (extra:=extra) raw locate relocate V providers first rest i D c how Valid) Finish).
  - exact (cursor new old i D c how (fun r x v k => iff_sym (requests i D how c r x v k)) p u Cur).
Qed.

(** The loader starts with no saved continuation. We use the same
    entry account and the same private stack mapping as the ordinary
    proof, then transport the selected body to the indexed policy. *)
Lemma begin : Joint.LocalRoot raw V providers start first ->
  FixedActivation.admission (at_file V start) (files start) first ->
  honest (at_file V start) (rt (files start)) -> locate (SelectReturn.caller_pc (call_machine first)) = None ->
  returns_outside (addr (files start)) first -> globals files V (call_memory first) ->
  PacketRoot.stack_space (at_file V start) (BufferedOrigin.lender first) ->
  PrivateHeap.registered extra (call_memory first) ->
  JointFamilies.Select (extra:=extra) raw locate units relocate V providers start first Linked Services ptr ->
  forall p, label_pc (code (files start)) (call_label first) = Some p ->
    inv [] start start (registered_frame (at_file V start)) first BufferedOrigin.ordinary p (call_machine first).
Proof.
  intros Reserve Fixed Honest Outside Returns Globals Space Roots Select p At.
  pose proof (JointAdapter.initial (extra:=extra) raw locate units relocate V providers start first Reserve Fixed Globals p At) as Init.
  apply lift. left. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 Init)))|].
  exact (JointStart.begin (extra:=extra) raw locate units relocate V providers start first Fixed Honest Outside Returns Space Roots
    Linked Services Select p Init).
Qed.

(** We transport every account, including getter visits and refusals.
    The proof does not identify the child chosen by the selector with
    the child in any other account. *)
Lemma every : JointFamilies.Every (extra:=extra) raw locate units relocate V providers start first Linked Services ptr ->
  RemoteJoint.Every (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Proof.
  intros Every log i p u j q v rest D c how Cross Why Inv.
  destruct (Every log i p u j q v rest D c how Cross Why (parent _ _ _ _ _ _ _ Inv))
    as (Override & Thunk & Generic & Getter & Fast & Miss & Refuse & Buffered & Visit).
  unfold Push.handlers. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - intros s b xs m F thread d n child Over Ask Route Account. apply lift. exact (Override s b xs m F thread d n Over Ask Route Account).
  - intros s b xs m F thread d child Ask Route At Account. apply lift. exact (Thunk s b xs m F thread d Ask Route At Account).
  - intros s b xs m F thread d r child Ask Get Def Route Account. apply lift. exact (Generic s b xs m F thread d r Ask Get Def Route Account).
  - intros n receive l Route At Form Ask. apply lift. exact (Getter n receive l Route At Form Ask).
  - intros d child receive Event Account. apply lift. exact (Fast d child receive Event Account).
  - intros d child bound receive Event Account. apply lift. exact (Miss d child bound receive Event Account).
  - intros receive Event. apply lift. exact (Refuse receive Event).
  - intros d child receive Event Account. apply lift. exact (Buffered d child receive Event Account).
  - intros n receive Route At Ask. apply lift. exact (Visit n receive Route At Ask).
Qed.

(** The checked rows supply the existing selector and the handlers
    for each crossing. The indexed stack induction then proves the
    same memory safety statement under the same entry contracts. *)
Theorem run : JointAssembly.all_families (extra:=extra) ->
  Rows.handles (extra:=extra) ptr raw locate units relocate V providers start first Linked Services (JointFamilies.dyn arms) ->
  Joint.LocalRoot raw V providers start first -> FixedActivation.admission (at_file V start) (files start) first ->
  honest (at_file V start) (rt (files start)) -> locate (SelectReturn.caller_pc (call_machine first)) = None ->
  returns_outside (addr (files start)) first -> globals files V (call_memory first) ->
  PacketRoot.stack_space (at_file V start) (BufferedOrigin.lender first) ->
  PrivateHeap.registered extra (call_memory first) ->
  (forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))) ->
  safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros Families Dynamic Reserve Fixed Honest Outside Returns Globals Space Roots Keep.
  destruct (JointAssembly.assemble_by (extra:=extra) arms raw locate units relocate V providers library provide marks start first
    Linked Services Families Gates Dynamic) as [Select All].
  exact (RemoteJoint.safe (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared
    (proj1 Gates) Keep (StackWindow.physical_initial _ _ _ Fixed)
    (begin Reserve Fixed Honest Outside Returns Globals Space Roots Select) (every All)).
Qed.
End Image.

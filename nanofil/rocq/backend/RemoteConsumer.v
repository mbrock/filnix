(** A root call has no suspended caller. A later crossing must justify
    each explanation of the child, even when the selector chose another
    explanation for the same machine step. We prove both obligations
    for the bindings that the current image check admits. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require JointAssembly.
From Backend Require RemoteHistory SelectIndirectLink GenericMiss RemoteRows DirectEntry
  LinkedRows DirectGrants Indirect Ownership Eligible SelectImport Refusal.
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
(** At a cut the incoming tree is a leaf. Away from a cut it already
    proves the required run. Neither case needs a reverse translation. *)
Lemma cursor a b i D c how :
  (forall p x u k, request a i D how c p x u k -> request b i D how c p x u k) ->
  forall p u, cur a i D c how p u -> cur b i D c how p u.
Proof.
  intro Same. fix IH 3. intros p u Run.
  destruct Run as [p u (Reach & cut & rep & l & Restart & Path & Tree)|p u op suf args x At Stay Safe Next].
  - apply ProviderCursor.handoff. split; [exact Reach|]. exists cut,rep,l.
    split; [|split; [exact Path|]].
    + intros m q v Here Tail. destruct (cut q) eqn:Stop; [|exact Tail].
      refine (tree _ _ _ _ _ (request a i D how) (request b i D how) _ _ _ _ c cut rep
        Same _ _ _ _ (Restart m q v Here _)).
      rewrite Stop. inversion Tail; subst. now apply SelectRun.leaf.
    + exact (tree _ _ _ _ _ (request a i D how) (request b i D how) _ _ _ _ c cut rep
        Same _ _ _ _ Tree).
  - eapply ProviderCursor.local; [exact At|exact Stay|exact Safe|].
    intro h. destruct (Next h) as [(j & v & Step & More)|Stop]; [|now right].
    left. exists j,v. exact (conj Step (IH j v More)).
Qed.

Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let why := explains_extended_roots (extra:=extra) files locate units relocate V L start first.

(** A visit makes no claim about the child's return. For a body,
    the top frame identifies the instruction in the sending file.
    Only a generic instruction can have sent a converted packet. *)
Lemma classify log rest i p u j q D c how receive who d child bound x :
  nth_error (code (files i)) p = Some x ->
  why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j who d child bound ->
  who <> j \/ PointerBinding.valid child bound \/
    (x = SelectIndirectLink.generic_line /\ PacketRoot.adapter child = true /\
     exists ys, bound = BufferedOrigin.packet ys (call_arguments child) /\
       GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive).
Proof.
  intros At Child. destruct (Fin.eq_dec who j) as [->|Ne]; [right|now left].
  destruct (proj1 (RemoteHistory.history (extra:=extra) raw locate units relocate V providers start first _ _ _ _ _ _ _ Child) eq_refl)
    as [Ordinary|(k & r & t & z & B & b & prev & recv & tail & ys & xs & Frame & Bound & Event & Account & Kind)].
  - left. now intro.
  - destruct Kind as [[Fixed _]|[Adapter Args]].
    + left. intro Bad. congruence.
    + right. split; [|split; [exact Adapter|exists ys; split; [now rewrite Args|]]].
      * injection Frame as Eq Pos _ _ _ _ _. subst k r.
        destruct Event as (a & site & cfg & F & zs & words & fr & [Line _] & _).
        exact (f_equal (fun l => match l with Some y => y | None => x end) (eq_trans (eq_sym At) Line)).
      * inversion Child; subst; try discriminate; try assumption; try contradiction.
        all: match goal with H : getter_route _ _ _ _ _ _ |- _ => destruct H as [Ne _]; contradiction
          | H : Refusal.refused_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
            destruct H as (d' & a & s & cfg & F & (_ & _ & Away & _) & _); unfold foreign in Away;
            destruct (destination _ _ _ _ _ _) as [[k' r']|]; [|discriminate]; destruct (Fin.eq_dec j k'); congruence end.
Qed.

(** A packet offer can take any evidence parameter. We choose one
    that asks only for the receipt on a converted miss, so its
    continuation never needs an ordinary run on the raw arguments. *)
Definition portable frame prev j who d child bound t :=
  PointerBinding.valid child bound -> old frame prev j who d child bound t.

Lemma send (a b : @FunctionImage.suspended count -> BufferedOrigin.binding -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> machine -> Prop) i D how c p x u k :
  (forall log rest j q receive who d child bound t,
    nth_error (code (files i)) p = Some x ->
    why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j who d child bound ->
    b (Suspend i (S p) D c receive) how j who d child bound t ->
    a (Suspend i (S p) D c receive) how j who d child bound t) ->
  request a i D how c p x u k -> request b i D how c p x u k.
Proof.
  intros Convert [[Legacy|(j & q & Away & Room & Physical & Offer)]|Answer];
    [left; left; exact Legacy| |now right].
  left. right. exists j,q. split; [exact Away|]. split; [exact Room|]. split; [exact Physical|].
  intros log rest v Cross At Why Entry Prefix.
  destruct (Offer log rest v Cross At Why Entry Prefix) as (receive & who & d & child & bound & Child & Reply).
  exists receive,who,d,child,bound. split; [exact Child|]. intros t Paid Actual.
  exact (Reply t Paid (Convert _ _ _ _ _ _ _ _ _ _ At Child Actual)).
Qed.

Lemma unchanged i D how c p x u k : x <> SelectIndirectLink.generic_line ->
  request old i D how c p x u k -> request portable i D how c p x u k.
Proof.
  intro Other. apply send. intros log rest j q receive who d child bound t At Child Reply.
  destruct (classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ At Child) as [Visit|[Valid|[Line _]]].
  - intro Eq. contradiction.
  - exact (Reply Valid).
  - contradiction.
Qed.

Lemma indexed i D how c p x u k : request portable i D how c p x u k -> request new i D how c p x u k.
Proof.
  apply send. intros log rest j q receive who d child bound t At Child Reply Valid.
  exact (proj1 (RemoteCompatible.same (extra:=extra) raw locate relocate V providers _ _ _ _ _ _ _ _ Valid) Reply).
Qed.

Theorem standard rest i D c how p u : PointerBinding.valid c how -> entry i D c how ->
  JointInvariant.finish (extra:=extra) raw locate V providers first rest i D c how ->
  cur portable i D c how p u ->
  RemoteJoint.body (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared rest i D c how p u.
Proof.
  intros Valid Entry Finish Cur.
  refine (RemoteJoint.standard (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared
    rest i D c how p u (PacketDriver.returning (extra:=extra) raw V providers i D c) Entry _ _).
  - exact (proj2 (RemoteCompatible.finish (extra:=extra) raw locate relocate V providers first rest i D c how Valid) Finish).
  - exact (cursor portable new i D c how (indexed i D how c) p u Cur).
Qed.

(** We inspect the explanation being proved, even if the selector
    chose another explanation of this machine step. The old handler
    owes only fixed packets. A variadic packet uses its own checked
    body and the actual caller's receipt. *)
Definition fixed rest i p u j q v D c how :=
  forall d child bound receive,
    let stack := (Suspend i (S p) D c receive,how)::rest in
    GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
    child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
    PushPlan.body_point raw locate relocate V providers first stack j child bound q v /\
    entry j d child bound /\ JointInvariant.finish (extra:=extra) raw locate V providers first stack j d child bound /\
    cur portable j d child bound q v.

(** A crossing proof can establish the child's invariant directly.
    It need not expose the cursor that it used to start the body. *)
Definition fixed_child rest i p u j q v D c how := forall d child bound receive,
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  inv ((Suspend i (S p) D c receive,how)::rest) j j d child bound q v.

Theorem missed_by log rest i p u j q v D c how :
  why log rest i i D c how -> fixed_child rest i p u j q v D c how ->
  (forall d child bound receive,
    GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
    child_account files V L first extra j child bound -> PacketRoot.adapter child = true ->
    inv ((Suspend i (S p) D c receive,how)::rest) j j d child bound q v) ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof.
  intros Parent Fixed Converted d child bound receive Event Account.
  pose proof (missed_call (extra:=extra) files locate units relocate V L start first log rest i D c how p u j q d child bound receive Parent Event Account) as Child.
  pose proof Event as (a & s & cfg & F & ys & words & fr & [Line _] & _ & _ & Bound & _).
  destruct (classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Line Child) as [Ne|[Valid|(_ & Adapter & _)]]; [contradiction| |].
  - assert (On : BufferedOrigin.fixed_buffer child = true).
    { destruct (BufferedOrigin.fixed_buffer child) eqn:H; [reflexivity|specialize (Valid H); congruence]. }
    exact (Fixed d child bound receive Event Account On).
  - exact (Converted d child bound receive Event Account Adapter).
Qed.

(** The original handler checks the simple rows of the converted body. *)
Theorem missed library provide marks dyn local log rest i p u j q v D c how :
  (forall k, built (files k)) -> (forall k, view_laws files V k) ->
  forallb (fun k => DirectEntry.check V first k (program (files k))) (Ownership.enumerate count) = true ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first -> FixedActivation.admission (at_file V start) (files start) first ->
  LinkedRows.environments L ->
  Joint.checked_with raw units V providers locate relocate library provide marks dyn local = true ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> entry i D c how ->
  fixed rest i p u j q v D c how ->
  (forall d child bound receive,
    let md := program (files j) in let f := call_function child in
    GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
    child_account files V L first extra j child bound -> PacketRoot.adapter child = true ->
    Eligible.eligible md f = true /\ setjmp_func f = false /\
    SelectImport.variadic_link (active_world V j d) md (addr (files j)) (fn_name f) f /\ RemoteRows.simple md f = true) ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof.
  intros Good Laws Check Runtime Initial Envs Pass Grants Supply Cross Parent Entry Fixed Converted.
  refine (missed_by log rest i p u j q v D c how Parent _ _).
  { intros d child bound receive Event Account On.
    destruct (Fixed d child bound receive Event Account On) as (Point & Start & Finish & Cursor).
    left. split; [reflexivity|]. split; [exact Point|].
    assert (Valid : PointerBinding.valid child bound) by (intro Off; congruence).
    exact (standard _ _ _ _ _ _ _ Valid Start Finish Cursor). }
  intros d child bound receive Event Account Adapter.
  destruct (Converted d child bound receive Event Account Adapter) as (Test & Plain & Link & Simple).
  exact (proj1 (RemoteRows.missed (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared
    library provide marks dyn local log rest i p u j q v D c how d child bound receive Good Laws Check Runtime Initial Envs
    Pass Grants Supply Cross Parent Entry Event Account Test Plain Link Simple)).
Qed.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Hypothesis Gates : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first.

(** The old selector does not promise to use only the receipt. Its
    guard excludes a converted miss at this instruction. We need no
    restriction on the bindings saved farther down the stack. *)
Lemma guarded log rest i p u j q D c how receive who d child bound x t :
  nth_error (code (files i)) p = Some x ->
  why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j who d child bound ->
  (new (Suspend i (S p) D c receive) how j who d child bound t <->
   old (Suspend i (S p) D c receive) how j who d child bound t).
Proof.
  pose proof Gates as (_ & _ & _ & _ & _ & _ & _ & ([Pass _] & Local & _ & _ & Need) & _).
  intros At Child.
  destruct (classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ At Child) as [Visit|[Valid|(_ & Adapter & ys & Eq & Event)]].
  - split; intros _ Eq; contradiction.
  - exact (RemoteCompatible.same (extra:=extra) raw locate relocate V providers _ _ _ _ _ _ _ _ Valid).
  - pose proof (PointerBinding.no_miss (extra:=extra) raw units V providers locate relocate library provide marks ptr
      (JointFamilies.local arms) (JointFamilies.abort arms) Local Pass Need _ _ _ _ _ _ _ _ _ _ _ _ Event) as Fixed.
    unfold BufferedOrigin.fixed_buffer in Fixed. rewrite Adapter,andb_false_r in Fixed. discriminate.
Qed.

Lemma requests i D how c p x u k : request old i D how c p x u k <-> request new i D how c p x u k.
Proof.
  split; apply send; intros log rest j q receive who d child bound t At Child;
    apply (guarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t At Child).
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
    + exact (cursor old new i D c how (fun r x v k => proj1 (requests i D how c r x v k)) p u Cur).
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
  - exact (cursor new old i D c how (fun r x v k => proj2 (requests i D how c r x v k)) p u Cur).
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

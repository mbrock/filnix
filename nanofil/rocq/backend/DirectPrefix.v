(** A call can recurse or stop before it returns. We prove safety for
    every finite execution prefix by saving the proof that will resume
    the caller if the callee returns. This argument needs no bound on
    the number of calls. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews.
From Backend Require LinkedIR LinkedRows ImagePolicy SelectReturn ImagePoint ImageAdmission ImageEnter PacketRoot UniqueCheck.
From Backend Require DirectEntry DirectInventory DirectPolicy ReturnCut DirectMachine DirectHistory StackWindow DirectProvider DirectVisit.
Import ListNotations.
Local Open Scope string_scope.
Section Direct.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Variable scope : id -> bool.
Variable sites : world -> id -> function_call -> Prop.
Let admitted := ImageAdmission.entry_with files sites.
Let cur := DirectMachine.cursor files locate units relocate V L.
Let actual := DirectHistory.actual files V L.
Let W := active_world V.
Let pc c := SelectReturn.caller_pc (call_machine c).
Definition finish rest i D c := forall v, actual i D c v ->
  match locate (pc c) with
  | Some (j,q) => StackWindow.full first v -> ImagePoint.resumes rest j q v
  | None => rest = [] /\ pc c = pc first end.
Definition holds rest i caller D c p u := (caller = i /\ scope i = true /\
  (admitted (W i D) i c /\ DirectInventory.anchor (W i D) first c /\
   PacketRoot.stack_space (W i D) c /\ ((stack (call_machine c) <= stack (call_machine first))%Z /\ StackWindow.within first c) /\
   ImageEnter.called files locate units relocate V L start first i D c) /\
  ready (W i D) (program (files i)) c /\
  finish rest i D c /\ cur i D c p u) \/
  (caller <> i /\ ImagePoint.visiting files locate relocate V L rest i caller D c p u).
Let all := ImageHistory.covers files locate units V L start first holds.
Let live := DirectHistory.stack files locate units relocate V L start first holds.
Hypothesis Closed : closed_scope files locate units start scope.
Hypothesis Good : forall i, scope i = true -> built (files i).
Hypothesis Envs : LinkedRows.environments L.
Hypothesis Place : placed files locate units relocate.
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis RootSpace : PacketRoot.stack_space (at_file V start) first.
Hypothesis Maps : forall i, StackWindow.keeps first (rt (files i)).
Hypothesis Links : forall i D c, ImageEnter.called files locate units relocate V L start first i D c ->
  admitted (W i D) i c -> ready (W i D) (program (files i)) c ->
  PacketRoot.stack_space (W i D) c -> DirectPolicy.links files units V L i D c.
Hypothesis Table : forall i n b, table (files i) n = Some b ->
  exists sig x, fast_object (shared_world V) n = Some (sig,x) /\ symbol_name b = impl_symbol sig (name_text n).
Hypothesis InventoryOK : forall j, DirectEntry.check V first j (program (files j)) = true.
Hypothesis Dynamic : forall j D c, ImageEnter.called files locate units relocate V L start first j D c ->
  (stack (call_machine c) < stack (call_machine first))%Z ->
  DirectInventory.pending (W j D) (program (files j)) c /\ local_requirements (W j D) (program (files j)) c /\
  honest (W j D) (rt (files j)) /\ sites (W j D) j c.
Hypothesis Entry : admitted (at_file V start) start first.
Hypothesis Fixed : ready (at_file V start) (program (files start)) first.
Hypothesis Outside : locate (pc first) = None.
Hypothesis Select : forall i D c p, scope i = true -> admitted (W i D) i c ->
  ImageEnter.called files locate units relocate V L start first i D c -> ready (W i D) (program (files i)) c ->
  PacketRoot.stack_space (W i D) c -> label_pc (code (files i)) (call_label c) = Some p -> cur i D c p (call_machine c).

(** A library call runs inside the current file. Only a transfer to
    another file adds a caller to the image stack, so the prefix proof
    needs a destination only for those transfers. *)
Definition crossings := forall i D c, ImageEnter.called files locate units relocate V L start first i D c ->
  admitted (W i D) i c -> ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c ->
  DirectPolicy.routes files units V L i D c.
Section Transfers.
Hypothesis Routes : crossings.
Lemma suspend_by log i p u op suf args h j q v : all log i p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  DirectHistory.suspend files locate units relocate V L start first holds log i p u j q.
Proof.
  intros Cover At Step rest caller D c Parent.
  destruct (Cover _ _ _ _ Parent) as [(-> & Scope & Start & Ready & End & Cursor)|(_ & _ & state & Here & All)].
  2: { destruct (All _ _ Here) as (_ & _ & _ & _ & Run).
       destruct (Run _ _ _ _ _ _ At Step) as [(k & Eq & _)|[(k & r & Eq & _)|(n & why & _ & Eq & _)]]; discriminate. }
  destruct (DirectMachine.choose files locate units relocate V L i D c Linked _ _ _ _ _ _ _ _ _ Cursor At Step)
    as [(name & site & b & xs & m & F & thread & B & Form & Over & Ask & Push & _ & Resume)|(n & receive & Form & Visit & Resume)].
  2: { destruct Visit as (_ & _ & _ & Route & _ & _ & _ & _ & _ & _ & _ & Request).
       rewrite Form in At. split; [reflexivity|]. exists (Suspend i (S p) D c receive),i,D,c.
       split; [eapply FunctionImage.get; [exact Parent|exact Route|exact At|reflexivity|exact Request]|].
       do 4 (split; [reflexivity|]). intros t Return _ _ Replay. left.
       exact (conj eq_refl (conj Scope (conj Start (conj Ready (conj End (Resume t Return Replay)))))). }
  pose proof (Routes i D c (proj2 (proj2 (proj2 (proj2 Start)))) (proj1 Start) Ready (proj1 (proj2 (proj2 Start)))) as Resolve.
  pose proof (proj1 (Resolve _ _ _ _ _ _ _ _ _ _ _ _ Ask Over)) as Route.
  pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & _ & Enter & _).
  pose proof (eq_trans (proj1 Enter) Cont) as Pc.
  split; [reflexivity|]. eexists. exists j,B. eexists. split; [eapply FunctionImage.direct; eassumption|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros t _ Actual Map Replay. specialize (Actual eq_refl). left. split; [reflexivity|]. split; [exact Scope|]. split; [exact Start|]. split; [exact Ready|]. split; [exact End|].
  apply Resume; [|exact Replay]. unfold DirectPolicy.answer. split; [exact (proj2 (proj1 (proj2 (proj2 (proj2 Start)))) t Map)|]. rewrite (proj1 (proj2 Route)).
  unfold DirectHistory.actual in Actual. rewrite Pc in Actual. exact Actual.
Qed.
Lemma packet_result j B child v : ready (W j B) (program (files j)) child -> actual j B child v ->
  exists o last, PacketRoot.result (LinkedIR.E_link L) (W j B) (env (files j)) child (Returned (pc child)) v o last.
Proof.
  intros Ready (o & last & ls & Clean & _). exists o,last.
  unfold PacketRoot.result. rewrite (ImagePoint.fixed_not_adapter _ _ _ Ready).
  exact (SelectFileExit.forget_cleanup _ _ _ _ _ _ _ _ _ Clean).
Qed.

(** The argument registers alone may not tell us which IR call ran.
    We must show that the callee can start safely for every call that
    could have produced those registers and that stack. *)
Lemma every_by log i p u op suf args h j q v : all log i p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  reaches files locate relocate start first (into i p u j q :: log) j q v ->
  all (into i p u j q :: log) j q v.
Proof.
  intros Cover At Step Reach rest caller D c Why.
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  assert (Pushed : v = push_address u (address_of (addr (files i)) (S p))).
  { unfold step in Step. rewrite Away in Step. unfold enter_local in Step.
    destruct (_ && _)%bool; [now inversion Step|discriminate]. }
  unfold holds. inversion Why as [|log' tail src old origin pc0 t dst r site b xs m F thread D' name A B W0 K C Parent Over Ask Target|
    log' tail src old origin pc0 t dst r site b xs m F thread D' A B W0 K C R Parent Ask Target Label|
    log' tail src old origin pc0 t dst r site b xs m F thread D' rr A B W0 K C Parent Ask Route Packet Target|
    log' tail src old origin pc0 t dst r n receive line Parent Route Here Form Request|]; subst caller D c; subst.
  all: destruct (Cover _ _ _ _ Parent) as [(_ & Scope & Start & Ready & End & Cursor)|[Ne _]]; [|contradiction];
    destruct (DirectMachine.choose files locate units relocate V L i old origin Linked _ _ _ _ _ _ _ _ _ Cursor At Step)
      as [(symbol & s0 & b0 & xs0 & m0 & f0 & th0 & d0 & Eq & Over0 & Ask0 & Push & _ & Resume)|(key & answer & Eq & Visit & Continue)].
  - left. destruct Start as (Start & Anchor & ParentSpace & [Bound Within] & Called).
    assert (Reached : ImageEnter.called files locate units relocate V L start first j D' C).
    { do 3 eexists. split; [exact Reach|]. split; [exact (proj2 (proj2 Target))|exact Why]. }
    pose proof (proj1 (proj2 Closed i Scope) _ _ _ Over) as There.
    pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter0 & (_ & _ & Base & _ & Less & _) & _).
    fold C in Enter0,Less. assert (Smaller : (stack (call_machine C) < stack (call_machine first))%Z) by (exact (Z.lt_le_trans _ _ _ Less Bound)).
    pose proof (DirectEntry.inherit_space _ (W j D') _ _ _ Enter0 Base Less eq_refl eq_refl ParentSpace) as ChildSpace.
    destruct (Dynamic j _ _ Reached Smaller) as (Cold & Locals & Runtime & Sites).
    pose proof (Routes i old origin Called Start Ready ParentSpace) as Resolve.
    destruct (Resolve _ _ _ _ _ _ _ _ _ _ _ _ Ask Over) as [Route Found].
    destruct (DirectEntry.cross V first i j old origin A B site b xs m p u F thread D' name
      (InventoryOK j) (Good j There) Anchor Ask Found (Table i _ _ (proj1 Ask)) (proj1 (proj2 Push))
      Cold ltac:(destruct Locals; constructor; assumption)) as [Cross Anchor2].
    destruct (DirectPolicy.admit files locate units relocate V L i old Linked (Good i Scope) Place
      sites origin site b xs m p u F thread D' name j q Start Over Ask Route Cross Runtime Sites) as (_ & Unique & _ & Child & FixedChild & _ & Pc).
    pose proof (StackWindow.child first origin C _ _ F _ FixedChild (proj1 Anchor2) Enter0 Base Less Bound) as Slots.
    split; [reflexivity|]. split; [exact There|].
    split; [exact (conj Child (conj Anchor2 (conj ChildSpace (conj (conj (Z.lt_le_incl _ _ Smaller) Slots) Reached))))|].
    split; [exact FixedChild|]. split.
    + intros y Actual. destruct (packet_result _ _ _ _ FixedChild Actual) as (o & before & Result).
      unfold pc,C,K,A. rewrite Pc,(proj1 Unique). intro Map.
      pose proof (proj1 Route) as Link.
      destruct Cross as (_ & _ & _ & _ & _ & _ & _ & Nonvar & _).
      destruct Ask as (_ & _ & Name & Sig & Params & (tag & Code & _) & _ & _ & _ & Cont & _ & _ & Context & Enter & Source & Reg).
      destruct (ImageAdmission.accept files V L i old origin j site b xs m p u F thread D'
        Envs ParentSpace Nonvar Link Name Found Sig Params (ex_intro _ tag Code) Cont Context Enter Source Reg _ y o before (fun _ _ => Within y Map) Result)
        as [Address Delivery].
      eexists. exists tail. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now exists o].
    + apply Select; [exact There|exact Child| |exact FixedChild|exact ChildSpace|exact (proj2 (proj2 Target))].
      do 3 eexists. split; [exact Reach|]. split; [exact (proj2 (proj2 Target))|exact Why].
  - destruct Ask as (_ & _ & _ & _ & _ & _ & Line & _). unfold A in Line. rewrite At,Eq in Line. discriminate.
  - destruct Ask as [(_ & Line & _) _]. unfold A in Line. rewrite At,Eq in Line. discriminate.
  - destruct Ask as [(_ & Line & _) _]. unfold A in Line. rewrite At,Eq in Line. discriminate.
  - destruct Ask as (_ & _ & _ & _ & _ & _ & _ & Line & _). unfold A in Line. rewrite At,Eq in Line. discriminate.
  - destruct Ask as (_ & _ & _ & _ & _ & _ & _ & Line & _). unfold A in Line. rewrite At,Eq in Line. discriminate.
  - rewrite At,Eq in Here. injection Here as <-. destruct Ask0 as (_ & _ & _ & _ & _ & [sig [_ [-> _]]] & _). discriminate.
  - right. split; [exact (proj1 Route)|]. rewrite At,Eq in Here. injection Here as <-.
    destruct Visit as (Check & Kind & Hit & _ & Room & Align & Limit & Low & High & [mem History] & Getters & _).
    destruct (DirectMachine.audit files locate units relocate V L i old origin Linked (Good i Scope) Ready _ _ Cursor)
      as (_ & _ & ir & Path & _).
    eapply (DirectVisit.visit files locate relocate V L i old origin tail p u j q key mem n receive);
      [exact (Good i Scope)|exact (Good j (proj2 (proj2 Closed i Scope) _ _ _ Route))|exact (proj1 (proj1 Start))|exact Ready|
       exact Getters|exact Check|exact Kind|now rewrite At,Eq|
       exact Hit|exact (proj1 Cursor)|now exists ir|exact History|exact Room|exact Align|exact Limit|exact Low|exact High|
       injection Form as Same; unfold DirectProvider.sym_of; now rewrite Same|exact Request].
Qed.
Lemma matched rest i caller D c p u op suf args h j q v : StackWindow.full first v -> holds rest i caller D c p u ->
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
  exists frame tail, rest = frame :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v /\ (caller = i -> actual i D c v).
Proof.
  intros Map [(_ & _ & _ & _ & End & Cursor)|[Ne Visit]] At Step.
  2: { destruct (ImagePoint.observe files locate units relocate V L first rest i caller D c p u (or_intror Visit))
         as (_ & _ & _ & Back & _).
       destruct (Back _ _ _ _ _ _ _ At Step) as (fr & tail & Eq & Owner & Addr & Accept).
       exists fr,tail. repeat split; auto; contradiction. }
  destruct (DirectMachine.exiting files locate units relocate V L i D c Linked _ _ _ _ _ _ _ _ Cursor At Step) as (Hit & Result).
  specialize (End v Result). unfold pc in End. rewrite Hit in End. specialize (End Map). destruct End as (fr & tail & Eq & Owner & Addr & Accept).
  exists fr,tail. auto.
Qed.
(** Each step keeps the root stack mapped. When a callee returns, we
    use that fact at the return state to recover the caller's slots. *)
Theorem prefixes_by log i p u : reaches files locate relocate start first log i p u -> live log i p u /\ StackWindow.full first u.
Proof.
  intro Run. induction Run as [p Label|log i p u name Run IH Label|log i p u op suf args h j q change v Run IH At Step].
  - split; [|exact (StackWindow.initial _ _ _ Fixed)]. constructor.
    + do 4 eexists. apply initial.
    + intros rest caller D c Why. inversion Why; subst rest caller D c. left.
      split; [reflexivity|]. split; [exact (proj1 Closed)|]. split; [|split; [exact Fixed|]; split].
      * split; [exact Entry|]. split; [split; [reflexivity|intros; now split]|].
        split; [exact RootSpace|]. split; [split; [apply Z.le_refl|exact (StackWindow.inside _ _ _ _ Fixed eq_refl (Z.le_refl _))]|].
        exists [],[],p. split; [now apply begin_at|]. split; [exact Label|apply initial].
      * intros t _. rewrite Outside. now split.
      * apply Select; [exact (proj1 Closed)|exact Entry| |exact Fixed|exact RootSpace|exact Label].
        exists [],[],p. split; [now apply begin_at|]. split; [exact Label|apply initial].
    + intros later j q v Same All Return. destruct (All _ _ _ _ (initial _ _ _ _ _ _ _)) as (frame & tail & Eq & _). discriminate.
  - destruct IH as [IH M]. split; [|exact M]. assert (Replay : ImageHistory.replay files locate relocate i p u i (S p) u).
    { intros s a history n Reach Depth. exists history. split; [eapply skip; eassumption|exact Depth]. }
    eapply DirectHistory.advance; [exact IH|exact Replay|]. inversion IH as [???? _ Cover _]; subst.
    intros rest caller D c Why. destruct (Cover _ _ _ _ Why) as [(Eq & Scope & Start & Ready & End & Cursor)|[Ne [IR [state [Here All]]]]].
    2: { right. split; [exact Ne|]. split; [exact IR|]. exists state. split; [|exact All].
         destruct (All _ _ Here) as (_ & _ & _ & [(a & b & d & At)|(n & At & Next)] & _); congruence. }
    left.
    exact (conj Eq (conj Scope (conj Start (conj Ready (conj End (DirectMachine.label files locate units relocate V L i D c p u name Cursor Label)))))).
  - destruct IH as [IH M]. pose proof IH as Before. inversion IH as [???? Seen Cover Resume]; subst.
    assert (Map : StackWindow.full first v).
    { destruct Seen as (r & d & e & f & Why). destruct (Cover _ _ _ _ Why) as [(_ & Scope & _ & R & _ & C)|(_ & _ & state & Here & All)].
      2: { exact (StackWindow.next_full files locate relocate first i p h _ u j q change v (Maps i)
             (proj1 (All _ _ Here) _ _ _ At) Step M). }
      exact (StackWindow.next_full files locate relocate first i p h _ u j q change v (Maps i)
        (proj1 (DirectMachine.audit files locate units relocate V L i e f Linked (Good i Scope) R _ _ C) _ _ _ At) Step M). }
    split; [|exact Map].
    destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ Step) as [[Eq Evt]|[Evt|Evt]]; subst change.
    1: subst j.
    + assert (Replay : ImageHistory.replay files locate relocate i p u i q v).
      { intros s a history n Reach Depth. exists history. split; [|exact Depth].
        exact (execute files locate relocate s a history i p u op suf args h i q None v Reach At Step). }
      eapply DirectHistory.advance; [exact Before|exact Replay|]. intros rest caller D c Why.
      destruct (Cover _ _ _ _ Why) as [(Eq & Scope & Start & Ready & End & Cursor)|[Ne [IR [state [Here All]]]]].
      2: { right. split; [exact Ne|]. split; [exact IR|]. exists state. split; [|exact All].
           destruct (All _ _ Here) as (_ & _ & _ & _ & Next).
           destruct (Next _ _ _ _ _ _ At Step) as [(k & Eq & Stay)|[(k & r & Eq & _)|(n & why & _ & Eq & _)]]; congruence. }
      left.
      exact (conj Eq (conj Scope (conj Start (conj Ready (conj End (DirectMachine.move files locate units relocate V L i D c Linked _ _ _ _ _ _ _ _ Cursor At Step)))))).
    + eapply DirectHistory.enter; [exact Before|exact At|exact Step| |].
      * exact (suspend_by _ _ _ _ _ _ _ _ _ _ _ Cover At Step).
      * exact (every_by _ _ _ _ _ _ _ _ _ _ _ Cover At Step
          (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) v Run At Step)).
    + apply Resume; [unfold ImageHistory.same; intros; reflexivity| |].
      * intros rest caller D c Why. destruct (matched _ _ _ _ _ _ _ _ _ _ _ _ _ _ Map (Cover _ _ _ _ Why) At Step) as (fr & tail & Eq & Owner & Addr & Accept & Actual). exists fr,tail. exact (conj Eq (conj Owner (conj Addr (conj Accept (conj Actual Map))))).
      * intros s a history n Reach Depth. exists (back i j q v :: history). split.
        -- exact (execute files locate relocate s a history i p u op suf args h j q (Some (back i j q v)) v Reach At Step).
        -- now apply shallower.
Qed.
Theorem safe_by : safe_execution files locate units relocate V L start first.
Proof.
  intros log i p u Run A. pose proof (prefixes_by _ _ _ _ Run) as [Stack M].
  inversion Stack as [???? Seen Cover _]; subst. pose proof Seen as (r & a & d & f & Why).
  assert (Facts : recognised (code A) p /\ progress files locate relocate i p u).
  { destruct (Cover _ _ _ _ Why) as [(_ & InScope & _ & Ready & _ & Current)|(_ & _ & state & Here & All)].
    - destruct (DirectMachine.audit files locate units relocate V L i d f Linked (Good i InScope) Ready _ _ Current) as (Rec & Prog & _). auto.
    - destruct (All _ _ Here) as (Rec & Prog & _). auto. }
  destruct Facts as [Rec Prog].
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Seen|]. intros rest caller D c Account.
  pose proof (Cover _ _ _ _ Account) as Point. destruct Point as [(-> & Scope & Start & Fixed0 & End & Cursor)|[_ Visit]].
  2: { exact (proj2 (proj2 (ImagePoint.observe files locate units relocate V L first rest i caller D c p u (or_intror Visit)))). }
  split; [|split].
  - intros op suf args h x v At Step.
    destruct (DirectMachine.exiting files locate units relocate V L i D c Linked _ _ _ _ _ _ _ _ Cursor At Step) as (-> & Miss & Result).
    specialize (End v Result). unfold pc in End. now rewrite Miss in End.
  - intros op suf args h j q v At Step.
    pose proof (StackWindow.next_full files locate relocate first i p h _ u j q _ v (Maps i) (Rec _ _ _ At) Step M) as Map.
    destruct (matched _ _ _ _ _ _ _ _ _ _ _ _ _ _ Map (Cover _ _ _ _ Account) At Step) as (fr & tail & Eq & Owner & Addr & Accept & _).
    exists fr,tail. auto.
  - destruct (DirectMachine.audit files locate units relocate V L i D c Linked (Good i Scope) Fixed0 _ _ Cursor)
      as (_ & _ & ir & (fr & fuel & Frame & Path) & Permits).
    exists ir. split; [|exact Permits]. exists fr,fuel. split; [exact Frame|].
    exact Path.
Qed.
End Transfers.
Lemma direct_crossings : crossings.
Proof. intros i D c C A R S. exact (proj2 (proj2 (Links i D c C A R S))). Qed.
Lemma suspend log i p u op suf args h j q v : all log i p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  DirectHistory.suspend files locate units relocate V L start first holds log i p u j q.
Proof. exact (suspend_by direct_crossings log i p u op suf args h j q v). Qed.
Lemma every log i p u op suf args h j q v : all log i p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  reaches files locate relocate start first (into i p u j q :: log) j q v ->
  all (into i p u j q :: log) j q v.
Proof. exact (every_by direct_crossings log i p u op suf args h j q v). Qed.
Theorem prefixes log i p u : reaches files locate relocate start first log i p u -> live log i p u.
Proof. intro Run. exact (proj1 (prefixes_by direct_crossings log i p u Run)). Qed.
Theorem safe : safe_execution files locate units relocate V L start first.
Proof. exact (safe_by direct_crossings). Qed.
End Direct.

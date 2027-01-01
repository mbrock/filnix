(** A program that calls functions by name can use the safety rules
    for programs that also call through pointers. We show that the
    extra rules cannot change which calls explain a given execution. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Syntax.
From Backend Require Import Gimso SelectTerms SelectRuntime SelectImport SelectCrossEdge
  FunctionImage ImageExtended.
From Backend Require GenericMiss BufferEntry BufferedOrigin BufferedEvent LinkedIR ImageViews PacketRoot.
From Backend Require DirectNarrow DirectManifest Ownership NativeEntry ImageEnter EntryCarry BufferedGetter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Accounts.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Local Abbreviation old := (FunctionImage.explains files locate units V L start first).
Local Abbreviation extended := (explains_extended files locate units relocate V L start first).

(** A callee needs space for its local variables and access to imported
    data. The old rules allow any memory at a call, so we must meet
    both requirements in every such memory. *)
Hypothesis Room : forall ge n j b xs m u k, L ge n = Some (env (files j),callee b) ->
  entry_account files V L first j (invoke b xs m u k) BufferedOrigin.ordinary.

Local Lemma lift log rest i caller D c : old log rest i caller D c ->
  extended log (ordinary_stack rest) i caller D c BufferedOrigin.ordinary.
Proof.
  induction 1; cbn [ordinary_stack map] in *; try solve [econstructor; eassumption].
  - eapply override_call; [eassumption|eassumption|eassumption|eassumption|eapply Room; exact (proj1 H2)].
  - eapply thunk_call; [eassumption|eassumption|eassumption|eassumption|eapply Room; exact (proj1 H1)].
  - eapply generic_call; [eassumption|eassumption|eassumption|eassumption|eassumption|eapply Room; exact (proj1 H3)].
Qed.

Let called := ImageEnter.called files locate units relocate V L start first.
Let called_at := NativeEntry.called_at files locate units relocate V L start first.

(** The machine runs the same code. We record that each caller passed
    its arguments without converting them. *)
Lemma forward i D c : called i D c -> called_at i D c BufferedOrigin.ordinary.
Proof.
  intros (log & rest & p & Run & Label & Why).
  exists log,(ordinary_stack rest),p. split; [exact Run|]. split; [exact Label|]. now apply lift.
Qed.

(** Any replacement for the memory premise must still justify the
    resources of every entry that the old rules admit. *)
Lemma forward_needs : ready (ImageViews.at_file V start) (program (files start)) first -> globals files V (call_memory first) ->
  (forall i D c, called i D c -> called_at i D c BufferedOrigin.ordinary) ->
  forall i D c, called i D c -> entry_facts files V i c.
Proof.
  intros Ready Init Lift i D c Old. destruct (Lift i D c Old) as (log & rest & p & _ & _ & Why).
  exact (EntryCarry.facts files V locate units relocate L start first log rest i i D c _ (FixedActivation.fast_admission _ _ _ Ready) Init Why).
Qed.

(** A getter borrows the caller's frame. To identify the entry label
    of that frame, we keep the execution just before each crossing. *)
Local Fixpoint prefixes (log : list (@event count)) : Prop := match log with
  | [] => True
  | e :: tail => (exists p u, reaches files locate relocate start first tail
      (match e with into i _ _ _ _ | FunctionImage.back i _ _ _ => i end) p u) /\ prefixes tail
  end.
Local Lemma prefix_runs log i p u : reaches files locate relocate start first log i p u -> prefixes log.
Proof.
  induction 1; [exact I|assumption|].
  destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ H1) as [[_ ->]|[-> | ->]];
    [assumption|split; [do 2 eexists; eassumption|assumption]|split; [do 2 eexists; eassumption|assumption]].
Qed.

(** An old explanation rules out every new kind of call in the log,
    including calls that have already returned. In particular, all
    suspended callers and the active function keep ordinary bindings. *)
Lemma back log stack j who d child how : built_at_calls files locate units relocate V L start first -> agrees first -> extended log stack j who d child how ->
  forall rest i caller D c, prefixes log -> old log rest i caller D c ->
    how = BufferedOrigin.ordinary /\ exists r, stack = ordinary_stack r /\ old log r j who d child.
Proof.
  intros Good Root X. induction X; intros r0 i0 j0 d0 c0 Runs Past.
  1: split; [reflexivity|exists []; split; [reflexivity|constructor]].
  all: try contradiction.
  all: assert (Suffix : exists r i j d c, old log r i j d c) by
    (inversion Past; subst; do 5 eexists; eassumption).
  all: destruct Runs as [(pc & state & Run) Earlier].
  all: destruct Suffix as (rh & ih & jh & dh & ch & Hist);
    destruct (IHX _ _ _ _ _ Earlier Hist) as [-> (r1 & Eq & Prev)].
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply direct; eassumption]. reflexivity.
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply FunctionImage.push; eassumption]. reflexivity.
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply generic_push; eassumption]. reflexivity.
  - subst rest. split; [reflexivity|]. eexists. split; [|eapply FunctionImage.get; eassumption]. reflexivity.
  - destruct r1 as [|f r]; [discriminate|]. injection Eq as -> -> ->.
    split; [reflexivity|]. exists r. split; [reflexivity|]. eapply FunctionImage.pop; eassumption.
  - exfalso. eapply fast_separate; [exact H|exact Past].
  - exfalso. destruct H as (raw & s & cfg & F & ys & words & fr & Packet & _). eapply GenericMiss.excludes; [exact Packet|exact Past].
  - exfalso. destruct H as (d & raw & s & cfg & F & Packet & _). eapply GenericMiss.excludes; [exact Packet|exact Past].
  - exfalso. eapply BufferedEvent.excludes; [exact H|exact Prev|exact Past].
  - subst rest.
    pose proof (proj1 (history_agreement files locate units relocate V L start first Good Root _ _ _ _ Run _ _ _ _ Prev)) as Agree.
    assert (Plain : BufferedOrigin.fixed_buffer origin = false).
    { unfold BufferedOrigin.fixed_buffer,agrees in *. rewrite Agree. now destruct (PacketRoot.adapter origin). }
    split; [reflexivity|]. eexists. split.
    2: eapply FunctionImage.get; [exact Prev|exact H|exact H0|reflexivity|exact (BufferedGetter.ordinary _ _ _ _ _ _ _ _ Plain H1)].
    reflexivity.
Qed.

(** A call through a pointer can also pass its arguments unchanged.
    We use the original safety proof to rule out such calls along the
    path that the machine took. *)
Lemma backward : built_at_calls files locate units relocate V L start first -> agrees first -> safe_execution files locate units relocate V L start first ->
  forall i D c how, called_at i D c how -> how = BufferedOrigin.ordinary /\ called i D c.
Proof.
  intros Good Root Safe i D c how (log & rest & p & Run & Label & Why).
  destruct (Safe log i p _ Run) as (_ & _ & (r & caller & d & o & One) & _).
  destruct (back _ _ _ _ _ _ _ Good Root Why _ _ _ _ _ (prefix_runs _ _ _ _ Run) One) as [-> (r1 & _ & Old)]. split; [reflexivity|]. now exists log,r1,p.
Qed.

Local Theorem conservative log rest i caller D c : built_at_calls files locate units relocate V L start first -> agrees first -> prefixes log -> old log rest i caller D c ->
  forall stack j who d child how, extended log stack j who d child how <->
    how = BufferedOrigin.ordinary /\ exists r, stack = ordinary_stack r /\ old log r j who d child.
Proof.
  intros Good Root Runs H stack j who d child how. split.
  - intro X. exact (back _ _ _ _ _ _ _ Good Root X _ _ _ _ _ Runs H).
  - intros [-> [r [-> X]]]. now apply lift.
Qed.

(** This proof reuses an existing account of every reachable log.
    An image that actually takes one of the new calls needs its own
    proof that the extended rules explain that call. *)
Local Theorem upgrade_reachable : built_at_calls files locate units relocate V L start first -> agrees first ->
  safe_execution files locate units relocate V L start first -> safe_extended files locate units relocate V L start first.
Proof.
  intros Good Root Safe log i p u R. destruct (Safe log i p u R) as (K & P & (r & j & D & c & One) & All).
  split; [exact K|]. split; [exact P|]. split.
  - do 5 eexists. eapply lift. exact One.
  - intros stack caller d child how X.
    destruct (proj1 (conservative _ _ _ _ _ _ Good Root (prefix_runs _ _ _ _ R) One _ _ _ _ _ _) X) as [-> [rest [-> Old]]].
    destruct (All _ _ _ _ Old) as (End & Back & ir & Reach & Own).
    split; [intros; destruct (End _ _ _ _ _ _ ltac:(eassumption) ltac:(eassumption)) as [-> Eq]; now split|].
    split.
    + intros op suf args h dst q v At Step. destruct (Back _ _ _ _ _ _ _ At Step) as (frame & tail & -> & Rest).
      exists frame,BufferedOrigin.ordinary,(ordinary_stack tail). now split.
    + exists ir. split; [exact Reach|].
      pose proof (proj1 (history_agreement files locate units relocate V L start first Good Root _ _ _ _ R _ _ _ _ Old)) as Agree.
      unfold agrees in Agree. unfold owns,BufferEntry.owned,PacketRoot.image_owned in Own |- *. now rewrite Agree.
Qed.

Local Theorem upgrade : (forall i, built (files i)) -> agrees first ->
  safe_execution files locate units relocate V L start first -> safe_extended files locate units relocate V L start first.
Proof. intro Good. apply upgrade_reachable. intros log i p u rest D c R X. apply Good. Qed.
End Accounts.

(** The current checker excludes both local allocations and copies of
    unpinned imports. Neither condition therefore requires a new promise
    from the loader when we reuse a safety proof for a checked image. *)
Section Narrow.
Context {count : nat}.
Variable raw : Fin.t count -> file.
Variable V : @ImageViews.views count.
Variable providers : list (Term.name * Fin.t count).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Hypothesis Good : forall i, built (files i).
Hypothesis Ok : DirectNarrow.checked raw V providers = true.
Let Check j : DirectNarrow.check (ImageViews.at_file V j) (program (files j)) = true :=
  proj1 (forallb_forall _ _) Ok j (Ownership.full _ j).

Lemma laws j : view_laws files V j.
Proof. split; intros (g & Member & Locals); exfalso; exact (Locals (DirectNarrow.no_locals _ _ _ (Check j) Member)). Qed.

Lemma no_cold m : globals files V m.
Proof.
    intros i name g flag w ((f & block & d & F & B & I) & _ & Direct & Alias & Data & Free & Calls) No Row.
    assert (P : DirectNarrow.check w (program (files i)) = true) by exact (Check i).
    pose proof (proj1 (forallb_forall _ _) P _ F) as H. cbn [DirectNarrow.test] in H. apply Bool.andb_true_iff in H as [_ H].
    pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) H _ B) _ I) as Pin.
    cbn [DirectNarrow.pinned] in Pin. rewrite Direct,Alias,Data,No,Free,Calls in Pin. discriminate.
Qed.

Lemma entries first ge n j b xs m u k : L ge n = Some (env (files j),callee b) ->
  entry_account files V L first j (invoke b xs m u k) BufferedOrigin.ordinary.
Proof.
  rewrite (flat_specialization files V L first (fun i f => DirectNarrow.no_locals _ _ f (Check i))).
  intro Found. split; [|apply no_cold]. apply room_of_requirements with (D:=empty_frame). apply flat_locals.
  - exact (DirectNarrow.no_locals _ _ _ (Check j) (DirectNarrow.linked raw V providers Good ge n j b Found)).
  - intros g Member. exact (DirectNarrow.no_locals _ _ _ (Check j) Member).
Qed.

Lemma forward_narrow locate units relocate start first i D c :
  ImageEnter.called files locate units relocate V L start first i D c ->
  NativeEntry.called_at files locate units relocate V L start first i D c BufferedOrigin.ordinary.
Proof. apply forward. exact (entries first). Qed.
End Narrow.

Theorem upgrade_flat {count} (raw : Fin.t count -> file) locate units relocate V providers start first :
  let files := DirectManifest.image raw V providers in let L := DirectManifest.lookup raw V providers in
  (forall i, built (files i)) -> DirectNarrow.checked raw V providers = true ->
  agrees first -> safe_execution files locate units relocate V L start first -> safe_extended files locate units relocate V L start first.
Proof.
  intros files L Good Ok Agree. apply upgrade; [exact (entries raw V providers Good Ok first)|exact Good|exact Agree].
Qed.

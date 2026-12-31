(** A checked direct image already has an explanation for every
    machine history. We reuse those explanations and show that the
    extra call rules cannot give a different account of the same log. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Syntax.
From Backend Require Import Gimso SelectTerms SelectRuntime SelectImport SelectCrossEdge
  FunctionImage ImageExtended.
From Backend Require GenericMiss BufferEntry BufferedOrigin BufferedEvent LinkedIR ImageViews PacketRoot.
From Backend Require DirectNarrow DirectManifest Ownership.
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

(** The original rules do not constrain the memory at a call. To reuse
    an explanation we need the entry facts for every memory that those
    rules allow. [upgrade_flat] derives them from the file checks. *)
Hypothesis Room : forall ge n j b xs m u k, L ge n = Some (env (files j),callee b) ->
  entry_facts files V j (invoke b xs m u k).

Local Lemma lift log rest i caller D c : old log rest i caller D c ->
  extended log (ordinary_stack rest) i caller D c BufferedOrigin.ordinary.
Proof.
  induction 1; cbn [ordinary_stack map] in *; try solve [econstructor; eassumption].
  - eapply override_call; [eassumption|eassumption|eassumption|eassumption|eapply Room; exact (proj1 H2)].
  - eapply thunk_call; [eassumption|eassumption|eassumption|eassumption|eapply Room; exact (proj1 H1)].
  - eapply generic_call; [eassumption|eassumption|eassumption|eassumption|eassumption|eapply Room; exact (proj1 H3)].
Qed.

(** An old explanation rules out every new kind of call in the log,
    including calls that have already returned. In particular, all
    suspended callers and the active function keep ordinary bindings. *)
Local Theorem conservative log rest i caller D c : old log rest i caller D c ->
  forall stack j who d child how, extended log stack j who d child how <->
    how = BufferedOrigin.ordinary /\ exists r, stack = ordinary_stack r /\ old log r j who d child.
Proof.
  intros H stack j who d child how. split.
  2: intros [-> [r [-> X]]]; now apply lift.
  intro X. revert rest i caller D c H. induction X; intros r0 i0 j0 d0 c0 Past.
  1: split; [reflexivity|exists []; split; [reflexivity|constructor]].
  all: assert (Suffix : exists r i j d c, old log r i j d c) by
    (inversion Past; subst; do 5 eexists; eassumption).
  all: destruct Suffix as (rh & ih & jh & dh & ch & Hist);
    destruct (IHX _ _ _ _ _ Hist) as [-> (r1 & Eq & Prev)].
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
    destruct (proj1 (conservative _ _ _ _ _ _ One _ _ _ _ _ _) X) as [-> [rest [-> Old]]].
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
Theorem upgrade_flat {count} (raw : Fin.t count -> file) locate units relocate V providers start first :
  let files := DirectManifest.image raw V providers in let L := DirectManifest.lookup raw V providers in
  (forall i, built (files i)) -> DirectNarrow.checked raw V providers = true ->
  agrees first -> safe_execution files locate units relocate V L start first -> safe_extended files locate units relocate V L start first.
Proof.
  intros files L Good Ok Agree. apply upgrade; [|exact Good|exact Agree]. intros ge n j b xs m u k Found.
  pose proof (proj1 (forallb_forall _ _) Ok j (Ownership.full _ j)) as Check.
  split.
  - apply room_of_requirements with (D:=empty_frame). apply flat_locals; [exact (DirectNarrow.no_locals _ _ _ Check (DirectNarrow.linked raw V providers Good ge n j b Found))|].
    intros g Member. exact (DirectNarrow.no_locals _ _ _ Check Member).
  - intros i name g flag w ((f & block & d & F & B & I) & _ & Direct & Alias & Data & Free & Calls) No Row.
    assert (P : DirectNarrow.check w (program (files i)) = true) by exact (proj1 (forallb_forall _ _) Ok i (Ownership.full _ i)).
    pose proof (proj1 (forallb_forall _ _) P _ F) as H. cbn [DirectNarrow.test] in H. apply Bool.andb_true_iff in H as [_ H].
    pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) H _ B) _ I) as Pin.
    cbn [DirectNarrow.pinned] in Pin. rewrite Direct,Alias,Data,No,Free,Calls in Pin. discriminate.
Qed.

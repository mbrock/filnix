(** A call that skips the local [[thunk]] still needs a record of
    the caller's live objects. We use the same record whether the
    caller entered through an adapter or directly. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine Steps.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts Located.
From Backend Require DirectManifest NextChoice Push BufferedOrigin BufferedEvent UniqueCheck NativeEntry
  SelectReturn Joint LibraryOffer JointInvariant JointFamilies JointPolicy PacketDriver BufferEntry SelectLibrary
  DirectGrants LocalRoot LiveReturn SelectBank SelectLocalSpace.
From Backend Require PacketStep PacketStatic MarkRoute SelectIndirectLink SelectCrossProtect SelectFramedSafety PacketRoot LinkedIR.
From Backend Require CallerCut SendCut LocalExclude PushPlan.
From Backend Require DirectChild PacketNamed JointReceipt.
From Backend Require ChosenCall LinkedExact.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Gates : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide mark start first.
Hypothesis Return : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.

Section BeforeCursor.
Hypothesis Early : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide mark start first.

(** A converted caller can show directly that it has no waiting objects.
    An ordinary caller may instead use the static predecessor check. *)
Definition clear i l := forall j, body_edge files L i j -> needs files L j ->
  LiveReturn.waiting l = [] \/ (forall f, In (IFunc f) (program (files i)) -> local_objects f = []).
Lemma named_clear_with {loader}
    (Named : SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide mark start first)
    i l : clear i l.
Proof.
  intros j Edge Need. right.
  destruct Named as (Built & _ & _ & _ & _ & Scan & _ & Pass & Routed & _).
  exact (MarkRoute.predecessor raw locate units relocate V providers library provide mark
    (JointFamilies.dyn arms) (JointFamilies.local arms) Routed (proj1 Pass) Scan Built i j Edge Need).
Qed.
Definition named_clear := named_clear_with Early.

(** We pass the free space to the provider at the checked continuation.
    When the provider returns, its receipt lets us restore the caller. *)
Variable evidence : @SendCut.evidence count.
Theorem chosen {loader} (keep : bool) E (Erase : LinkedIR.includes E (LinkedIR.E_link_roots extra L))
    (Ordinary : SendCut.ordinary_by raw V providers E evidence)
    (Report : JointReceipt.report_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first E)
    (Image : SendCut.image_with (extra:=extra) (loader:=loader) raw V providers locate units relocate start first) :
  forall i D c how j q l site b xs p u F thread d name,
  let A := files i in let w := active_world V i D in
  let B := files j in let m := lc_mem l in let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  clear i l -> JointFamilies.DirectRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  ChosenCall.sent extra keep raw V providers i how c site xs m ->
  BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name ->
  (find_fn (env A) (site_name site) = None /\ external_target (env A) (site_name site) = true /\ is_free_name (site_name site) = false) ->
  find_fn (env B) (site_name site) = Some (Semantics.Defined (callee b)) ->
  overrides files units i name j q -> direct_route L A B site b q -> pushable files i p u ->
  ChosenCall.offer_with (extra:=extra) (loader:=loader) keep raw locate units relocate V providers start first evidence i D j q how c p (ins0 "call" [sym name]) u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      SelectFramedSafety.delivered_open_with E F (rebind w d) (env B) child k t o z /\
      Joint.receipt_by raw V providers E i D l site xs o z).
Proof.
  intros i D c how j q l site b xs p u F thread d name A w B m k child Flat Direct Cut Sent Ask External Find Over Route Room
    log rest v Cross Line Why Entry Prefix.
  pose proof Image as (Built & Place & Envs & Targets & Laws & Runtime & _).
  pose proof Ask as (_ & [Member _] & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & [(_ & _ & Base & _ & Less & _) _] & _).
  destruct (SendCut.live_with (extra:=extra) raw V providers i locate units relocate start first D c _ l site xs Image Entry Cut External)
    as (Globals & Clear & Saved).
  assert (Account : child_account files V L first extra j child BufferedOrigin.ordinary).
  { apply child_facts. split; [|destruct Saved; assumption].
    pose proof Entry as (_ & Parent & _ & _ & _ & _ & Frame & _).
    apply LocalRoot.entry.
    - pose proof (find_fn_in _ _ _ Find) as InB.
      change (In (IFunc (callee b)) (ge_module (env (files j)))) in InB.
      unfold files,owner in InB. rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j)))))) in InB. exact InB.
    - destruct Enter as (_ & Low & Align & _ & _ & Lim & TLS & _). rewrite Base in Lim,TLS.
      exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align).
    - exact Globals.
    - intro Need. assert (Edge : body_edge files L i j).
      { destruct Member as (g & blk & dst & args & M & InB & Call). exists g,blk,(site_name site),(callee b).
        split; [exact M|]. split; [exact InB|]. split; [exists dst,args; now left|exact (proj1 Route)]. }
      pose proof (later files L i j Edge Need) as Here.
      destruct Saved as [Bank _ Sources _]. destruct (Sources Here) as (_ & _ & Ids & (_ & Aux & Args) & _).
      split; [|exact (conj (conj (Ids j) (conj Aux Args)) Ids)].
      assert (Empty : LiveReturn.waiting l = []) by (destruct (Flat j Edge Need); auto).
      change (SelectBank.spare (shared_world V) c (LiveReturn.waiting l) m) in Bank. rewrite Empty in Bank.
      destruct (PacketNamed.reserve_from raw V providers Laws j Need) as [High Stable].
      pose proof (proj1 (proj2 Parent Here)) as Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) (call_memory c) (bound files first)) in Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) m (bound files first)).
      specialize (Bank High Stable _ _ (Z.le_refl _) (LocalRoot.positive files first)).
      destruct (local_space (shared_world V)) as [lo hi]. cbn [fst snd] in Bank.
      destruct (Bank Before) as (Pos & Mod & End & Fit & Free).
      split; [exact Pos|]. split; [exact Mod|]. split; [exact End|]. split; [exact Fit|].
      intros x Range a obj At Life. destruct (Free x Range a obj At Life) as [[]|Ok]. exact Ok. }
  assert (Event : direct_ask w A c site b xs m p u F thread d name \/
    (BufferedOrigin.buffered c = true /\ BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name)).
  { destruct (BufferedOrigin.buffered c) eqn:Buf; [now right|]. left.
    pose proof (LocalExclude.ordinary _ _ _ _ (proj1 (proj1 (proj2 (proj2 Entry)))) Buf) as Eq. subst how.
    unfold BufferedOrigin.direct_ask in Ask. cbn zeta in Ask. rewrite BufferedOrigin.fast_fixed in Ask by exact Buf. exact Ask. }
  set (frame := Suspend i (S p) D c (receives_roots L extra A B w d F child k site xs m)).
  assert (Next : explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first (into i p u j q::log)
    ((frame,how)::rest) j j d child BufferedOrigin.ordinary).
  { destruct Event as [Ord|[Buf Send]].
    - eapply ImageExtended.override_call; eassumption.
    - eapply ImageExtended.buffered_call; [exact Why| |exact Account]. eapply BufferedEvent.public; eassumption. }
  assert (Called : NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child BufferedOrigin.ordinary).
  { exists (into i p u j q::log),((frame,how)::rest),q. split; [|exact (conj (proj2 (proj2 Route)) Next)].
    destruct Cross as (Run & _ & _ & op & suf & args & h & At & Step).
    pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
    assert (Machine : v = call_machine child).
    { unfold FunctionImage.step in Step. fold owner files in Step. rewrite Away in Step. unfold enter_local in Step.
      destruct (_ && _)%bool; [now inversion Step|discriminate]. }
    rewrite <- Machine. exact (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) v Run At Step). }
  destruct (Direct p u j q site b xs m F thread d name Entry Room Over Route Event Account Called) as (_ & _ & Child).
  do 5 eexists. split; [exact Next|]. apply ChosenCall.keep.
  { intro Keep. right. split; [reflexivity|]. exists site,xs,xs,None.
    split; [exact (Sent Keep)|]. split; [exact (proj1 Route)|]. split; [|reflexivity].
    destruct Ask as (_ & _ & _ & Ret & Params & (tag & Code & _) & _).
    destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Args & _).
    exact (LinkedExact.exact_conv _ _ _ tag Ret Params Code Args). }
  intros t _ Actual Full _.
  destruct (Report i D c _ j q p u site b xs m F thread d name t Envs Entry Child Over Route Event (Ordinary _ _ _ _ _ _ Actual) Full)
    as (Slots & o & z & Delivery & Accepted & Paid).
  split; [exact Slots|]. exists o,z. split; [exact Delivery|]. split; [exact Accepted|].
  exact (proj2 (Pop i D c l site xs o z Saved (conj (Erase _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) Paid)).
Qed.
Definition offer_with {loader} E Erase Ordinary Report Image i D c how j q l site b xs p u F thread d name Flat Direct Cut :=
  @chosen loader false E Erase Ordinary Report Image i D c how j q l site b xs p u F thread d name Flat Direct Cut
    (fun bad => False_rect _ (Bool.diff_false_true bad)).
Definition offer_effect := @offer_with None.
Definition offer_by (Ordinary : SendCut.ordinary (extra:=extra) raw V providers evidence) :=
  offer_effect _ (fun _ _ _ _ _ _ h => h)
    (SendCut.ordinary_return (extra:=extra) raw V providers evidence Ordinary) Return.
End BeforeCursor.
Theorem offer : forall i D c how j q l site b xs p u F thread d name,
  let A := files i in let w := active_world V i D in
  let B := files j in let m := lc_mem l in let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name ->
  (find_fn (env A) (site_name site) = None /\ external_target (env A) (site_name site) = true /\ is_free_name (site_name site) = false) ->
  find_fn (env B) (site_name site) = Some (Semantics.Defined (callee b)) ->
  overrides files units i name j q -> direct_route L A B site b q -> pushable files i p u ->
  JointInvariant.offer (extra:=extra) raw locate units relocate V providers start first i D j q how c p (ins0 "call" [sym name]) u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      SelectFramedSafety.delivered_open_with (LinkedIR.E_link_roots extra L) F (rebind w d) (env B) child k t o z /\
      Joint.receipt (extra:=extra) raw V providers i D l site xs o z).
Proof.
  intros i D c how j q l site b xs p u F thread d name.
  pose proof Gates as (Built & Place & _ & _ & Laws & _ & Check & _ & _ & _ & Runtime & _).
  pose proof (SendCut.named_before (extra:=extra) (arms:=arms) raw V providers _ _ _ _ _ _ _ _ (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ Gates)) as Named.
  exact (offer_by (PushPlan.actual (extra:=extra) raw V providers) (fun _ _ _ _ _ _ proof => proof)
    (SendCut.named_image raw V providers _ _ _ _ _ _ _ _ Named) i D c how j q l site b xs p u F thread d name (named_clear Named i l)
    (DirectChild.direct (extra:=extra) raw locate units relocate V providers start first
      (JointFamilies.bindings arms _ _ _ _ _ _ _ _ _ _ _ Gates) Built Place Laws Check Runtime
      (JointFamilies.fixed_rows arms _ _ _ _ _ _ _ _ _ _ _ Gates) i D c how)).
Qed.
End Image.
End PrivateRoots.

(** A fast call skips the local [[thunk]] and enters another file.
    The return must preserve the caller's saved slots and account for
    the objects that the callee allocated. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine Steps.
From Backend Require PointerRuntime ColdRequest PointerEdge ColdPointerPass Rows.
From Backend Require Import SelectTerms Amd64File Gimso SelectRuntime SelectImport SelectCrossEdge
  FunctionImage ImageViews ImageExtended FileCuts Located Amd64Procedure SelectRep.
From Backend Require DirectManifest NextChoice BufferedOrigin NativeEntry SelectReturn Joint LibraryOffer
  JointInvariant JointFamilies DirectGrants LocalRoot LiveReturn SelectBank SelectLocalSpace MarkRoute
  SelectCrossProtect SelectFramedSafety LinkedIR PacketNamed PointerCut PointerChild LocalPush HitMachine
  HitReturn JointReceipt ViewTransport SharedExit SelectFileExit ExitHistory FastEvent.
From Backend Require SendCut FixedSender Indirect.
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
Section History.
Context {loader : option ColdRequest.snapshot}.
Let E := Rows.effect loader extra L.
Hypothesis Gates : SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide mark start first.
Hypothesis Runtime : PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Variable evidence : @SendCut.evidence count.
Hypothesis OrdinaryExit : SendCut.ordinary_by raw V providers E evidence.
Theorem offer_with i D c how j q l site b xs ys p u F thread d :
  let A := files i in let w := active_world V i D in
  let B := files j in let m := lc_mem l in let k := address_of (addr A) (S p) in let child := invoke b ys m u k in
  PointerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  PointerEdge.sent (extra:=extra) (loader:=loader) raw V providers i how c site xs m ->
  body_edge files L i j -> FixedSender.ready w (program A) c how ->
  FastEvent.fast_ask_roots extra L w A B c how site b xs ys m p u F thread d q ->
  compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result site)) ->
  pushable files i p u -> unique_line files locate i (S p) ->
  limit u <= stack u + SelectReservation.reservation (Abi.fast_params (fn_params (callee b))) ->
  PointerEdge.offer (extra:=extra) (loader:=loader) raw locate units relocate V providers start first evidence i D j q how c p fast_line u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      SelectFramedSafety.delivered_open_with E F (rebind w d) (env B) child k t o z /\
      LinkedIR.accepted E (env A) site xs m (LinkedIR.observed (site_result site) o) z /\
      Joint.receipt (extra:=extra) raw V providers i D l site xs (LinkedIR.observed (site_result site) o) z).
Proof.
  intros A w B m k child Cut Sent Edge Ready Ask Match Room Unique Floor log rest v Cross Line Why Entry Prefix.
  pose proof Gates as (Built & Place & Envs & Targets & Laws & Scan & Check & Pass & Routed & _).
  pose proof Ask as (_ & _ & Ordinary & _ & _ & Find & (_ & _ & Label) & _ & _ & _ & Conv &
    (_ & _ & _ & [Prov _] & _ & _ & Enter) & _).
  pose proof Prov as (_ & _ & Base & _ & Less & _).
  destruct (PointerCut.live_with (extra:=extra) raw V providers i locate units relocate start first D c _ l site xs
    (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Gates) Entry Cut Ordinary)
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
    - intro Need. pose proof (later files L i j Edge Need) as Here.
      destruct Saved as [Bank _ Sources _]. destruct (Sources Here) as (_ & _ & Ids & Src & Forms & _).
      pose proof (proj1 (LocalPush.converted _ site _ _ _ _ _ Src Forms Conv)) as Clean.
      destruct Src as (_ & Aux & _). split.
      2: { split; [|exact Ids]. split; [exact (Ids j)|]. split; [exact Aux|].
        intros ptr InY. apply (proj1 (LocalPush.unmarked _ _ _)). exact (proj1 (Forall_forall _ _) Clean (Values.WPtr ptr) InY). }
      pose proof (Clear (MarkRoute.predecessor raw locate units relocate V providers library provide mark (JointFamilies.dyn arms) (JointFamilies.local arms) Routed (proj1 Pass) Scan Built i j Edge Need)) as Empty.
      change (SelectBank.spare (shared_world V) c (LiveReturn.waiting l) m) in Bank. rewrite Empty in Bank.
      destruct (PacketNamed.reserve_with (extra:=extra) raw locate units relocate V providers library provide mark start first Gates j Need) as [High Stable].
      pose proof (proj1 (proj2 Parent Here)) as Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) (call_memory c) (bound files first)) in Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) m (bound files first)).
      specialize (Bank High Stable _ _ (Z.le_refl _) (LocalRoot.positive files first)).
      destruct (local_space (shared_world V)) as [lo hi]. cbn [fst snd] in Bank.
      destruct (Bank Before) as (Pos & Mod & End & Fit & Free).
      split; [exact Pos|]. split; [exact Mod|]. split; [exact End|]. split; [exact Fit|].
      intros x Range a obj At Life. destruct (Free x Range a obj At Life) as [[]|Ok]. exact Ok. }
  destruct Cross as (Run & _ & _ & op & suf & args & h & At & Step).
  rewrite Line in At. injection At as <- <- <-.
  destruct (HitMachine.crossing files locate relocate i _ _ _ _ _ _ Step) as (Foreign & _ & Pushed & Ne & _).
  change (v = call_machine child) in Pushed. subst v.
  set (frame := Suspend i (S p) D c (FastEvent.fast_receives_roots extra L A B w d F child k site xs m)).
  assert (Next : explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first (into i p u j q::log)
    ((frame,how)::rest) j j d child BufferedOrigin.ordinary).
  { eapply fast_call; [exact Why|econstructor; [exact Foreign|exact Ask]|exact Account]. }
  assert (Called : NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child BufferedOrigin.ordinary).
  { exists (into i p u j q::log),((frame,how)::rest),q. split; [|exact (conj Label Next)].
    exact (execute files locate relocate start first log i p u _ _ _ h j q (Some (into i p u j q)) _ Run Line Step). }
  destruct (PointerChild.fast_with (extra:=extra) raw locate units relocate V providers start first Built Laws Check Runtime
    i D c how p u j q site b xs ys m F thread d Entry Ready Room Ne Unique Floor Ask Account Called) as (Pc & Here & Off & Child).
  do 5 eexists. split; [exact Next|]. split.
  { destruct loader; [exact (ColdPointerPass.fast raw V providers i D c how j q d site b xs ys m p u F thread Ask Sent)|exact I]. }
  intros y _ Actual Full _.
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Space & Within & _).
  destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (_ & Loan & _).
  destruct (OrdinaryExit _ _ _ _ _ _ Actual) as (o & last & Exit). unfold SharedExit.at_label_by in Exit. cbn zeta in Exit.
  change (BufferedOrigin.buffered child = false) in Off.
  change (SelectReturn.caller_pc (call_machine child) = k) in Pc.
  unfold BufferedOrigin.buffered in Off. apply Bool.orb_false_iff in Off as [Ad Buf].
  unfold BufferedOrigin.fixed_buffer in Exit. rewrite Buf,Ad,Pc in Exit. destruct Exit as (ls & [Result Clean] & Book).
  assert (Moved : SelectFileExit.cleanup_result E (rebind w d) (env B) ls child (Returned k) y o last).
  { split; [exact Result|]. intros z Eq. destruct (Clean _ Eq) as (t0 & Delivery & Rest). exists t0.
    exact (conj (ViewTransport.transport V d j i _ _ _ _ _ _ _ Delivery) Rest). }
  destruct (HitReturn.through_effect (extra:=extra) L E (PointerEdge.erase loader extra L) (PointerEdge.close loader extra L) w A B c how site b xs ys m p u F thread d q y o last ls m Envs Ask Match Loan
    (Within y Full) (ExitHistory.begin _ _ m) (Book k eq_refl) Moved) as (t0 & Given & Accepted & Paid & _).
  split; [exact (Within y Full)|]. exists o,t0. split; [exact Given|]. split; [exact Accepted|].
  exact (LiveReturn.pop (extra:=extra) raw V providers i D c l site xs _ _ Targets Saved
    (conj (PointerEdge.erase loader extra L _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) Paid).
Qed.
End History.
Definition offer := @offer_with None.
End Image.
End PrivateRoots.

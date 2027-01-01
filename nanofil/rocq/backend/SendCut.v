(** Before a call crosses into another file, we need to know which
    globals survived and which local objects the caller leaves behind.
    We follow the caller from its entry to the call instruction. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Validate Identity ExternalCalls ExternalMachine Steps.
From Backend Require Import LocatedAllocation LocatedLive LocatedCuts LocatedSharedCaps OpenIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush Gimso SelectDriver Located SelectImportLive OpenLocated ImageViews FunctionImage ImageExtended.
From Backend Require BufferedOrigin LinkedRows PacketRun LocalLinked LocalPath SelectLiveness SelectImportRoots DirectManifest NextChoice LinkedIR SelectRuntime LocalCore.
From Backend Require JointFamilies JointInvariant LiveReturn LibraryOffer.
From Backend Require LiveCut FlatSlots.
From Backend Require CallerCut.
From Backend Require PacketManifest DirectEntry Ownership MarkRoute Joint PushPlan JointPolicy SharedExit PacketRoot ProviderDelivery.
Import ListNotations.

(** The source facts about an argument depend on its binding and memory,
    even in a [[doomed|doomed frame]]. We inspect the same bindings
    without asserting a step from that frame. *)
From Backend Require PrivateHeap PrivateCalls.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Lemma arguments_at {count} (files:Fin.t count -> file) ge c site xs m :
  valid (ge_module ge) = Some true -> state files ge m c ->
  fr_at (c_frame c) = Exec (site_label site)
    (Call (site_result site) (Global (site_name site)) (site_args site)::site_rest site) (site_jump site) ->
  (find_fn ge (site_name site) = None /\ external_target ge (site_name site) = true /\ is_free_name (site_name site) = false) ->
  map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs -> input files ge site xs (c_mem c).
Proof.
  destruct c as [[f e ls why pt] cs t fuel]. intros V S At Target X.
  refine (LocalPath.site_input files ge (mkConfig (mkFrame f e ls None pt) cs t fuel) site xs m V S _ X).
  left. exact (conj eq_refl (conj At Target)).
Qed.

Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Variable raw : Fin.t count -> file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
(** A named call uses the checked route and provider table. It does
    not inspect the pointer test for any other instruction. *)
Definition named_with {loader} locate units relocate library provide marks root first :=
  (forall i, built (files i)) /\ placed files locate units relocate /\ LinkedRows.environments L /\
  LocalNested.targets files L /\ (forall i, view_laws files V i) /\
  PacketManifest.providers_ok raw units V providers locate relocate = true /\
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true /\
  JointFamilies.checked_calls arms raw locate units relocate V providers library provide marks /\
  MarkRoute.routed raw V providers marks (JointFamilies.dyn arms) /\
  Joint.PacketLoad raw V providers locate relocate /\
  Joint.RuntimeAtChild_with (extra:=extra) (loader:=loader) raw units V providers locate relocate root first /\
  (forall i, ge_free (env (files i)) = Memory.free_res).
Definition named := @named_with None.
Lemma named_before locate units relocate library provide marks root first :
  JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first ->
  named locate units relocate library provide marks root first.
Proof.
  intros (B & P & E & T & Vw & S & C & (A & _ & R & _) & _ & Ld & Rt & _ & _ & F & _).
  repeat (split; [assumption|]). exact F.
Qed.
(** The caller's path needs the image and its entry contracts. It does
    not depend on the instruction checks in other files. *)
Definition image_with {loader} locate units relocate root first :=
  (forall i, built (files i)) /\ placed files locate units relocate /\ LinkedRows.environments L /\
  LocalNested.targets files L /\ (forall i, view_laws files V i) /\
  Joint.RuntimeAtChild_with (extra:=extra) (loader:=loader) raw units V providers locate relocate root first /\
  (forall i, ge_free (env (files i)) = Memory.free_res).
Definition image_facts := @image_with None.
Lemma named_image_with {loader} locate units relocate library provide marks root first :
  named_with (loader:=loader) locate units relocate library provide marks root first ->
  image_with (loader:=loader) locate units relocate root first.
Proof.
  intros (B & P & E & T & W & _ & _ & _ & _ & _ & R & F).
  repeat (split; [assumption|]). exact F.
Qed.
Definition named_image := @named_image_with None.
Definition evidence := @suspended count -> BufferedOrigin.binding -> Fin.t count -> Fin.t count ->
    SelectRuntime.footprint -> function_call -> BufferedOrigin.binding -> Amd64Machine.machine -> Prop.
Definition mode pointer locate units relocate root first (proof : evidence) linked (services : direct_services files locate V) i D how :=
  JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
    (JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers root first proof i D)
    linked (services i).
Definition ordinary_by effect (evidence : evidence) :=
  forall frame prev j d child t, evidence frame prev j j d child BufferedOrigin.ordinary t ->
    JointFamilies.Returns.returned_by raw V providers effect j d child t.
Definition ordinary (evidence : evidence) :=
  forall frame prev j d child t, evidence frame prev j j d child BufferedOrigin.ordinary t ->
    PushPlan.actual (extra:=extra) raw V providers frame prev j j d child BufferedOrigin.ordinary t.
Lemma ordinary_return evidence : ordinary evidence -> ordinary_by (LinkedIR.E_link_roots extra L) evidence.
Proof. intros H frame prev j d child t Done. exact (H frame prev j d child t Done eq_refl). Qed.

(** A return to the caller's own file carries the execution of the child.
    A getter can forget the stronger history without changing the result,
    the cleanup memory or the ledger. *)
Definition actual_by effect : evidence := fun _ _ i caller d child _ v =>
  caller = i -> JointFamilies.Returns.returned_by raw V providers effect i d child v.
Lemma ordinary_actual effect : ordinary_by effect (actual_by effect).
Proof. intros frame prev j d child t Done. exact (Done eq_refl). Qed.

Lemma erase_actual effect (Erase : LinkedIR.includes effect (LinkedIR.E_link_roots extra L))
    frame prev i caller d child how v : actual_by effect frame prev i caller d child how v ->
  PushPlan.actual (extra:=extra) raw V providers frame prev i caller d child how v.
Proof.
  intros Report Eq. destruct (Report Eq) as (o & last & Done). exists o,last.
  unfold SharedExit.at_label_by in Done. unfold SharedExit.at_label.
  destruct (BufferedOrigin.fixed_buffer child).
  - destruct Done as (t & [Packet Fit] & Paid). exists t. split; [split; [|exact Fit]|exact Paid].
    destruct Packet as (fr & fuel & ir & K & ro & arrays & Frame & Neg & Path & Rest).
    exists fr,fuel,ir,K,ro,arrays. exact (conj Frame (conj Neg (conj (LinkedIR.lift_path _ _ Erase _ _ _ Path) Rest))).
  - destruct (PacketRoot.adapter child) eqn:Test.
    + unfold ProviderDelivery.result,PacketRoot.result in Done |- *. rewrite Test in Done |- *.
      destruct Done as [[Packet Fit] Paid]. split; [split; [|exact Fit]|exact Paid].
      destruct Packet as (fr & fuel & ir & K & ro & arrays & Frame & Neg & Path & Rest).
      exists fr,fuel,ir,K,ro,arrays. exact (conj Frame (conj Neg (conj (LinkedIR.lift_path _ _ Erase _ _ _ Path) Rest))).
    + destruct Done as (ls & [Value Clean] & Paid). exists ls. split; [split; [exact Value|]|exact Paid].
      intros k Ret. destruct (Clean k Ret) as (t & Packet & Fit). exists t. split; [|exact Fit].
      destruct Packet as (fr & fuel & ir & K & ro & arrays & Frame & Neg & Path & Rest).
      exists fr,fuel,ir,K,ro,arrays. exact (conj Frame (conj Neg (conj (LinkedIR.lift_path _ _ Erase _ _ _ Path) Rest))).
Qed.

Lemma request_actual effect (Erase : LinkedIR.includes effect (LinkedIR.E_link_roots extra L))
    pointer locate units relocate root first linked services i D how c p line u accept :
  JointInvariant.request (extra:=extra) pointer raw locate units relocate V providers root first i D how c p line u accept ->
  SelectRun.request (SelectRouting.policy_of (mode pointer locate units relocate root first (actual_by effect) linked services i D how)) c p line u accept.
Proof.
  intros [[Old|(j & q & Away & Push & Physical & Offer)]|Local]; [left; left; exact Old| |now right].
  left. right. exists j,q. split; [exact Away|]. split; [exact Push|]. split; [exact Physical|].
  intros log rest v Cross Line Why Entry Prefix.
  destruct (Offer log rest v Cross Line Why Entry Prefix) as (receive & who & d & child & bound & Next & Resume).
  exists receive,who,d,child,bound. split; [exact Next|]. intros t Back Report.
  exact (Resume t Back (erase_actual _ Erase _ _ _ _ _ _ _ _ Report)).
Qed.
Variable i : Fin.t count.
Let A := files i.
Let ge := env A.
Let md := program A.
Theorem live_with {loader} locate units relocate root first D c how l site xs :
  image_with (loader:=loader) locate units relocate root first ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c how ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  (find_fn ge (site_name site) = None /\ external_target ge (site_name site) = true /\ is_free_name (site_name site) = false) ->
  globals files V (lc_mem l) /\
  ((forall f, In (IFunc f) md -> local_objects f = []) -> LiveReturn.waiting l = []) /\
  LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs.
Proof.
  intros (Good & _ & Envs & Targets & _ & _ & Free)
    (_ & Account & Src & _ & _ & _ & _ & _ & _ & _ & Roots) ((initial & (fr & st & fuel & _ & F & Load & ->) & Path) & Call & Args & Bank & Rows) Target.
  destruct (Good i) as (Valid & (Plain & Reads) & _ & Env).
  destruct (environment_base _ _ _ Env) as [Module Canon].
  destruct (LiveCut.inputs _ _ _ _ Valid (proj1 Src)) as (M & Bytes & Empty & Typed).
  assert (Frame : packet_frame (call_function c) (LiveCut.args_of how c) = Some fr) by (destruct how; exact F).
  destruct (PacketRun.packet_run _ _ Valid Plain Reads _ _ _ _ _ _ _ Module M Frame Load _ Path)
    as (d & Run & Inv & _).
  assert (Sub : LinkedRows.preserves (LinkedIR.E_link_roots extra L)).
    { intros a s ys b o t [n Eff]. exact (LinkedRows.nested_roots extra L n Envs _ _ _ _ _ _ Eff). }
    assert (B : LinkedRows.book (call_memory c) (call_memory c) [fr_locals fr]).
    { eapply LinkedRows.enter_book; [apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame]. }
    destruct (LinkedRows.path_book _ _ (call_memory c) _ _ Sub (Free i) Canon Run (conj Bytes B)) as [_ End].
  split.
  { intros j n g flag t Value No Row. destruct (proj2 (proj1 Account) j n g flag Value No Row) as (r & Found & Kind & Live).
    destruct Inv. exists r. split; [apply (LinkedRows.untouched _ _ _ End _ _ Found); left; congruence|auto]. }
  split.
  { intro Flat. eapply FlatSlots.waiting; [exact Inv|]. eapply FlatSlots.path; [|exact Run|].
    - rewrite Module. exact Flat.
    - constructor; [exact (FlatSlots.enter _ _ _ (Flat _ M) Frame)|constructor]. }
  constructor; [exact Bank|exact Rows| | |].
  3: { destruct Inv. exact (PrivateHeap.retained _ _ _ (LinkedRows.kept_ids _ _ _ End) Roots). }
  - intro Need.
    assert (Valid' : valid (ge_module ge) = Some true) by (unfold ge,A; rewrite Module; exact Valid).
    assert (M' : In (IFunc (call_function c)) (ge_module ge)) by (unfold ge,A; rewrite Module; exact M).
    pose proof (LiveCut.start raw V providers i _ _ _ fuel _ Valid' M' Bytes Empty Typed Frame Account Need) as Initial.
    destruct (PrivateCalls.reached files L extra _ _ _ _ Targets Valid' (Free i) Canon
      (proj1 (proj2 Initial)) Roots Initial Run) as [State _].
    destruct Inv as [f e store ls why pt cs ds m ticks defs Member Stack R Cov Agree].
    refine (arguments_at files ge _ site xs _ Valid' State Call Target _).
    unfold SelectImportRoots.call_at in Call. cbn [lc_frame lf_at] in Call. subst pt.
    rewrite <- Args. apply (LocatedLive.arguments _ _ _ (Global (site_name site))).
    pose proof (SelectLiveness.needed_layout _ Valid Plain Reads) as Layout.
    intros n U. apply Agree. split; [exact (operands _ _ _ _ Valid Member R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ Member R) n U)].
  - intros b (k & lf & pd & x & n & At & Decl & _).
    apply (ImageExtended.own _ _ i (lf_fn lf)); [|intros E; rewrite E in Decl; contradiction].
    apply nth_error_In in At. destruct Inv as [f e store ls why pt cs ds m ticks defs Member Stack R Cov Agree].
    destruct At as [Eq|Tail].
    + injection Eq as <- <-. exact Member.
    + exact (LiveCut.members _ _ _ _ Stack _ (in_map (fun p => (frame_of (layout_of md) (fst p), snd p)) ds (lf,pd) Tail)).
Qed.
Definition live_from := @live_with None.
Theorem live_before locate units relocate library provide marks root first D c how l site xs :
  named locate units relocate library provide marks root first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  (find_fn ge (site_name site) = None /\ external_target ge (site_name site) = true /\ is_free_name (site_name site) = false) ->
  globals files V (lc_mem l) /\
  ((forall f, In (IFunc f) md -> local_objects f = []) -> LiveReturn.waiting l = []) /\
  LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs.
Proof.
  intro G. exact (live_from _ _ _ _ _ _ _ _ _ _ _ (named_image _ _ _ _ _ _ _ _ G)).
Qed.
Theorem live locate units relocate library provide marks root first D c how l site xs :
  JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks root first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  (find_fn ge (site_name site) = None /\ external_target ge (site_name site) = true /\ is_free_name (site_name site) = false) ->
  globals files V (lc_mem l) /\
  ((forall f, In (IFunc f) md -> local_objects f = []) -> LiveReturn.waiting l = []) /\
  LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs.
Proof.
  intro G. exact (live_before locate units relocate library provide marks root first D c how l site xs
    (named_before _ _ _ _ _ _ _ _ (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ G))).
Qed.

Corollary facts locate units relocate library provide marks root first D c how l site xs :
  JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks root first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how ->
  JointInvariant.cut (extra:=extra) raw V providers i D how c l site xs ->
  (find_fn ge (site_name site) = None /\ external_target ge (site_name site) = true /\ is_free_name (site_name site) = false) ->
  globals files V (lc_mem l) /\
  ((forall f, In (IFunc f) md -> local_objects f = []) -> LiveReturn.waiting l = []) /\
  LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs.
Proof.
  intros G Entry Cut. exact (live _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Entry (CallerCut.forget (extra:=extra) _ _ _ _ _ _ _ _ _ _ Cut)).
Qed.
End Image.
End PrivateRoots.

(** A program can call through a pointer and also call a variadic
    function in its own file. We check both kinds of calls against the
    same files that supply the public entry packet and its [[root|roots]]. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectFootprint SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint DirectBuild
  Ownership Resolution LinkedSafety ImageBuild ImageEnvironment EntrySeparation
  DirectGrants ImageExtended PacketWords.
From Backend Require Import HeapCheck Frozen Physical EntryPacket EntryBridge.
From Backend Require EntryLinked EntryLoader EntryRuntime CheckedStart MixedImage MixedCalls
  JointFamilies LocalStartup IndirectStartup Indirect Placement PacketManifest DirectEntry.
From Backend Require OutsideDispatch OutsideSelected OutsideChoice OutsideEvidence OutsideRow
  OutsideService Inventory SelectFamilies SelectDynamicForm SelectImportLane SelectDriver Regs Amd64Compiled SelectImport.

Section Start.
Context (image : LinkedSafety.linked_image) (choices : LinkedSafety.routing_choices image)
  (runtime : ImageEnvironment.helpers) (V : @views (LinkedSafety.size image))
  (start : Fin.t (LinkedSafety.size image)).
Context (data : list object) (hs : list handle) (storage : store) (v : machine)
  (label : String.string) (f : func) (n : Z) (a : oid).
Let m := Frozen.memory data hs storage.
Let first := mkFunctionCall label f (converted n a) m v.
Let T := LinkedSafety.symbols image.
Let base := LinkedSafety.image_base image.
Let count := LinkedSafety.size image.
Let points := LinkedSafety.addresses image.
Let names := LinkedSafety.providers image choices.
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Variable request : JointFamilies.test count.
Variable abort : Indirect.decoder.
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
Let locate := Ownership.locate count points base.
Let marks := LinkedSafety.marks image choices.
Let pointer := IndirectStartup.guarded raw V names locate marks T request.
Let units i := LinkedSafety.link_unit image (Ownership.number count i).
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Let w := at_file V start.
Let physical := BufferedOrigin.lender first.

(** The build check fixes the listing. Only the local rule can justify
    a local binding, but either rule can select an internal call. *)
Definition check_by (enabled : JointFamilies.test count) valid extra ks e fs gs marker os functions sample :=
  let arms := MixedCalls.arms raw units relocate V names enabled abort in
  Resolution.check T base (LinkedSafety.listings image) points count (LinkedSafety.link_unit image)
    (LinkedSafety.relocations image) (LinkedSafety.choose image choices) &&
  Placement.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count
    (LinkedSafety.link_unit image) (Resolution.resolve T (LinkedSafety.relocations image)) (LinkedSafety.spans image) &&
  PacketManifest.providers_ok raw units V names locate relocate &&
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) &&
  valid &&
  Joint.checked_with raw units V names locate relocate (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices)
    (JointFamilies.dyn arms) (JointFamilies.local arms) &&
  LocalStartup.check raw units relocate V names v &&
  IndirectStartup.check raw V names T request v &&
  CheckedStart.tests image choices runtime V start data hs storage v label f n a ok extra ks e fs gs marker os functions sample.

Definition check := check_by pointer (IndirectStartup.valid raw V names locate marks T request).

(** A readable object does not authorize a call. If the pointer rule
    accepts any site, the runtime must support child calls and agree
    with the loader's registry. Each accepted site still needs library
    services and must exclude unnamed targets. *)
Definition permissions extra := (exists i os x, pointer i os x = true) ->
  Indirect.child_runtime raw V names /\
  (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) /\
  forall i os x, pointer i os x = true ->
    Indirect.outside (extra:=extra) raw locate V names T abort i x /\ Indirect.clear raw V names i x.

(** A rejected request can carry evidence for a future service rule.
    The old rule still governs every accepted request. In particular,
    an image that passes startup owes no additional evidence. *)
Definition pending : JointFamilies.test count := fun i os x => request i os x && negb (pointer i os x).
Definition offers shared extra := OutsideSelected.permissions raw locate V names T abort shared pending extra.

Lemma legacy shared extra : IndirectStartup.valid raw V names locate marks T request = true ->
  permissions extra -> permissions extra /\ offers shared extra.
Proof.
  intros Valid Old. split; [exact Old|]. intros i x Member.
  apply OutsideSelected.selected in Member as (os & Build & Here & On).
  unfold pending in On. apply andb_true_iff in On as [Ask Off].
  pose proof (IndirectStartup.requested raw V names locate marks T request i os x Valid Build Here Ask) as On.
  unfold pointer in Off. rewrite On in Off. discriminate.
Qed.

Theorem requested_service shared extra i os item : (pointer i os item = true -> permissions extra) -> offers shared extra ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated (program (raw i))) = Some os ->
  In item (SelectDriver.items (program (raw i))) -> request i os item = true ->
  Indirect.clear raw V names i item /\
  (if pointer i os item then Indirect.outside (extra:=extra) raw locate V names T abort i item
   else SelectFamilies.fam_dynamic_for true (program (raw i)) item = true /\
     (exists q, OutsideDispatch.checked_pc (raw i) os item = Some q /\ unique_line files locate i (S q)) /\
     OutsideDispatch.grant (extra:=extra) raw locate V names abort shared i T os item).
Proof.
  intros Old New Build Here Ask. destruct (pointer i os item) eqn:On.
  - destruct (Old eq_refl (ex_intro _ i (ex_intro _ os (ex_intro _ item On)))) as (_ & _ & Allowed).
    destruct (Allowed i os item On) as [Row Clear]. exact (conj Clear Row).
  - assert (Pending : pending i os item = true) by (unfold pending; now rewrite Ask,On).
    destruct (OutsideSelected.consume raw locate V names T abort shared pending extra i os item New Build Here Pending)
      as (Family & Pc & Grant & Clear). exact (conj Clear (conj Family (conj Pc Grant))).
Qed.

(** A matching call obtains a service at the checked instruction. The
    common map and the caller's own decoder name the same entry. *)
Lemma matching shared extra i os item ord eb pos op idx dest p sig args size cells need results
    D call b how c l xs :
  OutsideDispatch.grant (extra:=extra) raw locate V names abort shared i T os item ->
  SelectDriver.action item = SelectDriver.Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,dest,p,sig,args,size,cells,need,results) ->
  site_result call = SelectImportLane.binding_of (SelectDriver.context item) dest -> site_args call = args ->
  Inventory.outside T (site_name call) b -> DirectManifest.owner names (site_name call) = None ->
  sig = OutsideRow.object_tag (at_file V i) (site_name call) ->
  let q := OutsideDispatch.final_pc os item eb idx p sig args in
  nth_error (code (raw i)) q = Some SelectImport.fast_line /\
  exists g x key, shared x = Some key /\ LinkedSafety.choose image choices i x = Some key /\
    OutsideChoice.selected (DirectManifest.owner names) files locate i (active_world V i D) shared call sig g x key /\
    forall u, OutsideService.service (extra:=extra) files locate i (active_world V i D) shared how c l call xs g sig x key q u.
Proof.
  intros Grant Act Dec Res Args Out Own Same q. unfold OutsideDispatch.grant in Grant. rewrite Act,Dec in Grant.
  destruct (OutsideDispatch.checked_pc _ _ _) as [pc|] eqn:At; [|contradiction].
  destruct (OutsideDispatch.exact_pc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec At) as [-> Line].
  split; [exact Line|].
  destruct (OutsideEvidence.hit raw locate V names abort shared i q _ b sig _ _ Own Same (Grant _ _ Out Own))
    as (g & x & key & Ready).
  destruct (Ready D call eq_refl Res Args) as (_ & Key & Choice & Service).
  exists g,x,key. split; [exact Key|]. split; [|exact (conj Choice (Service how c l xs))].
  exact (proj2 (OutsideSelected.chosen T base (LinkedSafety.modules image) (LinkedSafety.listings image)
    points count ok (LinkedSafety.choose image choices) runtime V names locate shared i x key (proj1 (proj2 (proj2 Choice))))).
Qed.

(** The runtime preserves the addresses that startup checked. The
    image supplies the same registry for these checks and for dispatch. *)
Theorem safe (extra : list Values.ptr) index ks e fs gs marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  check extra ks e fs gs marker os functions sample = true ->
  LocalStartup.preserved raw units relocate V names v ->
  IndirectStartup.preserved raw V names T request v -> permissions extra ->
  EntryLoader.agrees T (Ownership.number count start) w ->
  backed v -> authorized w (keep ks) -> represents_memory w v m ->
  lock_state w (bytes v) (tls v) = released -> registered_frame w = empty_frame ->
  EntryCore.provider w v ->
  (Joint.locals raw V names = true -> SelectRuntime.stable (shared_world V)) ->
  EntrySeparation.additional w ks m v -> PacketWords.preserved raw V names v ->
  ImageEnvironment.library_sound T runtime ->
  (data_links w (rt (files start)) -> EntryRuntime.facts w (rt (files start)) v -> honest w (rt (files start))) ->
  DirectBuild.stack_contract T runtime physical -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V names locate relocate start first ->
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices) start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V
    (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros Selected Checked Preserve Held Permit Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest
    Maps Loans Child Supply.
  unfold check,check_by in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as [[[[[[[[Resolve Place] Providers] Inventory] Valid] JointCheck] LocalTest] Objects] Tests].
  assert (Need : Indirect.requires_roots raw locate V names extra (LinkedSafety.marks image choices) abort pointer).
  { intro Hit. destruct (Permit Hit) as (Children & Lower & Allowed). exists T.
    split; [exact Children|]. split.
    - exact (Indirect.build T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
        (LinkedSafety.choose image choices) runtime V names start).
    - split; [exact Lower|]. split.
      + exact (IndirectStartup.guarded_words raw V names locate marks T request v Objects Held).
      + intros i listing x On. split; [|exact (Allowed i listing x On)].
        exact (proj2 (IndirectStartup.accepted raw V names locate marks T request i listing x On)). }
  pose proof (LocalStartup.sound raw units relocate V names v LocalTest Preserve) as Words.
  pose proof (proj1 (forallb_forall _ _) Inventory start (Ownership.full _ start)) as Row.
  destruct (CheckedStart.entry image choices runtime V start data hs storage v label f n a ok
    extra index ks e fs gs marker os functions sample (proj1 (proj1 (andb_true_iff _ _) Row))
    Selected Tests Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest)
    as (Entry & Outside & Globals & Space & Roots & Local & Packets & Services & Sound).
  exact (MixedImage.supplied_image_at_label (extra:=extra) T base (LinkedSafety.modules image)
    (LinkedSafety.listings image) points count ok (LinkedSafety.choose image choices) runtime
    (LinkedSafety.link_unit image) (LinkedSafety.relocations image) (LinkedSafety.spans image) V names
    (LinkedSafety.library image choices) (LinkedSafety.provide image choices) (LinkedSafety.marks image choices)
    start first pointer abort Resolve Place Providers Inventory JointCheck Words Need Library Services Sound
    Entry Outside Globals Space Maps Loans Roots Local Packets Child Supply).
Qed.
End Start.

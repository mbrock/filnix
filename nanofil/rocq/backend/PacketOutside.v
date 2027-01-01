(** An outside function has no compiled body in this image. The library
    row supplies an adapter only when the signature test misses. *)
From Backend Require ColdRequest PointerMode Rows PointerFrames.
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64File Amd64Labels
  Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack SelectCall
  SelectDriver SelectRuntime SelectInv SelectFragment OpenLocated SelectImportLane SelectRouting
  SelectCrossEdge FunctionImage ImageViews Text SelectReturn SelectAccessStep SelectTrack SelectLayout
  SelectCopy SelectLiveness SelectFamilies SelectWindows LocatedTyped SelectDirect SelectReservation.
From Backend Require DirectManifest NextChoice JointFamilies JointInvariant LibraryOffer
  SelectDynamicForm PointerItem Indirect PacketPointer PacketAtCall PacketOutsideRun OutsideRow
  OutsideDispatch OutsideEvidence OutsideChoice OutsideService Hit ColdOutsideInvoke SendCut PointerCut SelectRoutes SelectRun PushPlan Sites ImageWords OpaqueService Inventory.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Section Named.
Context {loader : option ColdRequest.snapshot}.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := Rows.effect loader extra L.
Local Open Scope string_scope.
Local Open Scope list_scope.
Variable shared : Z -> option string.

(** Only the target loaded by this instruction needs a grant. A miss
    uses the adapter without asking for a fast binding or a call PC.
    With a loader snapshot the grant names the checked entry only, and
    the runtime answers later, for the call that the caller reaches. *)
Definition grant T os x sig cap := forall n base ord eb off op idx d p args size cells need results,
  cap = Fn n -> Inventory.outside T n base -> DirectManifest.owner providers n = None ->
  SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
  if Z.eqb sig (OutsideRow.object_tag (at_file V i) n) then
    exists q, OutsideDispatch.checked_pc (raw i) os x = Some q /\ match loader with
    | None => OutsideEvidence.row (extra:=extra) raw locate V providers (JointFamilies.abort arms) shared i q n base sig (binding_of (context x) d) args
    | Some _ => exists g entry key, forall D s, site_name s = n -> site_result s = binding_of (context x) d -> site_args s = args ->
        OutsideChoice.selected (DirectManifest.owner providers) files locate i (active_world V i D) shared s sig g entry key end
  else match loader with
    | None => OutsideEvidence.adapter (extra:=extra) raw locate V providers (JointFamilies.abort arms) i n base (binding_of (context x) d) args
    | Some _ => exists g, OutsideRow.lookup (at_file V i) n = Some g end.

(** Both kinds of image end with the same facts about this call. An
    image without a snapshot reads them from its grant. An image with a
    snapshot joins the checked entry to the reply that it is owed. *)
Lemma answer T os x sig c how l call xs base :
  PointerFrames.replies (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers root first shared ->
  PointerFrames.reached (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how os x sig l call xs base ->
  Inventory.outside T (site_name call) base -> grant T os x sig (Fn (site_name call)) ->
  if Z.eqb sig (OutsideRow.object_tag (at_file V i) (site_name call)) then is_free_name (site_name call) = false /\
    OutsideDispatch.served (extra:=extra) raw locate V providers shared i D (match loader with Some _ => true | None => false end) how os x c l call xs sig
  else exists g generic key, OutsideRow.row (OpenIR.E_roots extra) files locate i w (JointFamilies.abort arms) (site_name call) base g generic key
      OutsideRow.Adapter (OutsideRow.object_tag w (site_name call)) (site_result call) (site_args call) /\
    match loader with None => True | Some _ =>
      ColdOutsideInvoke.success (extra:=extra) files i w (site_name call) base g generic key (site_result call) (site_args call) end.
Proof.
  clear Gates. intros Replies Call Out Give. pose proof Call as (_ & _ & _ & _ & _ & (ord & eb & off & op & idx & d & p & size & cells & need & results & Act & Dec & Res) & _ & Own & _).
  specialize (Give _ base _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Out Own Act Dec).
  unfold PointerFrames.replies in Replies. destruct loader.
  - destruct (Replies _ _ _ _ _ _ _ _ _ _ _ Call) as [Hit Miss].
    destruct (Z.eqb_spec sig (OutsideRow.object_tag (at_file V i) (site_name call))) as [_|Diff].
    + destruct Give as (q & At & g & entry & key & Select). specialize (Select D call eq_refl Res eq_refl).
      split; [exact (Hit.not_free _ _ (proj2 (proj2 (proj2 Select))))|].
      exists q. split; [exact At|]. exists g,entry,key. exact (conj Select (Hit q g entry key At Select)).
    + destruct Give as [g Known]. destruct (Miss Diff g Known) as (generic & key & Reply). now exists g,generic,key.
  - destruct (Z.eqb_spec sig (OutsideRow.object_tag (at_file V i) (site_name call))) as [Same|_].
    + destruct Give as (q & At & Row).
      destruct (OutsideEvidence.hit raw locate V providers _ shared i q _ base sig _ _ Own Same Row) as (g & entry & key & Offer).
      destruct (Offer D call eq_refl Res eq_refl) as (Ordinary & _ & Select & Service).
      split; [exact Ordinary|]. exists q. split; [exact At|]. exists g,entry,key. exact (conj Select (Service how c l xs)).
    + destruct Give as (g & generic & key & _ & Row). exists g,generic,key. rewrite Res. exact (conj (Row D) I).
Qed.

Theorem outside_by evidence checked (give : ImageEnvironment.table -> list (list (list Asm.line)) -> plan_item -> Z -> Values.cap -> Prop) loaded
    (Replies : PointerFrames.replies (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers root first shared)
    (Give : forall T os x sig cap, give T os x sig cap -> grant T os x sig cap) :
  PacketPointer.instruction_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D
    evidence checked give loaded PacketPointer.outside.
Proof.
  intros c how os a route x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel priv parent u T addr lw cap K ro arrays next
    before pc Listing Policy Called Test Built Unique X Listed Act At Dec On Checked Service Reg Low Load Family Indexed Control State Machine CutPC Ready
    Bounds Pair Value Steps0 Mem Operand Retained Root (n & -> & -> & Names & Pin & Global & Success & OutsideN & Own & Find & NoLink) Trap Flight.
  pose proof Indexed as [[Facts Outside Origin Program Path Replay Back Anchor _ _ Roots Live Bank] [Actual Trace]].
  pose proof (proj1 Program) as Valid.
  pose proof Family as Ok. unfold fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate]. destruct (Abi.call_signature _ _); [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Input] _] Aux] _] _] _] _] _] _] _] _] _].
  destruct (PointerItem.named os md ge x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel n lw
    Valid Built Unique X Listed Act At Family Dec Value Global Find)
    as (Code & Free & Placed & Inside & Suffix & b' & q' & rest' & last & MemberB & InCall & Steps & Only & Pending & Site & Older & Exit & Window).
  set (rc := context x) in *.
  set (call := mkCallSite (b_label b') (binding_of rc d) n args rest' (b_jump b')) in *.
  set (ins := RawCall (binding_of rc d) (Tmp q') args) in *.
  set (l := at_inst (fn x) last locals cs (b_label b') (ins::rest') (b_jump b') m fuel) in *.
  destruct (PacketAtCall.cut_named raw locate units relocate V providers library provide marks root first Gates i D os a route c how priv parent u x st locals cs pt m fuel b' q' rest' last d n args
    X Input Ready Indexed State Steps Only Pending Site ltac:(destruct At as (? & ? & ? & ? & _ & _ & _ & _ & _ & -> & _); do 3 eexists; reflexivity)) as (AtCall & CallReplay & Reached & xs & Cut).
  destruct (item_facts md x X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  assert (Laws : local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w).
  { intro Has. pose proof Gates as (_ & _ & _ & _ & View & _).
    destruct (View i) as [High Stable]. split; [exact (High (ex_intro _ _ (conj Member Has)))|exact (Stable (ex_intro _ _ (conj Member Has)))]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x).
    unfold function_placement. now rewrite Plan,Ctx. }
  pose proof (proj2 (proj2 (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec))) as Channel.
  assert (Home : dynamic_home (placement_of x) rc d).
  { pose proof (import_destination_spec _ _ Dest) as H. destruct d as [|[|] dst|]; contradiction || exact H. }
  rewrite <- Pm in Home,Aux.
  assert (Frame : frame_ready l).
  { destruct Control as (_ & Empty & Neg & _). split; [reflexivity|]. split; [exact Empty|]. split; [exact Neg|intros; discriminate]. }
  assert (First : forall label, lf_at (lc_frame before) <> Enter label None).
  { destruct At as (block & pre & group & post & Block & Alloc & Align & Prefix & Pick & Point & _).
    cbn [before lc_frame lf_at]. rewrite Point. intros; discriminate. }
  pose proof (answer T os x sig c how l call xs lw Replies (conj Called (conj (or_intror Test) (conj Built (conj X (conj On (conj
    (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj Act (conj Dec eq_refl))))))))))))) (conj Cut (conj Own Pin))))))))
    OutsideN (Give _ _ _ _ _ Service)) as Answer.
  change (site_name call) with n in Answer. destruct (Z.eqb_spec sig (OutsideRow.object_tag (at_file V i) n)) as [_|Miss].
  { destruct Answer as [Ordinary Answer].
    pose proof (PointerCut.outside_named_with raw V providers i locate units relocate library provide marks root first D c how l call xs Gates Called Cut Ordinary) as Sources.
    pose proof Cut as (_ & _ & Args & Reserve & _). pose proof Called as (_ & _ & _ & Honest & _).
    rewrite Code in Placed.
    destruct loader.
    { exact (OutsideDispatch.buffered_framed (extra:=extra) raw locate V providers i D shared OpaqueService.disabled
      relocate os a route c before l call xs parent u (lowered x) x d ord off eb op p idx aux lw sig size need cells results
      Listing (fun line t => f_equal (fun r => SelectRun.leaves r line t) Policy) Reserve Sources Laws Program Honest AtCall CallReplay Origin Roots
      Frame Live Member Older Path Steps eq_refl eq_refl eq_refl eq_refl First Only Pending Pair Plan Ctx Framed Depth Home eq_refl Site Pin
      Family Act Dec X eq_refl Args (proj1 (SelectRoutes.placed_split _ _ _ _ Placed)) Inside Slot Aux Machine Suffix
      (fun st' m' => conj (proj1 (Window st' m')) (ex_intro _ x (proj2 (Window st' m'))))
      priv how Answer Facts Anchor Ready Outside State Back Trace Reached). }
    exact (OutsideDispatch.buffered (extra:=extra) raw locate V providers i D shared OpaqueService.disabled
      relocate os a route c before l call xs parent u (lowered x) x d ord off eb op p idx aux lw sig size need cells results
      Listing (fun line t => f_equal (fun r => SelectRun.leaves r line t) Policy) Reserve Sources Laws Program Honest AtCall CallReplay Origin Roots
      Frame Live Member Older Path Steps eq_refl eq_refl eq_refl eq_refl First Only Pending Pair Plan Ctx Framed Depth Home eq_refl Site Pin
      Family Act Dec X eq_refl Args (proj1 (SelectRoutes.placed_split _ _ _ _ Placed)) Inside Slot Aux Machine Suffix
      (fun st' m' => conj (proj1 (Window st' m')) (ex_intro _ x (proj2 (Window st' m'))))
      false priv how Answer Facts Anchor Ready Outside State Back Trace Reached). }
  destruct Answer as (g & generic & key & Row & Strong).
  refine (PacketOutsideRun.run raw locate units relocate V providers library provide marks root first Gates evidence Linked Services i D (how:=how) os a route
    c priv l call g generic key lw sig x aux _ ord eb off op idx d p size cells need results parent before u (lowered x) xs
    Listing Policy Called Cut Trace Reached Laws Facts Anchor Program Ready AtCall CallReplay Outside Origin State Back Roots Frame Live Member Older Path Steps
    eq_refl eq_refl eq_refl eq_refl First ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home Act Dec eq_refl
    Pin NoLink Row Strong (not_eq_sym Miss) eq_refl Built X Family Code Free Placed Unique Inside Slot Aux Machine Exit).
Qed.
End Named.

Theorem outside (Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first)
    Linked Services i D : PacketPointer.instruction (extra:=extra) (arms:=arms) raw locate units relocate V providers marks root first Linked Services i D PacketPointer.outside.
Proof.
  refine (outside_by (loader:=None) (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ Gates) Linked Services i D (fun _ => None)
    (PushPlan.actual (extra:=extra) raw V providers) _ _ _ I _).
  intros T os x sig cap Old n base ord eb off op idx d p args size cells need results Eq Out Own Act Dec.
  unfold Indirect.outside in Old. rewrite Act,Dec in Old.
  destruct (Old n base Out) as (g & arm & generic & key & Decl & Route & Rows).
  destruct arm. unfold OutsideRow.route in Route. destruct (Z.eqb _ _); [discriminate|].
  exists g,generic,key. now split.
Qed.
End Run.

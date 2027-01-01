(** The owner of a compiled function pointer determines the remote file.
    The signature test then selects either its fast or its generic entry. *)
From Backend Require ColdRequest PointerMode Rows PointerEdge ColdPointerCut.
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64File Amd64Labels
  Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack SelectCall
  SelectDriver SelectRuntime SelectInv SelectFragment OpenLocated SelectImportLane SelectRouting
  SelectCrossEdge FunctionImage ImageViews Text SelectReturn SelectAccessStep SelectTrack SelectLayout
  SelectCopy SelectLiveness SelectFamilies SelectWindows LocatedTyped SelectDirect SelectReservation.
From Backend Require SelectMixed BufferedOrigin Lift DirectManifest NextChoice JointFamilies JointInvariant
  LibraryOffer PointerCut Amd64Compiled SelectDynamicForm CallerTag SelectFastWindow SelectIndirectSetup
  SelectRoutes PointerItem PointerClass RootCallRow LiveRows Sites Indirect SelectFastForm SelectTyped
  BufferedBase BufferedInvoke BufferedLet FixedSender SelectImport OpenReplay
  SelectRetained PacketPointer PacketAtCall PacketBoth PacketFixed SendCut PushPlan.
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
Hypothesis Old : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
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
Theorem instruction_by {loader : option ColdRequest.snapshot}
    (Gates:SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first)
    (Checks:PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first)
    (Runtime:forall os x, ptr i os x = true -> PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first)
    evidence (Reports:PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence)
    (OrdinaryExit:SendCut.ordinary_by raw V providers (Rows.effect loader extra L) evidence) checked grant loaded :
  PacketPointer.instruction_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D
    evidence checked grant loaded PacketPointer.cross.
Proof.
  intros c how os a route x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel inner parent u T addr lw cap K ro arrays next before pc
    Listing Policy Called Test Built Unique X Listed Act At Dec On Checked External Reg Low Load Family Indexed Control State Machine Stop Ready Bounds Pair Value
    LocalPath Memory Guard Heap Root (n & Eq & Addr & InNames & Pin & Global & Good & j & f & Diff & Owner & Find & Link) Trap Flight.
  subst cap addr. pose proof Indexed as [Inv [Actual Trace]].
  pose proof Inv as [Facts Outside Origin Program Path Replay Back Anchor _ _ Roots Live Bank].
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof Gates as (_ & _ & _ & _ & View & _).
  pose proof Family as Ok. unfold fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate]. destruct (Abi.call_signature _ _) eqn:Signature; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Input] Pointer] Aux] Source] _] _] _] Dispatch] _] _] Single] _].
  pose proof At as (? & ? & ? & ? & _ & _ & _ & _ & _ & Point & _). subst pt.
  set (rc := context x) in *.
  destruct (PointerItem.named os md ge x ord eb off op idx d p sig args size cells need results st locals cs _ m fuel n lw
    Valid Built Unique X Listed Act At Family Dec Value Global Find)
    as (Code & Free & Placed & Inside & Suffix & b' & q' & rest' & last & MemberB & InCall & Steps & Only & Pending & Site & Older & Exit & Window).
  set (call := mkCallSite (b_label b') (binding_of rc d) n args rest' (b_jump b')) in *.
  set (ins := RawCall (binding_of rc d) (Tmp q') args) in *.
  set (l := at_inst (fn x) last locals cs (b_label b') (ins::rest') (b_jump b') m fuel) in *.
  fold before in Steps,Pending.
  destruct (PacketAtCall.cut_named raw locate units relocate V providers library provide marks root first Gates i D os a route c how inner parent u x st locals cs _ m fuel b' q' rest' last d n args X Input Ready Indexed State Steps Only Pending Site ltac:(do 3 eexists; reflexivity)) as (AtCall & CallReplay & Reached & xs & Cut).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  fold files A md in Plan,Ctx.
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x).
    unfold function_placement. now rewrite Plan,Ctx. }
  pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (_ & _ & Channel).
  assert (Home : dynamic_home (placement_of x) rc d).
  { pose proof (import_destination_spec _ _ Dest) as H. destruct d as [|[|] dst|]; contradiction || exact H. }
  rewrite <- Pm in Home,Aux.
  assert (Laws : local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w).
  { intro Has.
    destruct (View i) as [High Stable]. split; [exact (High (ex_intro _ _ (conj Member Has)))|exact (Stable (ex_intro _ _ (conj Member Has)))]. }
  refine (PacketBoth.run raw locate units relocate V providers library provide marks root first Gates Checks (Runtime os x On) evidence Reports OrdinaryExit Linked Services i D os a route
    c inner l call j lw sig x aux _ ord eb off op idx d p size cells need results parent before u (lowered x) xs
    Listing Policy Called Cut _ Trace Reached Laws Facts Anchor Program Ready AtCall CallReplay Outside Origin State Back Roots _ Live Member Older Path Steps
    eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home Act Dec eq_refl
    Pin Diff Owner eq_refl Built X On Family Code Free Placed Unique Inside Slot Aux Machine Exit Suffix _).
  - intro Ordinary. destruct loader; [|exact I]. exact (ColdPointerCut.sent extra raw V providers i D how c l call xs Facts Reached Cut Ordinary).
  - destruct Control as (_ & Empty & Neg & _). split; [reflexivity|]. split; [exact Empty|]. split; [exact Neg|intros; discriminate].
  - intros store mem. split; [exact (proj1 (Window store mem))|exists x; exact (proj2 (Window store mem))].
Qed.
Theorem instruction :
  PacketPointer.instruction (extra:=extra) (arms:=arms) raw locate units relocate V providers marks root first Linked Services i D PacketPointer.cross.
Proof.
  unfold PacketPointer.instruction.
  refine (instruction_by (loader:=None) (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ Old) (or_introl Old) _ (PushPlan.actual (extra:=extra) raw V providers)
    I (SendCut.ordinary_return raw V providers _ (fun _ _ _ _ _ _ proof => proof)) _ _ _).
  intros os x On. destruct Old as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Need) & _).
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & Runtime & _). now apply PointerRuntime.legacy.
Qed.
End Run.

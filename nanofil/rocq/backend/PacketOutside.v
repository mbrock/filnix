(** An outside function has no compiled body in this image. The library
    row supplies an adapter only when the signature test misses. *)
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64File Amd64Labels
  Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack SelectCall
  SelectDriver SelectRuntime SelectInv SelectFragment OpenLocated SelectImportLane SelectRouting
  SelectCrossEdge FunctionImage ImageViews Text SelectReturn SelectAccessStep SelectTrack SelectLayout
  SelectCopy SelectLiveness SelectFamilies SelectWindows LocatedTyped SelectDirect SelectReservation.
From Backend Require DirectManifest NextChoice JointFamilies JointInvariant LibraryOffer
  SelectDynamicForm PointerItem Indirect PacketPointer PacketAtCall PacketOutsideRun OutsideRow.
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
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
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
Let E := LinkedIR.E_link_roots extra L.
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem outside : PacketPointer.instruction (extra:=extra) (arms:=arms) raw locate units relocate V providers marks root first Linked Services i D PacketPointer.outside.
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
  destruct (PacketAtCall.cut raw locate units relocate V providers library provide marks root first Gates i D os a route c how priv parent u x st locals cs pt m fuel b' q' rest' last d n args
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
  unfold Indirect.outside in Service. rewrite Act,Dec in Service.
  destruct (Service n lw OutsideN) as (g & arm & generic & key & _ & Route & Row).
  unfold OutsideRow.route in Route. destruct (Z.eqb_spec sig (OutsideRow.object_tag (at_file V i) n)) as [Same|Miss]; [discriminate|].
  destruct arm.
  refine (PacketOutsideRun.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D (how:=how) os a route
    c priv l call g generic key lw sig x aux _ ord eb off op idx d p size cells need results parent before u (lowered x) xs
    Listing Policy Called Cut Trace Reached Laws Facts Anchor Program Ready AtCall CallReplay Outside Origin State Back Roots _ Live Member Older Path Steps
    eq_refl eq_refl eq_refl eq_refl _ ltac:(intros; discriminate) Only Pending Pair Plan Ctx Framed Depth Home Act Dec eq_refl
    Pin NoLink (Row D) (not_eq_sym Miss) eq_refl Built X On Code Free Placed Unique Inside Slot Aux Machine Exit).
  - destruct Control as (_ & Empty & Neg & _). split; [reflexivity|]. split; [exact Empty|]. split; [exact Neg|intros; discriminate].
  - destruct At as (block & pre & group & post & Block & Alloc & Align & Prefix & Pick & Point & _).
    cbn [before lc_frame lf_at]. rewrite Point. intros; discriminate.
Qed.
End Run.

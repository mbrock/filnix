(** The current checker rejects local allocations and copies of unpinned
    imports. For programs that pass both checks, the new theorem requires
    no extra promises from the caller.

    To find out which calls the machine made, we rely on the original
    safety proof. This is not an independent proof of safety. If we
    relax either check, this argument stops working and we must apply
    [NativeDirect.safe] directly. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Gimso SelectRep SelectRuntime SelectTerms
  SelectCrossEdge SelectImport FunctionImage ImageViews ImageExtended.
From Backend Require SelectReturn ImageAdmission DirectResources DirectManifest DirectNarrow
  DirectUpgrade NativeDirect LibrarySafety BufferedOrigin.

Section Direct.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable start : id.
Variable first : function_call.
Variable sites : world -> id -> function_call -> Prop.

(** The selector needs to know how the machine reached the function.
    The original proof gives it a call sequence for that execution. *)
Theorem checked : (forall i, built (files i)) -> (forall i, ge_free (env (raw i)) = free_res) ->
  placed files locate units relocate -> image_linked files locate units relocate ->
  DirectManifest.providers_ok raw units V providers = true -> DirectResources.inventory raw V providers first = true ->
  DirectResources.resources_for raw units V providers locate relocate start first sites ->
  ImageAdmission.entry_with files sites (at_file V start) start first -> ready (at_file V start) (program (files start)) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  LibrarySafety.cursors raw units V providers locate relocate start first sites ->
  DirectNarrow.checked raw V providers = true -> safe_extended files locate units relocate V L start first.
Proof.
  intros Good Free Place Linked Ok Inv Resources Entry Fixed Outside Start Narrow.
  pose proof (LibrarySafety.safe_by raw units V providers locate relocate start first sites
    Good Free Place Linked Ok Inv Resources Entry Fixed Outside Start) as Safe.
  pose proof (DirectUpgrade.backward files locate units relocate V L start first (fun _ i _ _ _ _ _ _ _ => Good i) (ImageExtended.ready_agreement _ _ _ Fixed) Safe) as Old.
  destruct Resources as (Space & Maps & Dynamic).
  refine (NativeDirect.safe files locate units relocate V L start first (fun _ => true) sites _
    (fun i _ => Good i) (DirectManifest.environments raw V providers Good Free) Place Linked Space Maps _
    (DirectResources.entry raw V providers first Inv) Entry Fixed Outside _ _ _
    (DirectUpgrade.laws raw V providers Narrow) (DirectUpgrade.no_cold raw V providers Narrow _) _).
  - split; [reflexivity|]. intros i _. split; intros; reflexivity.
  - intros i n b Row. change (DirectManifest.imports_at raw V providers i n = Some b) in Row.
    unfold DirectManifest.imports_at,DirectManifest.binding_at in Row. destruct (find_fn _ _); [discriminate|].
    destruct (DirectManifest.owner _ _); [|discriminate]. destruct (fast_object _ _) as [[tag x]|]; [|discriminate].
    destruct (find_fn _ _) as [[f|]|]; try discriminate. injection Row as <-. exists tag,x. now split.
  - intros i D c p _ Here Called. exact (Start i D c p Here (proj2 (Old i D c BufferedOrigin.ordinary Called))).
  - intros i D c _ _ _ _. exact (DirectManifest.owned_route raw units V providers locate relocate Linked Ok i D c).
  - intros i D c Called Lower.
    exact (proj2 (proj2 (Dynamic i D c (proj2 (Old i D c BufferedOrigin.ordinary Called)) Lower))).
  - intros i D origin site b xs m p u F thread B symbol j q _ _ _ _ _ _ [Found _] _ _.
    exact (DirectUpgrade.entries raw V providers Good Narrow first _ _ j b xs m u _ Found).
Qed.
End Direct.

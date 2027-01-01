(** A converted variadic function can call a fixed function in its own
    file. We check the bodies that these calls name so that each child
    can resume after an instruction or a library [[thunk]]. An unrelated
    function in the same file need not pass this check. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended
  SelectDriver Located.
From Backend Require DirectManifest NextChoice BufferedOrigin PointerRuntime DirectGrants Ownership
  PointerPlan Joint JointFamilies JointInvariant Push SendCut FixedActivation PointerBinding SharedExit
  RemoteActual RemoteJoint RemoteVariadic MissEntry LibraryOffer RemoteDispatchMiss PortableCrossing
  RemoteWide RemoteThunk Regs Amd64Compiled BufferedInvoke PacketRoot.
Import ListNotations.

Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let finish := JointInvariant.finish (extra:=extra) raw locate V providers first.
Let why := explains_extended_roots (extra:=extra) files locate units relocate V L start first.

Definition targets md := flat_map (fun x => if variadic_func (fn x) then
  match BufferedInvoke.resolved md x with Some g => [fn_name g] | None => [] end
  else []) (items md).
Definition supported j x := variadic_func (fn x) || RemoteWide.child_with_stores x ||
  RemoteThunk.accepts raw locate units relocate V providers j library marks x.
Definition check j := let md := program (files j) in let names := targets md in
  forallb (fun x => negb (existsb (name_eqb (fn_name (fn x))) names) || supported j x) (items md).

(** Checking every fixed body also suffices when the file is small. *)
Lemma all_bodies j : forallb (supported j) (items (program (files j))) = true -> check j = true.
Proof.
  intro All. unfold check. apply forallb_forall. intros x X.
  apply orb_true_iff. right. exact (proj1 (forallb_forall _ _) All x X).
Qed.

Hypothesis Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Local : PointerPlan.named_only (JointFamilies.local arms).
Variable read : Z -> option Z.
Hypothesis Initial : FixedActivation.admission (at_file V start) (files start) first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Hypothesis Body : forall rest i D c how p, PointerBinding.valid c how -> entry i D c how -> finish rest i D c how ->
  label_pc (code (files i)) (call_label c) = Some p ->
  RemoteJoint.body (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared rest i D c how p (call_machine c).
Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.

(** The item at the current program counter belongs to the active
    function. The direct call put a fixed function in that frame, so
    the scan cannot have skipped its instructions. *)
Theorem nested j os d child site ys K ro words rc :
  check j = true -> Amd64Compiled.force_pieces (Regs.module_code_allocated (program (files j))) = Some os ->
  entry j d child (BufferedOrigin.packet ys (call_arguments child)) ->
  MissEntry.entry (active_world V j d) (program (files j)) child K ro site ys words rc ->
  RemoteDispatchMiss.nested (extra:=extra) raw locate units relocate V providers start first arms Linked Services j d child ys site os.
Proof.
  intros Check Built Entry Miss a m Listing Policy.
  pose proof Named as (_ & _ & _ & _ & _ & _ & All & _).
  pose proof (proj1 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) All j (Ownership.full _ j)))) as Inventory.
  refine (RemoteThunk.remaining (extra:=extra) (arms:=arms) raw locate units relocate V providers j d child ys site library start first
    (RemoteActual.actual (extra:=extra) raw locate relocate V providers shared) Linked Services
    (SendCut.named_image raw V providers _ _ _ _ _ _ _ _ Named) provide marks Supply Inventory
    K ro words rc os a m Entry Miss Built Listing Policy _).
  intros x l p u (X & Fn & _) _ _ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & base & Anchor & _ & Direct) Other Thunk.
  destruct Direct as (lf & pd & pl & ctx & _ & Parent & _ & _ & Fixed & (y & Y & Caller & Target) & _).
  destruct Anchor as (plan & addr & resume & _ & _ & _ & _ & Return & _).
  pose proof (proj1 (andb_true_iff _ _) (proj1 Return)) as [Var _].
  assert (Hit : existsb (name_eqb (fn_name (fn x))) (targets (program (files j))) = true).
  { apply existsb_exists. exists (fn_name (fn x)). split.
    - unfold targets. apply in_flat_map. exists y. split; [exact Y|].
      fold owner files in Target. rewrite Caller,Parent,Var,Target,Fn. now left.
    - apply term_eqb_refl. }
  rewrite Fn in Fixed. unfold check in Check. pose proof (proj1 (forallb_forall _ _) Check x X) as Row.
  cbv beta in Row. unfold supported in Row. rewrite Hit,Fixed,Other,Thunk in Row. discriminate.
Qed.

(** The loader checks the crossing and the destination file checks
    its fixed bodies. Neither check needs to predict which instruction
    the child will reach. *)
Theorem scanned log rest i p u j q v D c how :
  check j = true -> PortableCrossing.loader raw locate units relocate V providers library read ptr = true ->
  (forall k, RemoteVariadic.stable V read k) ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  why log rest i i D c how -> inv rest i i D c how p u ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof.
  intros Check Load Stable Runtime Cross Why Inv.
  refine (PortableCrossing.scanned (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Named Local read Initial Linked Services Body Grants Supply log rest i p u j q v D c how Load Stable Runtime Cross Why Inv _).
  intros os Built d child bound receive site ys K ro words rc _ -> Entry Miss.
  exact (nested j os d child site ys K ro words rc Check Built Entry Miss).
Qed.
End Image.

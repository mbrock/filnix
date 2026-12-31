(** The checked image determines how the callee starts. A matching
    tag selects the fast entry. Otherwise the adapter either accepts
    the packet or reports that it has too few arguments. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice BufferedOrigin BufferedEvent NativeEntry LinkedRows SelectReturn
  DirectEntry DirectGrants Ownership StackWindow EntryCarry JointFamilies FixedActivation JointInvariant
  PointerTarget PointerReady FastEvent FixedSender Indirect PacketRoot.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
From Backend Require PointerForeign PointerLeave PointerPacket PointerDestination FromMiss LibraryOffer PointerRefusal PointerChild Refusal.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable arms : JointFamilies.tests count.
Let ptr := JointFamilies.ptr arms.
Lemma handlers : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  JointFamilies.Select (extra:=extra) raw locate units relocate V providers start first Linked Services ptr ->
  JointFamilies.Foreign (extra:=extra) raw locate units relocate V providers start first Linked Services ptr.
Proof.
  intros Gates Select log i p u j q v rest D c how l Cross Why Inv At Window.
  pose proof (JointFamilies.bindings arms raw locate units relocate V providers library provide marks start first Gates) as Binding.
  destruct Gates as (Good & _ & Envs & _ & Laws & _ & Check & ([Pass _] & Local & _ & _ & Need) & _).
  pose proof Window as (os & x & off & _ & _ & Test & _).
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x Test)))) as (T & Runtime & _).
  refine (PointerForeign.handlers (extra:=extra) raw locate units relocate V providers start first Binding Good Laws Check Runtime ptr Linked Services Select Envs _ _
    log i p u j q v rest D c how l Cross Why Inv At Window).
  { intros i0 p0 u0 j0 q0 D0 c0 how0 receive Entry (d & a & s & cfg & F & Ask & Trap & _).
    pose proof Entry as (_ & _ & _ & Honest & _).
    pose proof (PointerChild.sender raw locate units relocate V providers start first Binding _ _ _ _ Entry) as Ready.
    apply Refusal.only_short in Trap as [Short _].
    pose proof (PointerRefusal.short raw units V providers locate relocate library provide marks ptr (JointFamilies.local arms)
      (JointFamilies.abort arms) Local Pass Need Good Linked Services _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Honest Ready Short) as Path.
    destruct Ask as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & Raw & _). now rewrite Raw in Path. }
  intros log0 i0 p0 u0 j0 q0 v0 rest0 D0 c0 how0 Move Parent Entry _.
  refine (PointerLeave.push (extra:=extra) raw locate units relocate V providers start first ptr Linked Services Select Envs _ _ _ _ _ _ _ _ _ _ _ Move Parent Entry _).
  intros d child bound receive (a & s & cfg & F & ys & words & fr & Ask & Conv & -> & -> & Frame & _) Account Called.
  pose proof Entry as (_ & _ & _ & Honest & _).
  destruct (PointerDestination.destination (extra:=extra) raw units V providers locate relocate library provide marks ptr (JointFamilies.local arms) (JointFamilies.abort arms)
    Local Pass Need i0 p0 u0 j0 q0 D0 c0 how0 d a s cfg F ys Ask Honest (FromMiss.enough _ _ _ _ _ _ Conv)) as (Fixed & Target & Fits).
  rewrite Fixed in Account,Called |- *. split.
  - pose proof Ask as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & Label & _ & Raw & _).
    subst a. unfold BufferedOrigin.fixed_buffer,BufferEntry.buffer,PacketRoot.adapter.
    cbn [BufferedOrigin.with_arguments call_function call_label] in Fixed |- *. now rewrite Fixed,Label,String.eqb_refl.
  - exact (PointerPacket.packet (extra:=extra) raw locate units relocate V providers start first Binding Good Laws Check Runtime
      i0 j0 D0 d c0 how0 p0 u0 q0 a s cfg F ys words fr Entry Ask Fixed Conv Frame Account Called Target Fits).
Qed.
End Image.

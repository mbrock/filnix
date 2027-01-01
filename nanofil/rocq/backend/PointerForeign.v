(** A machine call can have several explanations in the linked
    history. The instruction and the checked function object rule out
    named calls and getters at a pointer dispatch. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require PointerRuntime.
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
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let called := NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first.
Hypothesis PlainBinding : JointFamilies.binding_ok (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Good : forall i, built (files i).
Hypothesis Laws : forall i, view_laws files V i.
Hypothesis Check : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.
Hypothesis Runtime : PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first.
From Backend Require Import Amd64Procedure.
From Backend Require Push HitCursor HitMachine Hit HitReturn JointReceipt ViewTransport SharedExit SelectFileExit ExitHistory.
Import ListNotations.
Variable ptr : JointInvariant.test count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := JointInvariant.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services.
Hypothesis Select : JointInvariant.select (extra:=extra) ptr raw locate units relocate V providers start first Linked Services.
Hypothesis Envs : LinkedRows.environments L.
From Backend Require PointerChild PointerVisit PointerPath ImageSeparation Refusal GenericMiss SelectIndirectLink.
Local Open Scope string_scope.
Hypothesis Short : forall i p u j q D c how receive,
  entry i D c how -> Refusal.refused_roots files locate relocate V L extra i p u j q D c how receive ->
  PointerPath.path files locate relocate j c q (push_address u (address_of (addr (files i)) (S p))).
Hypothesis Miss : forall log i p u j q v rest D c how,
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> entry i D c how ->
  JointInvariant.window ptr raw locate V providers i j q p SelectIndirectLink.generic_line u ->
  Push.missed (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Lemma handlers : JointFamilies.Foreign (extra:=extra) raw locate units relocate V providers start first Linked Services ptr.
Proof.
  intros log i p u j q v rest D c how l Cross Why [(_ & _ & Entry & _)|[Bad _]] At Window; [|contradiction].
  pose proof Window as (os & x & off & _ & _ & _ & _ & _ & _ & Room & Unique & Kind).
  assert (Line : l = fast_line \/ l = SelectIndirectLink.generic_line) by tauto.
  unfold Push.handlers. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - intros s b xs m F t d n child _ (_ & _ & _ & _ & _ & _ & E & _). rewrite At in E. destruct Line as [->| ->]; discriminate.
  - intros s b xs m F t d child [[_ [E [[out Jump] _]]] _]. rewrite At in E.
    destruct Kind as [(_ & _ & Next)|[-> _]]; [exfalso; exact (Next out Jump)|discriminate].
  - intros s b xs m F t d r child (Row & Fast & _ & Pin & _ & _ & _ & E & _) _ _ (_ & _ & _ & Label & Pc).
    destruct Kind as [[-> _]|[_ Away]]; [rewrite At in E; discriminate|exfalso;exact (Away _ _ Row Pin Fast Label Pc)].
  - intros n receive a _ E Form. rewrite At in E. injection E as <-. destruct Line as [->| ->]; discriminate Form.
  - destruct Kind as [(_ & Tag & _)|[-> _]].
    + exact (PointerChild.push (extra:=extra) raw locate units relocate V providers start first PlainBinding Good Laws Check Runtime ptr Linked Services Select Envs log i p u j q v rest D c how Cross Why Entry Room Unique Tag).
    + intros d child receive Event. destruct (ImageSeparation.fast_lines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Event) as [E _]. rewrite At in E. discriminate.
  - destruct Line as [->| ->]; [|exact (Miss _ _ _ _ _ _ _ _ _ _ _ Cross Why Entry Window)].
    intros d child bound receive (a & s & cfg & F & ys & words & fr & [E _] & _). rewrite At in E. discriminate.
  - intros receive Event. pose proof Event as (d & a & s & cfg & F & (E & _ & Route & _) & _).
    rewrite At in E. injection E as ->.
    destruct Cross as (_ & _ & _ & op & suf & args & h & Here & Step). rewrite At in Here. injection Here as <- <- <-.
    change (step files locate relocate i p h SelectIndirectLink.generic_line u = Some (next j q (Some (into i p u j q)),v)) in Step.
    change (foreign files locate relocate i SelectIndirectLink.generic_line u = Some (j,q)) in Route.
    unfold step in Step. rewrite Route in Step. unfold enter_local in Step. destruct (_ && _)%bool; [|discriminate]. injection Step as <-.
    right. split.
    + unfold foreign in Route. destruct (destination _ _ _ _ _ _) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|]. congruence.
    + pose proof Event as (d' & a' & s' & z & F' & (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & Reach & _) & _).
      eapply PointerVisit.visit; [exact (Short _ _ _ _ _ _ _ _ _ Entry Event)|exact Reach].
  - intros d child receive Out. exfalso. destruct Kind as [(-> & _ & Next)|[-> Away]].
    + eapply ImageSeparation.outgoing_not_fast; eassumption.
    + inversion Out; subst; cbn zeta in *.
      * match goal with H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & _ & _ & _ & _ & _ & E & _) end. discriminate (eq_trans (eq_sym E) At).
      * match goal with H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & E & _) end. discriminate (eq_trans (eq_sym E) At).
      * match goal with H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, R : generic_route _ _ _ _ _ _ |- _ =>
          destruct H as (Row & Fast & _ & Pin & _); destruct R as (_ & _ & _ & Label & Pc); exact (Away _ _ Row Pin Fast Label Pc) end.
  - intros n receive _ E. rewrite At in E. destruct Line as [->| ->]; discriminate.
Qed.
End Image.

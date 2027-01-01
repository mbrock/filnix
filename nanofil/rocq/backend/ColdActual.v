(** Two callers can send the same packet from different instructions.
    The suspended [[frame]] and both bindings determine which accounts
    the adapter must answer. Each account keeps its own call site. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectContext SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdLinked RemoteActual DirectManifest NextChoice GenericMiss JointInvariant StackWindow BufferedOrigin
  SelectReturn LinkedIR LinkedRows ConvertedDelivery Receipt MissEntry SelectCrossMap PacketRoot
  RemoteReceipt RemoteActivation PushPlan SharedExit Spine BufferEntry Amd64StaticUsesLines.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := ColdLinked.framed extra L.
Let reason c := Returned (SelectReturn.caller_pc (call_machine c)).
Variable fallback : id -> footprint -> function_call -> FileCall.exit_contract.
Definition at_label j d child bound site : FileCall.exit_contract :=
  match bound with
  | BufferedOrigin.ordinary => fallback j d child
  | BufferedOrigin.packet _ _ => if PacketRoot.adapter child
      then ConvertedDelivery.returned E (active_world V j d) (env (files j)) site
      else fallback j d child
  end.
Definition actual frame prev (j caller:id) d child bound v := caller = j ->
  match bound with
  | BufferedOrigin.ordinary => exists o m, fallback j d child child (reason child) v o m
  | BufferedOrigin.packet _ _ => if PacketRoot.adapter child then
      (exists site, RemoteActual.origin (extra:=extra) raw locate relocate V providers frame prev j d child bound site) /\
      forall site, RemoteActual.origin (extra:=extra) raw locate relocate V providers frame prev j d child bound site ->
        exists o m, at_label j d child bound site child (reason child) v o m
    else exists o m, fallback j d child child (reason child) v o m
  end.
End Image.

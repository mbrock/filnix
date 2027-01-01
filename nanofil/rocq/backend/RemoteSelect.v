(** A fixed packet keeps its ordinary exit even when its private body
    makes a call through a variadic adapter. The nested call uses its
    own receipt, so we start the body with the portable policy. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler
  Gimso SelectTerms SelectRuntime SelectCrossEdge SelectRouting FunctionImage ImageViews ImageExtended.
From Backend Require JointFamilies JointInvariant JointPolicy NextChoice DirectManifest Joint DirectGrants
  LibraryOffer SharedExit RemoteConsumer RemoteFixed BufferedBridge BufferedRestart BufferedOrigin
  BufferedComplete SendCut JointCallProof Push PushPlan GenericMiss NativeEntry LinkedRows.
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
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let ptr := JointFamilies.ptr arms.
Let portable := RemoteConsumer.portable (extra:=extra) raw V providers.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let cur i D c := JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services
  portable (SharedExit.at_label (extra:=extra) raw V providers i D c) i D c.
Hypothesis Checks : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.
Hypothesis Dynamic : BufferedRestart.dynamic (extra:=extra) (arms:=arms) raw locate units relocate V providers start first Linked Services portable.

(** The named packet uses a generic instruction, but the provider
    enters with ordinary arguments. Its return therefore supplies
    the same exit as a direct call. *)
Theorem external : BufferedRestart.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Linked Services portable.
Proof.
  refine (BufferedComplete.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Linked Services portable Checks _ _).
  - intros frame prev j d child t Reply. exact (Reply (fun _ => eq_refl)).
  - intros i D how c p n u accept. apply (RemoteConsumer.unchanged (extra:=extra) raw locate units relocate V providers start first arms i D how c p).
    discriminate.
Qed.

Theorem select i D c how p : BufferedOrigin.fixed_buffer c = true -> entry i D c how ->
  label_pc (code (files i)) (call_label c) = Some p -> cur i D c how p (call_machine c).
Proof.
  pose proof Checks as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _ & _ & _ & Free).
  refine (BufferedBridge.select (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Linked Services portable i D c how p Good Pass Grants Supply _).
  exact (BufferedRestart.assemble (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Linked Services portable Good Pass Supply Free (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks) Dynamic external).
Qed.

(** The caller supplies activation for this particular crossing.
    The body starts at the label that the processor reached. *)
Theorem fixed log i p u j q v rest D c how d child bound receive :
  let stack := (Suspend i (S p) D c receive,how)::rest in
  LinkedRows.environments L ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> entry i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  (NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first j d child bound -> entry j d child bound) ->
  PushPlan.body_point raw locate relocate V providers first stack j child bound q v /\
  entry j d child bound /\ JointInvariant.finish (extra:=extra) raw locate V providers first stack j d child bound /\ cur j d child bound q v.
Proof.
  intros stack Envs Cross Parent Entry Event Account On Activate.
  exact (RemoteFixed.fixed (extra:=extra) raw locate units relocate V providers start first ptr Linked Services Envs
    log i p u j q v rest D c how d child bound receive Cross Parent Entry Event Account On Activate (select j d child bound q On)).
Qed.
End Image.

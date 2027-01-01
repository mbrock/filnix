(** A loaded table gives the caller one more obligation. The caller
    must justify the arguments of the child it chooses, even when a
    different call could explain the same machine registers. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Values.
From Backend Require Import Asm Amd64Machine SelectTerms SelectRuntime SelectCrossEdge
  FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin ColdActual ColdEntry ColdHistory ColdLinked ColdProduce ColdRequest
  DirectManifest ImageHistory ImagePolicy JointInvariant LinkedIR NextChoice Push Rows SendCut
  SharedExit StackWindow ThroughPacket.
Import ListNotations.

Lemma erase loader extra L : LinkedIR.includes (Rows.effect loader extra L) (LinkedIR.E_link_roots extra L).
Proof. destruct loader; [apply ColdLinked.linked|intros ge s xs m o t H; exact H]. Qed.

Lemma close loader extra L : ThroughPacket.closes L (Rows.effect loader extra L).
Proof. destruct loader; [exact (ColdProduce.compiled extra L)|exact (LinkedIR.compiled_return_roots extra L)]. Qed.

Section Image.
Context {extra : list ptr} {count : nat} {loader : option ColdRequest.snapshot}.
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
Let E := ColdLinked.framed extra L.
Let shared i D c := SharedExit.at_label_by (Gimso.ir_runs E) E (active_world V i D) (env (files i)) c.
Variable evidence : @SendCut.evidence count.
Definition reports := match loader with
  | None => True
  | Some _ => LinkedRows.environments L /\ evidence = ColdActual.actual (extra:=extra) raw locate relocate V providers shared
  end.
Definition sent i how c site xs m := match loader with
  | None => True
  | Some _ => ColdEntry.sent extra raw V providers i how c site xs m
  end.
Definition pass i D c how j who d child bound := match loader with
  | None => True
  | Some _ => ColdHistory.pass (extra:=extra) raw V providers i D c how j who d child bound
  end.
Let why := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Definition offer i D j q how c p (x:line) u (accept:machine -> Prop) :=
  forall log rest v, Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  nth_error (code (files i)) p = Some x -> why log rest i i D c how ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  exists receive who d child bound, let frame := Suspend i (S p) D c receive in
    why (into i p u j q::log) ((frame,how)::rest) j who d child bound /\ pass i D c how j who d child bound /\
    forall t, receive t -> evidence frame how j who d child bound t -> StackWindow.full (BufferedOrigin.lender first) t ->
      ImageHistory.replay files locate relocate i p u i (S p) t -> accept t.
End Image.

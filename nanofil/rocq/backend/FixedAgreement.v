(** A fast root cannot reach a fixed function's public adapter while
    the checker excludes signature misses. A return must recover this
    fact about the suspended caller, even after a [[getter]] visit. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageExtended.
From Backend Require BufferedOrigin BufferedEvent FastEvent GenericMiss NativeEntry ImageViews.
From Backend Require FixedActivation.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Agreement.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (units : Fin.t count -> nat) (relocate : Fin.t count -> string -> option Z)
  (V : @ImageViews.views count) (L : LinkedIR.links) (start : Fin.t count) (first : function_call).
Local Abbreviation explains := (explains_extended_roots (extra:=extra) files locate units relocate V L start first).
Hypothesis Good : forall i, built (files i).
Hypothesis Root : agrees first.
Hypothesis NoMiss : forall i p u j q D o how d c bound receive,
  ~ GenericMiss.miss_roots files locate relocate V L extra i p u j q D o how d c bound receive.

(** Direct calls and thunks name the fast symbol. Named packet calls
    select variadic providers. Only a miss could select a fixed adapter. *)
Lemma history log rest i caller D c how : explains log rest i caller D c how ->
  agrees c /\ Forall (fun frame => agrees (parent (fst frame))) rest.
Proof.
  induction 1; cbn zeta in *.
  1: split; [exact Root|constructor].
  all: destruct IHexplains_extended_roots as [Prev Saved].
  all: try solve [now apply Forall_cons_iff in Saved].
  all: split; [|constructor; assumption]; try exact Prev.
  - destruct H1 as (_ & _ & _ & _ & _ & (sig & Sig & _ & Name) & _). eapply fixed_child; eassumption.
  - destruct H0 as [[(_ & _ & _ & _ & _ & _ & _ & _ & _ & (sig & Sig & Name) & _) _] _].
    eapply fixed_child; eassumption.
  - eapply packet_child; [apply Good|eassumption|eassumption].
  - destruct H0 as [i D origin how p u j q site b xs ys m F thread d A B w k child Route Ask].
    destruct Ask as (_ & _ & _ & _ & _ & _ & _ & (tag & Sig & Name & _) & _).
    eapply fixed_child; eassumption.
  - exfalso. eapply NoMiss. exact H0.
  - destruct H0; cbn zeta in *.
    + match goal with R : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct R as (_ & _ & _ & _ & _ & (sig & Sig & _ & Name) & _) end. eapply fixed_child; eassumption.
    + match goal with R : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct R as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & (sig & Sig & Name) & _) & _) end.
      eapply fixed_child; eassumption.
    + eapply packet_child; [apply Good|eassumption|eassumption].
Qed.

Lemma called i D c how : NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  BufferedOrigin.fixed_buffer c = false.
Proof.
  intros (log & rest & p & _ & _ & Why). pose proof (proj1 (history _ _ _ _ _ _ _ Why)) as Eq.
  unfold BufferedOrigin.fixed_buffer, agrees in *. rewrite Eq. now destruct (PacketRoot.adapter c).
Qed.
End Agreement.
End PrivateRoots.

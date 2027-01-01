(** A call through a pointer can convert the argument words before
    the child reads them. The loader must follow the original words
    at the caller's instruction, before the conversion. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Term Values Semantics ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageViews
  Located OpenLocated SelectDriver.
From Backend Require BufferedOrigin ColdEntry ColdLinked DirectManifest FixedSender
  NextChoice PointerCut SelectImport.

Section Image.
Context {count : nat} (extra : list ptr) (raw : Fin.t count -> file) (V : @views count)
  (providers : list (name * Fin.t count)) (i : Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let md := program (files i).
Let ge := env (files i).
Let E := ColdLinked.framed extra L.

(** The ordinary liveness proof uses a weaker history. Project each
    import without changing its arguments, result or output memory. *)
Lemma forget c l : open_reached E md ge c l ->
  open_reached (LinkedIR.E_link_roots extra L) md ge c l.
Proof.
  intros (fuel & initial & first & Neg & Start & Path).
  exists fuel,initial,first. split; [exact Neg|]. split; [exact Start|].
  clear Start. induction Path.
  - apply rt_step. destruct H; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|eapply ColdLinked.linked; eassumption|eassumption..].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** A fixed body ignores the original snapshot in its entry frame.
    Its outgoing call still uses the words from the current frame. *)
Theorem sent D how c l site xs : FixedSender.ready (active_world V i D) md c how ->
  open_reached E md ge c l -> PointerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  is_free_name (site_name site) = false -> ColdEntry.sent extra raw V providers i how c site xs (lc_mem l).
Proof.
  intros Facts (fuel & initial & first & Neg & (fr & st & Frame & Load & _ & Eq) & Path)
    (_ & Site & Args & _) Ordinary.
  exists l. split.
  - exists first. split; [|exact Path]. exists fr,st,fuel.
    split; [exact Neg|]. split; [|exact (conj Load Eq)].
    destruct how as [|ys raw0]; [exact Frame|].
    destruct Facts as [_ (_ & site1 & xs1 & (_ & Nonvar & _) & -> & _)].
    cbn [BufferedOrigin.entry_frame]. unfold call_frame,packet_frame in *. now rewrite Nonvar in Frame |- *.
  - split; [right; apply SelectImport.ordinary_site; now split|now split].
Qed.
End Image.

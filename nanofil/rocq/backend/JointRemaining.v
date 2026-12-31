(** A call across files pushes a return address and suspends the caller.
    A direct override starts a new function at the resolved label. A
    buffered caller can make the same call or send a named packet.
    Both callers can also visit a [[getter]] in another file. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice Push BufferedOrigin BufferedEvent UniqueCheck NativeEntry
  LinkedRows SelectReturn.
From Backend Require JointFamilies JointInvariant JointVisits DirectChild PacketStep LibraryOffer.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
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
Let inv := JointInvariant.inv (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services.
Hypothesis Gates : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first.
Hypothesis Select : JointFamilies.Select (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms).
Hypothesis Return : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Packet : JointFamilies.PReturn (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Get : JointFamilies.GetVisit (extra:=extra) raw locate units relocate V providers start first.
Theorem remaining : JointFamilies.Remaining (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms).
Proof.
  intros log i p u j q v rest D c how Cross Why Here line NamedLine Named.
  pose proof Gates as (Good & Place & Envs & _ & Laws & _ & Check & _ & _ & _ & Runtime & _).
  pose proof (JointFamilies.bindings arms _ _ _ _ _ _ _ _ _ _ _ Gates) as PlainBinding.
  destruct (JointVisits.visits (extra:=extra) raw locate units relocate V providers start first Linked Services Good Get
    log i p u j q v rest D c how Cross Here line NamedLine Named) as [Room Done].
  pose proof Here as [(_ & _ & Entry & _)|[Bad _]]; [|contradiction].
  pose proof Cross as (Run & _ & _ & op & suf & args & h & At & Step).
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  set (A := files i). set (B := files j). set (w := active_world V i D). set (k := address_of (addr A) (S p)).
  assert (Public : forall site b xs m F thread d name, let child := invoke b xs m u k in
    overrides files units i name j q -> direct_route L A B site b q ->
    (direct_ask w A c site b xs m p u F thread d name \/
      (BufferedOrigin.buffered c = true /\ BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name)) ->
    child_account files V L first extra j child BufferedOrigin.ordinary ->
    inv ((Suspend i (S p) D c (receives_roots L extra A B w d F child k site xs m),how)::rest) j j d child BufferedOrigin.ordinary q v).
  { intros site b xs m F thread d name child Over Route Ask Facts.
    assert (Machine : v = call_machine child).
    { unfold FunctionImage.step in Step. unfold files in Away. rewrite Away in Step. unfold enter_local in Step.
      destruct (_ && _)%bool; [now inversion Step|discriminate]. }
    assert (Called : NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first j d child BufferedOrigin.ordinary).
    { exists (into i p u j q::log),((Suspend i (S p) D c (receives_roots L extra A B w d F child k site xs m),how)::rest),q.
      split; [rewrite <- Machine; exact (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) v Run At Step)|].
      split; [exact (proj2 (proj2 Route))|]. destruct Ask as [Ord|[Buf Ask]].
      - eapply ImageExtended.override_call; eassumption.
      - eapply ImageExtended.buffered_call; [exact Why| |exact Facts]. eapply BufferedEvent.public; eassumption. }
    destruct (DirectChild.direct (extra:=extra) raw locate units relocate V providers start first PlainBinding Good Place Laws Check Runtime
      (JointFamilies.fixed_rows (extra:=extra) arms _ _ _ _ _ _ _ _ _ _ _ Gates)
      i D c how p u j q site b xs m F thread d name Entry Room Over Route Ask Facts Called) as (Pc & Hit & Child).
    change (SelectReturn.caller_pc (call_machine child) = k) in Pc.
    change (locate k = Some (i,S p)) in Hit.
    rewrite Machine. left. split; [reflexivity|]. split.
    - split; [exact I|]. split; [exact Pc|]. exists []. split; [apply begin_at; exact (proj2 (proj2 Route))|constructor].
    - split; [exact Child|]. split; [|exact (Select j d child _ q Child (proj2 (proj2 Route)))].
      intros t Actual. rewrite Pc,Hit. intro Full.
      destruct (Return i D c how j q p u site b xs m F thread d name t Envs Entry Child Over Route Ask Actual Full)
        as (_ & o & last & Delivery & Accepted & Paid).
      do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
      + exists o,last. now split.
      + intro. exact Actual. }
  split.
  - intros site b xs m F thread d name child Over Ask Route Facts. exact (Public site b xs m F thread d name Over Route (or_introl Ask) Facts).
  - split; [|exact Done]. intros d child receive Event Facts. inversion Event; subst.
    + eapply Public; [eassumption|eassumption|right; split; eassumption|exact Facts].
    + destruct Done as (_ & _ & l & Line & Form).
      match goal with H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & Fast & _) end.
      pose proof (eq_trans (eq_sym Line) Fast) as Eq. injection Eq as ->.
      destruct Form as [[s E]|[[s E]|[E _]]]; discriminate.
    + eapply (PacketStep.child (extra:=extra) raw locate units relocate V providers library provide marks start first Gates Packet Linked Services Select
        i D c how log p u j q v rest Cross Why Here); eassumption.
Qed.
End Image.
End PrivateRoots.

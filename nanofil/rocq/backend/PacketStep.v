(** A packet send transfers control to another file. We follow the
    machine step to the child's entry and record how the caller will
    receive a result at its own continuation. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice Push BufferedOrigin BufferedEvent UniqueCheck NativeEntry
  SelectReturn Joint LibraryOffer JointInvariant JointFamilies JointPolicy PacketDriver BufferEntry SelectLibrary.
From Backend Require PacketChild PacketReady LocalExclude SendCut.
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
Variable mark : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let why loader := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Hypothesis Gates : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide mark start first.
Hypothesis Return : JointFamilies.PReturn (extra:=extra) raw locate units relocate V providers start first.

(** The child starts with the return address that the machine pushed.
    The extended history records which caller supplied its arguments. *)
Lemma ordinary_with {loader} (Named : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide mark start first)
    i D c (Plain : BufferedOrigin.fixed_buffer c = false) :
  JointFamilies.PacketRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary.
Proof.
  intros log p u j q v rest site b xs m F thread d r A B w k child receive Cross Why Entry Ask Get Def Route Unique Account.
  destruct Cross as (Run & _ & _ & op & suf & args & h & At & Step).
  destruct Entry as (Called & _ & _ & Honest & _ & Anchor & Frame & Space & _).
  apply (proj1 (StackWindow.physical_space w c Plain)) in Space.
  destruct Named as (Built & _ & _ & _ & Laws & Scan & Check & Pass & _ & Load & Runtime & _).
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  assert (Machine : v = call_machine child).
  { fold owner files in Step. unfold FunctionImage.step in Step. rewrite Away in Step. unfold enter_local in Step.
    destruct (_ && _)%bool; [now inversion Step|discriminate]. }
  pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & _ & Enter & _).
  assert (Pc : SelectReturn.caller_pc (call_machine child) = k) by exact (eq_trans (proj1 Enter) Cont).
  split; [exact Machine|]. split; [exact Pc|].
  assert (Event : SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs m p u F thread d \/
    BufferedEvent.buffered_call_roots (extra:=extra) files locate units V L i p u j q D c BufferedOrigin.ordinary d child receive).
  { destruct (BufferedOrigin.buffered c) eqn:Buf.
    - right. eapply BufferedEvent.named_packet; eassumption.
    - left. now apply BufferedOrigin.generic_ask_fixed in Ask. }
  assert (Next : why loader (into i p u j q::log) ((Suspend i (S p) D c receive,BufferedOrigin.ordinary)::rest) j j d child BufferedOrigin.ordinary).
  { destruct Event as [Fixed|Packet].
    - eapply ImageExtended.generic_call; eassumption.
    - eapply ImageExtended.buffered_call; eassumption. }
  split; [exact Next|].
  assert (Reached : NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child BufferedOrigin.ordinary).
  { do 2 eexists. exists q. split; [rewrite <- Machine; exact (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) v Run At Step)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 Route))))|exact Next]. }
  apply child_facts in Account as [Account Roots].
  destruct (PacketReady.receive raw locate units relocate V providers library provide mark first Pass Scan Built Load Laws Check
    i j D c site b xs m p u F thread d q r Plain Honest Anchor Frame Space Ask Get Def Route Account)
    as (Source & Anchor2 & Frame2 & Space2 & Window & Link).
  split; [exact Reached|]. split; [exact Account|]. split; [exact Source|]. split.
  - apply (Runtime i D c BufferedOrigin.ordinary p u j q d child Frame Called); [|exact Reached].
    right. destruct Event as [Fixed|Packet]; [left|right; now exists receive].
    exists site,b,xs,m,F,thread,r. exact (conj eq_refl (conj Fixed (conj Get (conj Def Route)))).
  - split; [|exact (conj Anchor2 (conj Frame2 (conj Space2 (conj Window (conj (fun _ => Link) Roots)))))].
    change (line_at (addr B) (SelectReturn.caller_pc (call_machine child)) = None). rewrite Pc. exact (proj2 Unique j (proj1 Get)).
Qed.

Definition ordinary := @ordinary_with None.
Lemma push i D c how : JointFamilies.PacketRow (extra:=extra) raw locate units relocate V providers start first i D c how.
Proof.
  intros log p u j q v rest site b xs m F thread d r A B w k child receive Cross Why Entry.
  destruct (BufferedOrigin.fixed_buffer c) eqn:Plain.
  - exact (proj2 (proj2 (JointFamilies.fixed_rows (extra:=extra) arms _ _ _ _ _ _ _ _ _ _ _ Gates i D c how (proj1 Entry) Plain))
      log p u j q v rest site b xs m F thread d r Cross Why Entry).
  - pose proof (JointFamilies.bindings arms _ _ _ _ _ _ _ _ _ _ _ Gates i D c how (proj1 Entry) Plain) as Eq. subst how.
    exact (ordinary (SendCut.named_before (extra:=extra) (arms:=arms) raw V providers _ _ _ _ _ _ _ _
      (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ Gates)) i D c Plain log p u j q v rest site b xs m F thread d r Cross Why Entry).
Qed.

Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Select : JointFamilies.Select (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms).

(** The selected instruction supplies the unique continuation. Another
    copy of the same indirect call could have a shared return address. *)
Theorem child : PacketChild.Child (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services.
Proof.
  intros i D c how log p u j q v rest Cross Why [(_ & _ & Entry & _ & Cur)|[Bad _]]; [|contradiction].
  intros site b xs m F thread d r A B w k inner Ask Get Def Route Account.
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how
    (JointInvariant.policy (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => PacketDriver.result (extra:=extra) raw V providers i D c)
    (JointInvariant.initial raw V providers i c) p u op suf args h j q v Cur At Step)
    as (accept & [[Bad _]|[(_ & _ & Single) _]] & _); [contradiction|].
  pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & Line & _).
  pose proof (eq_trans (eq_sym At) Line) as Same. specialize (Single ltac:(right; congruence)). rename Single into Unique.
  destruct (push i D c how log p u j q v rest site b xs m F thread d r Cross Why Entry Ask Get Def Route Unique Account)
    as (Machine & Pc & _ & Child).
  pose proof (proj2 (proj2 (proj2 (proj2 Route)))) as Label.
  rewrite Machine. left. split; [reflexivity|]. split.
  - split; [exact I|]. split; [exact Pc|]. exists []. split; [apply begin_at; exact Label|constructor].
  - split; [exact Child|]. split; [|exact (Select j d inner _ q Child Label)].
    intros t Actual. change (SelectReturn.caller_pc (call_machine inner) = k) in Pc.
    rewrite Pc. assert (Hit : locate k = Some (i,S p)) by exact (proj1 Unique).
    rewrite Hit. intro Full.
    destruct Gates as (_ & _ & Envs & _ & _ & Scan & _ & Pass & _).
    assert (Event : SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs m p u F thread d \/
      (BufferedOrigin.buffered c = true /\ BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d)).
    { destruct (BufferedOrigin.buffered c) eqn:Buf; [now right|]. left.
      pose proof (LocalExclude.ordinary _ _ _ _ (proj1 (proj1 (proj2 (proj2 Entry)))) Buf) as Eq. subst how.
      now apply BufferedOrigin.generic_ask_fixed in Ask. }
    destruct (Return i D c how j q p u site b xs m F thread d r t Envs Scan Entry Child Get Def Route Event Actual Full)
      as (_ & o & last & Delivery & Accepted & Paid).
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
    + exists o,last. now split.
    + intro. exact Actual.
Qed.

(** A fixed caller uses the same entry rule. The checker excludes the
    raw dispatch that could have produced a signature miss. *)
Theorem entries : JointFamilies.Entries (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms).
Proof.
  intros i D c how log p u j q v rest Cross Why Here line At Form. split.
  - intros site b xs m F thread d r inner Ask Get Def Route Account.
    pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ready & _) & _).
    pose proof Here as [(_ & _ & (_ & _ & Source & _) & _)|[Bad _]]; [|contradiction].
    pose proof (LocalExclude.ordinary _ _ _ _ (proj1 Source) (BufferedEvent.fixed _ _ _ Ready)) as Eq. subst how.
    eapply (child i D c BufferedOrigin.ordinary log p u j q v rest Cross Why Here site b xs m F thread d r);
      try eassumption.
    apply BufferedOrigin.generic_ask_fixed; [exact (BufferedEvent.fixed _ _ _ Ready)|exact Ask].
  - intros d inner bound receive Miss.
    exfalso. exact (LocalExclude.named raw locate relocate V providers i D j q _ p u c how d inner bound receive At Form Miss).
Qed.
End Image.
End PrivateRoots.

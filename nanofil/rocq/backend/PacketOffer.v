(** A remote adapter converts the packet before entering the function.
    The caller needs a receipt for the original arguments even when
    the callee receives different values. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine Steps.
From Backend Require Import SelectTerms Amd64File Gimso SelectRuntime SelectCrossEdge ImageViews
  ImageExtended Located.
From Backend Require DirectManifest NextChoice BufferedOrigin Joint LibraryOffer JointInvariant
  JointFamilies DirectGrants LocalRoot LiveReturn SelectBank SelectLocalSpace MarkRoute SelectIndirectLink
  SelectCrossProtect LinkedIR PacketNamed PointerCut LocalPush GenericMiss Receipt PointerDestination
  FromMiss.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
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
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide mark start first.
Theorem offer i D c how j q l site xs p u F d a cfg ys words fr :
  let A := files i in let w := active_world V i D in let B := files j in let m := lc_mem l in
  let k := address_of (addr A) (S p) in let child := BufferedOrigin.with_arguments a ys in
  PointerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
  call_arguments a = xs -> call_memory a = m ->
  indirect_call_conv (call_function a) (site_result site) (site_args site) xs = Some (Converted ys words) ->
  packet_frame (call_function a) (ys,xs) = Some fr ->
  JointInvariant.offer (extra:=extra) raw locate units relocate V providers start first i D j q how c p SelectIndirectLink.generic_line u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      Receipt.receipt (LinkedIR.E_link_roots extra L) w (env A) (env B) F d a k t site o z /\
      Joint.receipt (extra:=extra) raw V providers i D l site xs o z).
Proof.
  intros A w B m k child Cut Ask Args Mem Conv Bind log rest v Cross Line Why Entry Prefix.
  pose proof Gates as (Built & Place & Envs & Targets & Laws & Scan & Check & (Pass & Local & Routed & _ & NeedPtr) & _).
  pose proof Entry as (_ & _ & _ & Honest & _ & _ & _ & _ & Within & _).
  rewrite <- Args in Conv,Bind.
  destruct (PointerDestination.destination (extra:=extra) raw units V providers locate relocate library provide mark (JointFamilies.ptr arms) (JointFamilies.local arms) (JointFamilies.abort arms)
    Local (proj1 Pass) NeedPtr i p u j q D c how d a site cfg F ys Ask Honest (FromMiss.enough _ _ _ _ _ _ Conv)) as (Fixed & _).
  pose proof Ask as (_ & _ & _ & _ & _ & args & f & symbol & tag & thread & _ & _ & Ordinary & (g & block & tmp & Member & Block & At) & _ & _ & _ & _ & _ & _ & _ & _ &
    Route & Find & _ & _ & _ & _ & Raw & _ & _ & [Prov _] & Enter & _).
  assert (Edge : body_edge files L i j).
  { exists g,block,(site_name site),f. split; [exact Member|]. split; [exact Block|]. split; [|exact Route].
    exists (site_result site),(site_args site). right. right. now exists (Tmp tmp). }
  pose proof Prov as (_ & _ & Base & _ & Less & _).
  rewrite Args in Conv.
  destruct (PointerCut.live (extra:=extra) raw V providers i locate units relocate library provide mark start first D c _ l site xs Gates Entry Cut Ordinary)
    as (Globals & Clear & Saved).
  assert (Account : child_account files V L first extra j child (BufferedOrigin.packet ys xs)).
  { apply child_facts. split; [|change (PrivateHeap.registered extra (call_memory a)); rewrite Mem; destruct Saved; assumption].
    pose proof Entry as (_ & Parent & _ & _ & _ & _ & Frame & _).
    assert (Plain : entry_account files V L first j child BufferedOrigin.ordinary).
    {
    apply LocalRoot.entry.
    - pose proof (find_fn_in _ _ _ Find) as InB.
      change (In (IFunc f) (ge_module (env (files j)))) in InB.
      unfold child. rewrite Raw.
      unfold files,owner in InB. rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j)))))) in InB. exact InB.
    - destruct Enter as (_ & Low & Align & _ & Lim & TLS & _). rewrite Base in Lim,TLS.
      exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align).
    - change (globals files V (call_memory a)). now rewrite Mem.
    - intro Need. pose proof (later files L i j Edge Need) as Here.
      destruct Saved as [Bank _ Sources _]. destruct (Sources Here) as (_ & _ & Ids & Src & Forms & _).
      pose proof (proj1 (LocalPush.converted _ site _ _ _ _ _ Src Forms Conv)) as Clean.
      destruct Src as (_ & Aux & _). unfold child. cbn [BufferedOrigin.with_arguments call_memory call_arguments]. rewrite Mem. split.
      2: { split; [|exact Ids]. split; [exact (Ids j)|]. split; [exact Aux|].
        intros ptr InY. apply (proj1 (LocalPush.unmarked _ _ _)). exact (proj1 (Forall_forall _ _) Clean (Values.WPtr ptr) InY). }
      pose proof (Clear (MarkRoute.predecessor raw locate units relocate V providers library provide mark (JointFamilies.dyn arms) (JointFamilies.local arms) Routed (proj1 Pass) Scan Built i j Edge Need)) as Empty.
      change (SelectBank.spare (shared_world V) c (LiveReturn.waiting l) m) in Bank. rewrite Empty in Bank.
      destruct (PacketNamed.reserve_before (extra:=extra) raw locate units relocate V providers library provide mark start first Gates j Need) as [High Stable].
      pose proof (proj1 (proj2 Parent Here)) as Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) (call_memory c) (bound files first)) in Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) m (bound files first)).
      specialize (Bank High Stable _ _ (Z.le_refl _) (LocalRoot.positive files first)).
      destruct (local_space (shared_world V)) as [lo hi]. cbn [fst snd] in Bank.
      destruct (Bank Before) as (Pos & Mod & End & Fit & Free).
      split; [exact Pos|]. split; [exact Mod|]. split; [exact End|]. split; [exact Fit|].
      intros x Range base obj Found Life. destruct (Free x Range base obj Found Life) as [[]|Ok]. exact Ok. }
    split; [exact (proj1 Plain)|]. intro Need.
    destruct (proj2 Plain Need) as (Space & Src & Ids & _).
    split; [exact Space|]. split; [exact Src|]. split; [exact Ids|]. split; [exact (proj2 (proj2 Src))|].
    destruct Saved as [_ _ Sources _]. destruct (Sources (later files L i j Edge Need)) as (_ & _ & _ & (_ & _ & ArgsOK) & _).
    change (ImageExtended.words (call_memory a) xs). now rewrite Mem. }
  set (receive := fun t => exists o z, Receipt.receipt (LinkedIR.E_link_roots extra L) w (env A) (env B) F d a k t site o z).
  exists receive,j,d,child,(BufferedOrigin.packet ys xs). split.
  - eapply missed_call; [exact Why| |exact Account]. exists a,site,cfg,F,ys,words,fr.
    split; [exact Ask|]. rewrite Fixed,Args. split; [exact Conv|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite Args in Bind. now split.
  - intros t (o & z & ReceiptOK) _ Full _. split; [exact (Within t Full)|]. exists o,z. split; [exact ReceiptOK|].
    destruct ReceiptOK as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Accepted & Paid).
    rewrite Args,Mem in Accepted. rewrite Mem in Paid. exact (LiveReturn.pop (extra:=extra) raw V providers i D c l site xs o z Targets Saved Accepted Paid).
Qed.
End Image.
End PrivateRoots.

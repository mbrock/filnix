(** A remote adapter converts the packet before entering the function.
    The caller needs a receipt for the original arguments even when
    the callee receives different values. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine Steps.
From Backend Require Import SelectTerms Amd64File Gimso SelectRuntime SelectCrossEdge ImageViews
  ImageExtended Located.
From Backend Require ColdOffer ColdPointerPass PointerEdge Rows.
From Backend Require DirectManifest NextChoice BufferedOrigin Joint LibraryOffer JointInvariant
  JointFamilies DirectGrants LocalRoot LiveReturn SelectBank SelectLocalSpace MarkRoute SelectIndirectLink
  SelectCrossProtect LinkedIR PacketNamed PointerCut LocalPush GenericMiss Receipt LocalNested FunctionImage.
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

(** A fixed function binds the converted prefix. A variadic function
    keeps the original arguments. We account for both lists because
    the caller still owns the packet when the function returns. *)
Section Indexed.
Hypothesis Built : forall i, FunctionImage.built (files i).
Hypothesis Targets : LocalNested.targets files L.
Hypothesis Flat : forall i j, body_edge files L i j -> needs files L j ->
  forall f, In (IFunc f) (program (files i)) -> local_objects f = [].
Hypothesis Reserve : forall j, needs files L j -> 2^47 <= fst (local_space (shared_world V)) /\ stable (shared_world V).
Theorem offer_with {loader} evidence i D c how j q l site xs p u F d a cfg ys words fr :
  PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence ->
  PointerEdge.sent (extra:=extra) (loader:=loader) raw V providers i how c site xs (lc_mem l) ->
  let A := files i in let w := active_world V i D in let B := files j in let m := lc_mem l in
  let k := address_of (addr A) (S p) in let child := BufferedOrigin.with_arguments a (if variadic_func (call_function a) then xs else ys) in
  (JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
   is_free_name (site_name site) = false -> globals files V m /\
   ((forall f, In (IFunc f) (program A) -> local_objects f = []) -> LiveReturn.waiting l = []) /\
   LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs) ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
  call_arguments a = xs -> call_memory a = m ->
  indirect_call_conv (call_function a) (site_result site) (site_args site) xs = Some (Converted ys words) ->
  packet_frame (call_function a) (ys,xs) = Some fr ->
  PointerEdge.offer (extra:=extra) (loader:=loader) raw locate units relocate V providers start first evidence i D j q how c p SelectIndirectLink.generic_line u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      Receipt.receipt (Rows.effect loader extra L) w (env A) (env B) F d a k t site o z /\
      Joint.receipt (extra:=extra) raw V providers i D l site xs o z).
Proof.
  intros Reports Sent A w B m k child Cut Ask Args Mem Conv Bind log rest v Cross Line Why Entry Prefix.
  pose proof Entry as (_ & _ & _ & Honest & _ & _ & _ & _ & Within & _).
  pose proof Ask as (_ & _ & _ & _ & _ & args & f & symbol & tag & thread & _ & _ & Ordinary & (g & block & tmp & Member & Block & At) & _ & _ & _ & _ & _ & _ & _ & _ &
    Route & Find & _ & _ & _ & _ & Raw & _ & _ & [Prov _] & Enter & _).
  assert (Edge : body_edge files L i j).
  { exists g,block,(site_name site),f. split; [exact Member|]. split; [exact Block|]. split; [|exact Route].
    exists (site_result site),(site_args site). right. right. now exists (Tmp tmp). }
  pose proof Prov as (_ & _ & Base & _ & Less & _).
  destruct (Cut Entry Ordinary)
    as (Globals & Clear & Saved).
  assert (Both : needs files L j -> ImageExtended.words m ys /\ ImageExtended.words m xs).
  { intro Need. destruct Saved as [_ _ Sources _].
    destruct (Sources (later files L i j Edge Need)) as (_ & _ & _ & Src & Forms & _).
    split; [|exact (proj2 (proj2 Src))]. intros ptr InY.
    apply (proj1 (LocalPush.unmarked _ _ _)).
    exact (proj1 (Forall_forall _ _) (proj1 (LocalPush.converted _ site _ _ _ _ _ Src Forms Conv)) (Values.WPtr ptr) InY). }
  assert (Account : child_account files V L first extra j child (BufferedOrigin.packet ys xs)).
  { apply child_facts. split; [|change (PrivateHeap.registered extra (call_memory a)); rewrite Mem; destruct Saved; assumption].
    pose proof Entry as (_ & Parent & _ & _ & _ & _ & Frame & _).
    assert (Plain : entry_account files V L first j child BufferedOrigin.ordinary).
    {
    apply LocalRoot.entry.
    - pose proof (find_fn_in _ _ _ Find) as InB.
      change (In (IFunc f) (ge_module (env (files j)))) in InB.
      unfold child. rewrite Raw.
      rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j)))))) in InB. exact InB.
    - destruct Enter as (_ & Low & Align & _ & Lim & TLS & _). rewrite Base in Lim,TLS.
      exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align).
    - change (globals files V (call_memory a)). now rewrite Mem.
    - intro Need. pose proof (later files L i j Edge Need) as Here.
      destruct Saved as [Bank _ Sources _]. destruct (Sources Here) as (_ & _ & Ids & Src & Forms & _).
      destruct Src as (_ & Aux & _). unfold child. cbn [BufferedOrigin.with_arguments call_memory call_arguments]. rewrite Mem. split.
      2: { split; [|exact Ids]. split; [exact (Ids j)|]. split; [exact Aux|].
        destruct (variadic_func _); [exact (proj2 (Both Need))|exact (proj1 (Both Need))]. }
      pose proof (Clear (Flat i j Edge Need)) as Empty.
      change (SelectBank.spare (shared_world V) c (LiveReturn.waiting l) m) in Bank. rewrite Empty in Bank.
      destruct (Reserve j Need) as [High Stable].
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
    split; [exact Space|]. split; [exact Src|]. split; [exact Ids|].
    change (ImageExtended.words (call_memory a) ys /\ ImageExtended.words (call_memory a) xs). rewrite Mem. exact (Both Need). }
  set (receive := fun t => exists o z, Receipt.receipt (LinkedIR.E_link_roots extra L) w (env A) (env B) F d a k t site o z).
  exists receive,j,d,child,(BufferedOrigin.packet ys xs). split.
  - eapply missed_call; [exact Why| |exact Account]. exists a,site,cfg,F,ys,words,fr.
    split; [exact Ask|]. rewrite Args. split; [exact Conv|]. split; [reflexivity|]. split; [reflexivity|]. now split.
  - split.
    { destruct loader; [|exact I]. eapply ColdPointerPass.packet; [exact Ask|rewrite Mem; exact Sent|exact Conv]. }
    intros t Old Actual Full _. split; [exact (Within t Full)|].
    assert (Reply : exists o z, Receipt.receipt (Rows.effect loader extra L) w (env A) (env B) F d a k t site o z).
    { destruct loader; [|exact Old]. destruct Reports as [Envs Eq]. subst evidence.
      exact (ColdOffer.paid (extra:=extra) raw locate units relocate V providers start first
        i p u j q D c how d a site cfg F xs ys words receive t Envs Entry Ask Args Conv Actual Full). }
    destruct Reply as (o & z & ReceiptOK). exists o,z. split; [exact ReceiptOK|].
    destruct ReceiptOK as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Accepted & Paid).
    rewrite Args,Mem in Accepted. rewrite Mem in Paid.
    exact (LiveReturn.pop (extra:=extra) raw V providers i D c l site xs o z Targets Saved
      (conj (PointerEdge.erase loader extra L _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) Paid).
Qed.
Definition offer_by := @offer_with None.
End Indexed.

(** The existing caller uses the same receipt. Its checks supply the
    facts about the local reserve and the suspended caller. *)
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
  intros A w B m k child Cut Ask Args Mem Conv Bind.
  pose proof Gates as (Built & _ & _ & Targets & _ & Scan & _ & (Pass & _ & Routed & _) & _).
  intros log rest v Cross Line Why Entry Prefix.
  destruct (offer_by Built Targets
    (MarkRoute.predecessor raw locate units relocate V providers library provide mark (JointFamilies.dyn arms) (JointFamilies.local arms) Routed (proj1 Pass) Scan Built)
    (PacketNamed.reserve_before (extra:=extra) raw locate units relocate V providers library provide mark start first Gates)
    (PushPlan.actual (extra:=extra) raw V providers) i D c how j q l site xs p u F d a cfg ys words fr I I
    (fun H => PointerCut.live (extra:=extra) raw V providers i locate units relocate library provide mark start first D c how l site xs Gates H Cut)
    Ask Args Mem Conv Bind log rest v Cross Line Why Entry Prefix) as (r & who & z & b & h & Next & _ & Resume).
  exists r,who,z,b,h. now split.
Qed.
End Image.
End PrivateRoots.

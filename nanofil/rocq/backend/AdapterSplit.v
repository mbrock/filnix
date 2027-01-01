(** A variadic function can call another file while its [[fast-generic-convention|adapter]]
    waits for the result. The file check identifies the instruction
    family and the entry account supplies the runtime grant for that site. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require AdapterEntry Joint JointFamilies JointInvariant LinkedIR BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer
  RootKind RootCut SelectInv OpenLocated Ledger ProviderDelivery BufferEntry ImageLocalBindings DirectGetter Dispatch ImageLibraryLines
  ImageRedirect SelectFree PacketChoice LibraryMixed Redirect.
From Backend Require AdapterCases JointItems BufferedTarget Rows PacketShim JointPolicy SendCut PushPlan.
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
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let E := LinkedIR.E_link_roots extra (NextChoice.links files owner).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let mode evidence i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
  (JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first evidence i D) Linked (Services i).
Let checks := SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Let supply := Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.
Let choose := Joint.choose_route raw units V providers locate relocate library marks.
Let grant := Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks.
Let gates := JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first.
Section Rows.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Let sites := RootKind.support w md os a m.
Let rep := AdapterCases.either E w md os a ge m c.
Let run := run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) (cuts os md).
Let post := PacketShim.post os md c (AdapterCases.state E w md os a ge m c []).

(** The driver finishes return moves separately. Each instruction
    family therefore starts at the beginning of an emitted item. *)
Definition row_effect effect after (P:plan_item -> Prop) := forall x l p u inner,
  site os md x l p -> cuts os md p = true -> reaches m c p u -> item_start os md p ->
  RootCut.current w md os a ge true sites [] c inner l p u ->
  OpenLocated.open_reached effect md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> P x ->
  run_by m (OutsideStep:=effect) BufferEntry.owned (ProviderDelivery.result effect w ge) ge (layout_of md) (cuts os md) (after x) c false l p u.
Definition row_by := row_effect E.
Definition with_effect effect := row_effect effect (fun _ => AdapterCases.either effect w md os a ge m c).
Definition row := row_by (fun _ => rep).

(** A named call can reach a compiled function, a runtime thunk,
    a generic runtime entry or a registered redirect. The handler
    receives the same decision that the checker made for this item. *)
Definition named := BufferedTarget.named (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary os.

(** The first two handlers complete pending results. The third moves
    the IR past erased copies. The rest execute ordinary items. *)
Definition branches :=
  (forall d, AdapterCases.handles E w md os a ge m c [d] (fun _ _ => True)) /\
  AdapterCases.handles E w md os a ge m c [] (fun _ p => SelectInv.resume_suffix md os p) /\
  AdapterCases.silent E w md os a ge m c /\ row (fun x => Dispatch.handles md x = true) /\
  row (fun x => fam_return x = true /\ stays_on m (emitted x)) /\
  row (fun x => DirectGetter.accepts (provide i) os md x = true /\ DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (provide i)) /\
  row (fun x => fam_call_for true md x = true /\ forallb (ImageLocalBindings.local_line (code A)) (emitted x) = true) /\
  row (fun x => fam_free md x = true /\ resumes os md x = [] /\ free_at files locate units relocate i /\
    ge_free ge = Memory.free_res /\ SelectFree.free_links w (addr A) md ge) /\ row named.

(** The call's entry account supplies the loans for getters and named
    calls. The free rule turns its grant into the runtime links needed
    to release an object. *)
Lemma normal : checks -> supply -> row_by (fun x => post (JointFamilies.ptr arms i os x = true) rep)
  (fun x => JointFamilies.dyn arms i os x = true) -> JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks ->
  entry i D c BufferedOrigin.ordinary -> force_pieces (module_code_allocated md) = Some os -> branches ->
  forall l p u, reaches m c p u -> AdapterCases.at_cut E w md os a ge m c c l p u ->
    run (post (exists x, In x (items md) /\ JointFamilies.ptr arms i os x = true) rep) c false l p u.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & (Pass & _) & _ & _ & _ & FreeOp) Supply Dynamic Free
    (Called & _ & Source & _ & _ & _ & Frame & _) Built
    (Pending & Resume & _ & Plain & Return & Get & Call & Release & Named) l p u Prefix
    (_ & Cut & [(x & Site & Empty & inner & Now & Path & Bank)|(x & d & Site & inner & Now & Path & Bank)]).
  2: { apply PacketShim.lift. exact (Pending d x l p u inner Site Cut Prefix I Now Path Bank). }
  destruct (AdapterCases.position w md os a ge m c inner l p u Now) as [Start|Suffix];
    [|apply PacketShim.lift; exact (Resume x l p u inner Site Cut Prefix Suffix Now Path Bank)].
  destruct (Supply i D c _ Called Frame (proj1 Source)) as (Provide & _ & Grants).
  pose proof (Grants x (proj1 Site)) as Grant.
  destruct (JointItems.active_by raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built x (proj1 Site) Empty)
    as [Hit|[Step|[[Ret Stay]|[Getter|[Local|Other]]]]];
    [|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift].
  - eapply settle_by; [|exact (Dynamic x l p u inner Site Cut Prefix Start Now Path Bank Hit)].
    intros last j v _ [Done|[On Rest]].
    + exists last. split; [apply Relations.Relation_Operators.rt_refl|now left].
    + exists last. split; [apply Relations.Relation_Operators.rt_refl|]. right. split; [exists x; exact (conj (proj1 Site) On)|exact Rest].
  - exact (Plain x l p u inner Site Cut Prefix Start Now Path Bank Step).
  - exact (Return x l p u inner Site Cut Prefix Start Now Path Bank (conj Ret (ImageLibraryLines.plain m _ Stay))).
  - exact (Get x l p u inner Site Cut Prefix Start Now Path Bank (conj Getter Provide)).
  - exact (Call x l p u inner Site Cut Prefix Start Now Path Bank Local).
  - apply (BufferedTarget.split_named (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary os x _ (proj1 Site) Grant Other).
    + intros NoneLeft Route Ok. destruct (Free i D c _ x Route Grant) as [Away Links].
      exact (Release x l p u inner Site Cut Prefix Start Now Path Bank (conj Ok (conj NoneLeft (conj Away (conj (FreeOp i) Links))))).
    + exact (Named x l p u inner Site Cut Prefix Start Now Path Bank).
Qed.
End Rows.
Definition cases_by evidence := forall i D c (test:PacketRoot.adapter c = true) os, let A := files i in
  entry i D c BufferedOrigin.ordinary -> force_pieces (module_code_allocated (program A)) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode evidence i D BufferedOrigin.ordinary) ->
  branches i D c os a m.

(** The same handlers serve the first block and every later cut.
    The proof keeps the public call fixed across all those segments. *)
Theorem restart_by evidence : checks -> supply ->
  Rows.adapter_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services evidence (JointFamilies.dyn arms) ->
  JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks -> cases_by evidence ->
  AdapterEntry.restart_by (extra:=extra) (arms:=arms) raw locate units relocate V providers start first Linked Services evidence.
Proof.
  intros Gates Supply Dynamic Free All i D c test os A w md Entry Built a m Eq Policy sites.
  pose proof (All i D c test os Entry Built a m Eq Policy) as Rows.
  pose proof (proj1 (proj2 (proj2 Rows))) as Silent.
  exists (PacketShim.post os md c (AdapterCases.state E w md os a (env A) m c [])
    (exists x, In x (items md) /\ JointFamilies.ptr arms i os x = true) (AdapterCases.at_cut E w md os a (env A) m c)). split.
  - intros l p u Exec Body. destruct (AdapterCases.include E w md os a (env A) m c test Silent l p u Exec Body) as (next & Path & Ready).
    exists next. split; [exact Path|now left].
  - eapply PacketShim.again; [exact Built|exact (AdapterCases.settle E w md os a (env A) m c Silent)| |].
    + intros x l p u Site State. split; [reflexivity|]. split; [now exists x|now left].
    + exact (normal i D c os a m Gates Supply (Dynamic i D c test os Entry Built a m Eq Policy) Free Entry Built Rows).
Qed.
Definition cases := cases_by (PushPlan.actual (extra:=extra) raw V providers).
Theorem restart : gates -> Rows.adapter (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services (JointFamilies.dyn arms) -> JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks -> cases ->
  AdapterEntry.restart (extra:=extra) (arms:=arms) raw locate units relocate V providers start first Linked Services.
Proof.
  intro G. pose proof G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Supply & _).
  exact (restart_by (PushPlan.actual (extra:=extra) raw V providers)
    (SendCut.named_before raw V providers locate units relocate library provide marks start first
      (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ G)) Supply).
Qed.
End Image.
Print Assumptions restart.
End PrivateRoots.

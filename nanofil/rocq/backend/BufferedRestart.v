(** A private function can call a helper or another file while the public
    adapter waits for its result. We keep the caller’s binding across every
    cut and use the public exit contract when control leaves the adapter. *)
From Backend Require JointFamilies JointInvariant LinkedIR BufferedOrigin NextChoice DirectManifest
  LibraryOffer ImageLocalBindings JointItems ImageLibrary SelectRun Joint Rows SharedExit BufferEntry
  BufferedBase BufferedItems DirectGetter ImageRedirect PacketChoice LibraryMixed Redirect SelectFree
  OutsideCases ImageLibraryLines BufferedSettle BufferedSilent BufferedWide BufferedPointer PacketShim.
From Stdlib Require Import List String Bool ZArith Relations.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require Import Amd64ProcedureLoop.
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
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let E := LinkedIR.E_link_roots extra (NextChoice.links files owner).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let mode := JointInvariant.mode (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services.
Let choose := Joint.choose_route raw units V providers locate relocate library marks.
Let grant := Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks.
Section Body.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Let row := BufferedItems.row E w md os a ge m how c.
Definition named x := Joint.outside md x = true /\ resumes os md x = [] /\ grant i D c how x /\
  exists n sig d args, ImageRedirect.request x = Some (n,sig,d,args) /\
    ((choose i x = Joint.compiled /\ PacketChoice.route raw locate units relocate V providers library i x = true /\
      exists j, owner n = Some j /\ Joint.edges raw units V providers marks i n sig j = true) \/
     (choose i x = Joint.thunk /\ PacketChoice.route raw locate units relocate V providers library i x = true /\ owner n = None /\
      LibraryMixed.runtime raw V providers locate relocate library i n sig d args = true) \/
     (choose i x = Joint.generic /\ PacketChoice.route raw locate units relocate V providers library i x = true /\ owner n = None /\
      LibraryMixed.runtime raw V providers locate relocate library i n sig d args = false) \/
     (choose i x = Joint.redirect /\ PacketChoice.route raw locate units relocate V providers library i x = false /\
      Redirect.extra raw locate relocate V providers library i x = true)).
Definition branches :=
  row (fun x => DirectGetter.accepts (provide i) os md x = true /\
    DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (provide i)) /\
  row (fun x => fam_free md x = true /\ resumes os md x = [] /\ free_at files locate units relocate i /\
    ge_free ge = Memory.free_res /\ SelectFree.free_links w (addr A) md ge) /\ row named.
End Body.

(** The dynamic arm uses the image’s return contract directly. The other
    arms deliver the same result through the fixed adapter’s contract. *)
Definition external := forall i D c how os, let A := files i in
  entry i D c how -> BufferedOrigin.fixed_buffer c = true ->
  force_pieces (module_code_allocated (program A)) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode i D how) ->
  branches i D c how os a m.
Definition restart := forall i D c how os, let A := files i in let w := active_world V i D in let md := program A in
  entry i D c how -> BufferedOrigin.fixed_buffer c = true -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode i D how) ->
  exists rep, (forall l p u, cuts os md p = true -> BufferedBase.either w md os a how E (env A) m c c l p u ->
    exists next, lreachable (env A) (layout_of md) l next /\ rep c next p u) /\
  forall l p u, reaches m c p u -> rep c l p u -> run_by m (OutsideStep:=E) BufferEntry.owned
    (SharedExit.at_label (extra:=extra) raw V providers i D c) (env A) (layout_of md) (cuts os md) rep c false l p u.
Definition assembly := (forall i, built (files i)) ->
  Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  (forall i, ge_free (env (files i)) = Memory.free_res) ->
  JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks ->
  Rows.buffered (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services (JointFamilies.dyn arms) ->
  external -> restart.

(** The cut keeps the public call fixed. This lets the dynamic arm
    and the other instructions exchange exit contracts at that call
    without assuming that every nested call also uses a packet. *)
Theorem assemble : assembly.
Proof.
  intros Good Pass Supply FreeOp Free Dynamic External i D c how os A w md Entry Fixed Built a m Eq Policy.
  destruct (External i D c how os Entry Fixed Built a m Eq Policy) as (Get & Release & Named).
  pose proof Entry as (Called & _ & [Source Target] & Honest & _ & _ & Frame & _).
  pose proof (Supply i D c how Called Frame Source) as (Provide & _ & Grants).
  pose proof (Dynamic i D c how os Entry Fixed (conj Source (proj2 (Target Fixed))) Built a m Eq Policy) as DynamicRow.
  destruct (Good i) as (Valid & [Plain Keep] & (out & Build & Code & Unique) & _).
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [T _].
    unfold BufferedOrigin.buffered. now rewrite T,orb_true_r. }
  pose proof (linked_origins _ _ Honest) as Links.
  pose proof (BufferedSilent.silent how E w md os a (env A) m c Test Built) as Silent.
  assert (Same : SharedExit.at_label (extra:=extra) raw V providers i D c c = BufferedBase.result E w (env A) c).
  { unfold SharedExit.at_label,BufferedBase.result. cbv zeta. rewrite Fixed. reflexivity. }
  set (ready := PacketShim.post os md c (BufferedBase.state w md os a how E (env A) m c [])
    (exists x, In x (items md) /\ JointFamilies.ptr arms i os x = true) (BufferedSettle.at_cut E w md os a (env A) m c how)).
  pose proof (BufferedSettle.settle E w md os a (env A) m c how Silent) as Settle.
  exists ready. split.
  - intros l p u Cut State. destruct (Settle l p u Cut State) as (next & Path & At).
    exists next. split; [exact Path|now left].
  - intros l p u Prefix At. apply as_tree.
    eapply SelectRun.carry_path with (root:=l) (E:=E) (result:=BufferedBase.result E w (env A))
      (rep:=ready); [auto|auto|now rewrite Same| |apply rt_refl].
    apply as_tree. unfold ready in *. eapply PacketShim.again; [exact Built|exact Settle| | |exact Prefix|exact At].
    { intros x last j v Site State. split; [reflexivity|]. split; [now exists x|now left]. }
    clear l p u Prefix At. intros l p u Prefix
      (_ & Cut & [(x & Site & Active & inner & Now & Path & Bank)|(x & d & Site & inner & Now & Path & Bank)]).
    2: { apply PacketShim.lift. exact (BufferedPointer.pointer how E w md os a (env A) m c d Test Links x l p u inner Site Cut Prefix I Now Path Bank). }
    destruct (BufferedSettle.position w md os a (env A) m c how inner l p u Now) as [Start|Suffix].
    2: { apply PacketShim.lift. exact (BufferedWide.resume how E w md os a (env A) m c Test Links Built x l p u inner Site Cut Prefix Suffix Now Path Bank). }
    pose proof (Grants x (proj1 Site)) as Grant.
    destruct (JointItems.active_by raw units V providers locate relocate library provide marks (JointFamilies.dyn arms)
      (JointFamilies.local arms) Pass i os Built x (proj1 Site) Active) as [Hit|[Step|[[Ret Stay]|[Getter|[[Call Lines]|Other]]]]];
      [|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift].
    + specialize (DynamicRow x l p u inner Site Cut Prefix Start Now Path Bank Hit).
      apply as_tree in DynamicRow. apply as_tree.
      eapply SelectRun.carry_path with (root:=l); [| | |exact DynamicRow|apply rt_refl]; [auto| |now rewrite Same].
      intros last j v _ [Done|[On Rest]]; [now left|]. right. split; [exists x; exact (conj (proj1 Site) On)|exact Rest].
    + exact (BufferedItems.dispatch E w md os a (env A) m how c Honest Built Unique Test Valid Plain Keep
        x l p u inner Site Cut Prefix Start Now Path Bank Step).
    + exact (BufferedItems.exit E w md os a (env A) m how c Honest Built Unique Fixed
        x l p u inner Site Cut Prefix Start Now Path Bank (conj Ret (ImageLibraryLines.plain m _ Stay))).
    + exact (Get x l p u inner Site Cut Prefix Start Now Path Bank (conj Getter Provide)).
    + pose proof (JointItems.family raw units V providers locate relocate library provide marks (JointFamilies.dyn arms)
        (JointFamilies.local arms) Pass i os Built) as All.
      apply (BufferedItems.call E w md os a (env A) m how c Honest Built Unique Test All x l p u inner Site Cut Prefix Start Now Path Bank).
      split; [exact Call|]. intros line InLine v. apply forallb_forall with (x:=line) in Lines; [|exact InLine].
      destruct line as [| |op suf args|]; try discriminate. unfold ImageLocalBindings.local_line in Lines.
      destruct (String.eqb_spec op "call") as [->|Diff]; [|now apply ordinary_here].
      destruct suf, args as [|arg tail]; try discriminate.
      destruct arg; try discriminate. destruct e as [[z|name]|]; try discriminate.
      destruct tail; [|discriminate]. destruct (label_pc _ _) as [q|] eqn:Label; [|discriminate].
      rewrite andb_true_iff,Nat.ltb_lt,negb_true_iff in Lines. destruct Lines as [Range Strong].
      assert (No : ~ In (Dir (DWeak (LSym name))) (code A)).
      { intro Present. assert (Found : existsb (ImageLocalBindings.weak name) (code A) = true).
        { apply existsb_exists. exists (Dir (DWeak (LSym name))). split; [exact Present|apply String.eqb_refl]. }
        discriminate (eq_trans (eq_sym Found) Strong). }
      unfold stays. rewrite Policy. exact (ImageLibrary.direct_here files locate i units relocate name q v Linked
        (ImageLocalBindings.no_override files units i name No) (ImageLocalBindings.no_outside files locate units relocate i name No) Label Range).
    + apply (OutsideCases.split_route raw units V providers locate relocate library marks i os x _ Other).
      * intros Empty Route Ok. destruct (Free i D c how x Route Grant) as [Away Support].
        exact (Release x l p u inner Site Cut Prefix Start Now Path Bank (conj Ok (conj Empty (conj Away (conj (FreeOp i) Support))))).
      * intros n sig d args Empty Outside Request Cases. apply (Named x l p u inner Site Cut Prefix Start Now Path Bank).
        split; [exact Outside|]. split; [exact Empty|]. split; [exact Grant|]. now exists n,sig,d,args.
Qed.
End Image.

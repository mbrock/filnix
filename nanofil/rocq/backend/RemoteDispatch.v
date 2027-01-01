(** A converted function can call a fixed provider in another file.
    We check the instructions in this function and look up each
    provider at the call that needs it. Nested local frames have
    their own restart rule. *)
From Stdlib Require Import List Bool String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews SelectRouting
  Amd64Compiled Amd64Labels Amd64AuditCompiler SelectDriver Located SelectFamilies SelectInv.
From Backend Require BufferedStoreRetained BufferedBase BufferedOrigin ConvertedChild RemoteChild ConvertedInvoke
  ConvertedCut ConvertedDelivery BufferEntry MissEntry RemoteRows RemoteCursor RemoteWide RemoteExternal
  RootProvider DirectManifest NextChoice LinkedIR JointFamilies JointInvariant SharedExit RemoteActual
  SendCut FixedActivation LibraryOffer BufferedChildDirect AdapterRows Joint PacketRoot ImagePolicy SelectFastCall
  JointPolicy ColdRequest.

Section Image.
Context {extra : list Values.ptr} {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let linked := LinkedIR.E_link_roots extra (NextChoice.links files owner).
Variable root : id.
Variable first : function_call.
Variable arms : JointFamilies.tests count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let actual := RemoteActual.actual (extra:=extra) raw locate relocate V providers shared.
Hypothesis Image : SendCut.image_facts (extra:=extra) raw V providers locate units relocate root first.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Return : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers root first.
Hypothesis Initial : FixedActivation.admission (at_file V root) (files root) first.
Variable i : id.
Hypothesis Targets : BufferedChildDirect.targets raw V providers first i.
Variable D : footprint.
Variable c : function_call.
Variable ys : list Values.word.
Variable call : call_site.
Let how := BufferedOrigin.packet ys (call_arguments c).
Let A := files i.
Let md := program A.
Let ge := env A.
Let w := active_world V i D.
Hypothesis Entry : JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how.
Variable os : list (list (list line)).
Section Effect.
Variable E : OpenIR.effect.
Variable policy : forall j, footprint -> JointPolicy.policy raw locate relocate V providers j.
Let route := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
Definition external := forall K ro words rc, MissEntry.entry w md c K ro call ys words rc ->
  forall (a : addresses (rt A) (output_lines os)) (m : routing a),
  force_pieces (module_code_allocated md) = Some os ->
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of m = policy_of route ->
  forall x l p u, site os md x l p -> ConvertedCut.first E w md os a ge c ys c l p u ->
  RemoteExternal.accepts raw locate units relocate V providers i library x = true ->
  run_by m (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md)
    (cuts os md) (ConvertedCut.first E w md os a ge c ys) c false l p u.
Hypothesis ExternalRow : external.
Section Listing.
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Hypothesis Policy : policy_of m = policy_of route.

Definition accepts x := RemoteWide.accepts md (output_lines os) x ||
  RemoteExternal.accepts raw locate units relocate V providers i library x.

(** The listing supplies the local labels. An external call instead
    uses the shared return contract at the provider's public label. *)
Theorem select_by dst x b bs im ws res address outside K ro words rc :
  SelectDriver.context x = rc -> RootProvider.rows w md os a m ge c dst x b bs im ws res address outside ->
  BufferedStoreRetained.pointer w c -> MissEntry.entry w md c K ro call ys words rc ->
  forallb RemoteWide.entry (items md) = true -> RemoteRows.checked md (call_function c) accepts = true ->
  BufferedBase.support w md os a m c -> RemoteWide.remaining E w md os a m ge c ys call ->
  RemoteCursor.selected E w md (rt A) ge c ys call rc dst (output_lines os) a m.
Proof.
  intros C Rows Stable Ready Entries Check Support Other.
  pose proof Rows as (Honest & Program & Built & Unique & _ & _ & Out & _).
  pose proof (RemoteWide.image files locate units relocate i _ a m Linked
    (f_equal code Listing) ltac:(rewrite Policy; reflexivity)) as Local.
  refine (RemoteCursor.select_by E w md (rt A) ge c ys call rc dst os a m x b bs im ws res address outside
    (RemoteChild.settled E w md os a m ge c ys call) C Rows (fun _ _ _ H => or_introl H) _).
  refine (RemoteWide.restart_by E w md os a m ge c ys call K ro words rc Built Program Out Honest Stable Ready
    _ Unique Support Local Other).
  intros l p u Reach First. pose proof First as (_ & [y Site] & _ & _ & Name & _).
  pose proof Site as (X & Fn & _).
  pose proof (RemoteRows.current _ _ _ _ Check X (eq_trans (eq_sym Fn) Name)) as Ok.
  unfold accepts,RemoteWide.accepts in Ok. rewrite !orb_true_iff in Ok. destruct Ok as [[Simple|Wide]|External].
  - exact (ConvertedChild.inject E w md os a m ge c ys call _ (fun _ _ _ _ H => or_introl H) l p u
      (RemoteRows.simple_step E w md os (rt A) a m ge c ys call K ro words rc Built Program Out Honest Stable Ready Unique Support y l p u Reach First Site Simple)).
  - apply andb_true_iff in Wide as [Pair Lines]. apply andb_true_iff in Pair as [Call Width].
    apply ConvertedChild.local_call.
    refine (ConvertedInvoke.call E w md os a ge c ys m y call K ro words rc l p u Honest Built Unique Program Ready _ Call Width Site _ First).
    + intros idx f pl ctx act Hit Kind Fixed. pose proof (proj1 (forallb_forall _ _) Entries _ Hit) as Good.
      destruct Kind as [->| ->]; cbn [RemoteWide.entry fam_entry action fn lowered context] in Good; now rewrite Fixed in Good.
    + intros line InLine. apply Local. exact (proj1 (forallb_forall _ _) Lines _ InLine).
  - refine (ConvertedChild.inject E w md os a m ge c ys call (ConvertedCut.first E w md os a ge c ys)
      (fun _ _ _ _ H => or_introl (or_introl H)) l p u _).
    exact (ExternalRow K ro words rc Ready a m Built Listing Policy y l p u Site First External).
Qed.
End Listing.

(** The adapter check belongs to the public entry of this function.
    The caller supplies the helper sites for its physical packet. *)
Theorem rows_by {loader} (Good : built A)
  (Child : JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c how)
  dst x K ro words rc :
  force_pieces (module_code_allocated md) = Some os ->
  label_pc (code A) (call_label c) = Some dst -> PacketRoot.adapter c = true ->
  In x (items md) -> fn x = call_function c -> action x = SelectDriver.Entry ->
  SelectDriver.context x = rc -> Joint.adapter_ok raw V providers i os x = true ->
  MissEntry.entry w md c K ro call ys words rc ->
  ImagePolicy.selected_sites files locate relocate w i (BufferedOrigin.lender c) ->
  forallb RemoteWide.entry (items md) = true -> RemoteRows.checked md (call_function c) accepts = true ->
  (forall (a : addresses (rt A) (output_lines os)) (m : routing a),
    A = File md (output_lines os) (rt A) a ge (table A) -> policy_of m = policy_of route ->
    returns_outside a c /\ BufferedBase.support w md os a m c ->
    RemoteWide.remaining_with_stores E w md os a m ge c ys call) ->
  RemoteCursor.selected E w md (rt A) ge c ys call rc dst (code A) (addr A) route.
Proof.
  intros Built At Test X Fn Act C Ok Ready Helpers Entries Check Other.
  pose proof Child as (Called & _ & _ & Honest & Out & _ & _ & _ & _ & Link & _).
  destruct Good as (Valid & [Plain Reads] & (os' & Build & Code & Unique) & Env).
  assert (Same : Some os' = Some os) by exact (eq_trans (eq_sym Build) Built). injection Same as ->.
  pose proof (RemoteRows.borrow_with (extra:=extra) raw locate units relocate V providers
    Linked Services policy i D c how Test Helpers) as Sites.
  refine (RemoteRows.listing E A route c ys call rc dst os w _ Code Out Sites _ _).
  { unfold RemoteRows.supported,BufferedOrigin.lender,BufferedOrigin.buffered. rewrite Test.
    unfold RemoteRows.loans,ImageOrigin.lender in Sites. rewrite Test in Sites. exact Sites. }
  intros a m Eq Policy Outside Site Support. fold owner files A in Code,Unique,Link,At. rewrite Code in At,Unique.
  specialize (Link Test). rewrite Eq in Link.
  assert (Local : forall u target, line_at a (word_at u (get_reg Amd64Word.S64 RSI u)) = Some target -> stays m SelectFastCall.indirect_line u).
  { intros u target Hit. unfold stays. rewrite Policy. apply (AdapterRows.local_body files locate relocate i u target).
    fold A. rewrite Eq. exact Hit. }
  assert (Program : program_ok md ge) by exact (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))).
  destruct (AdapterRows.prepared_rows raw V providers i os md _ _ a m _ c _ dst x Code eq_refl Test Honest Program Built Unique At Outside Site X Fn Act Ok Link Local)
    as (b & bs & im & ws & res & address & Prepared).
  pose proof (RemoteWide.linked_stores_with files locate units relocate V _ root first i D c how Initial Called) as Stable.
  refine (select_by a m Eq Policy dst x b bs im ws res address _ K ro words rc C Prepared (proj2 Stable) Ready Entries Check Support _).
  exact (RemoteWide.stores E w md os a m ge c ys call K ro words rc Built Program Honest Stable
    (conj Outside Support) Ready Unique (Other a m Eq Policy (conj Outside Support))).
Qed.
End Effect.
Let ordinary := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first actual.
Local Lemma ordinary_row : external linked ordinary.
Proof.
  intros K ro words rc Ready a m Built Listing Policy.
  exact (RemoteExternal.row (extra:=extra) (arms:=arms) raw locate units relocate V providers i D c ys call
    library root first actual (fun _ _ _ _ _ _ H => H) Linked Services Image Targets Pop Return K ro words rc
    Entry Initial Ready os a m Built Listing Policy).
Qed.
Definition select := select_by linked ordinary ordinary_row.
Definition rows := rows_by linked ordinary ordinary_row (proj1 Image i) Entry.
End Image.

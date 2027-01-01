(** A function can call a variadic neighbour from its ordinary entry
    or while an adapter holds its arguments. The second case keeps the
    public caller's stack loan until the private body returns. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Amd64Memory Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Gimso SelectTerms SelectCrossEdge FunctionImage Amd64File Amd64AuditCompiler
  Amd64Compiled SelectRouting SelectDriver SelectFamilies SelectTrack SelectInv SelectRep.
From Backend Require ImageOutside SameFileVariadic ImageLibraryLines ImageLibrary SelectRuntime ImageViews
  SelectScope SelectRun Regs LinkedIR ImagePolicy ExitHistory ReturnCut Lift.
From Backend Require Import ImageViews SelectRuntime Regs Amd64Procedure SelectInvoke MarkCall.
From Backend Require LocalFixedRow LocalWords ColdRequest JointPolicy.
From Stdlib Require Import Relations.
From Backend Require Joint JointItems LibraryOffer Ownership JointInvariant DirectManifest NextChoice LocalRule LocalItem
  LocalBridge BufferedInvoke BufferedBase BufferedOrigin BufferEntry AdapterExit PacketRoot RootCut SharedExit Rows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Context {extra : list Values.ptr}.
Let arm := LocalRule.arm raw units relocate V providers.
Variable marks : id -> bool.
Local Abbreviation listing := (list (list (list line))).

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable root : id.
Variable first : function_call.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Local Abbreviation test := (id -> listing -> plan_item -> bool).
Variable pointer : test.
Variable dyn : test.
Hypothesis Gates : LocalRule.Gates_by raw locate units relocate V providers marks library provide dyn.
Hypothesis LoadWords : LocalWords.targets raw units relocate V providers arm /\ LocalWords.bodies raw units relocate V providers arm.
Let Words := proj2 (LocalWords.equivalent raw units relocate V providers arm) LoadWords.
Lemma family i os : let A := files i in let md := program A in
  force_pieces (module_code_allocated md) = Some os ->
  SelectScope.all_on (family_with true true) md (fun _ => true) = true.
Proof.
  exact (JointItems.family raw units V providers locate relocate library provide marks dyn arm (proj2 Gates) i os).
Qed.
(** A local call only tests whether the instruction leaves the file.
    The loader can change the requests that the image accepts without
    changing this test. *)
Section Policy.
Context {loader : option ColdRequest.snapshot}.
Let E := Rows.effect loader extra L.
Variable policy : forall i, footprint -> JointPolicy.policy raw locate relocate V providers i.
Lemma fixed_with : Rows.fixed_with (extra:=extra) (loader:=loader) pointer raw locate units relocate V providers root first Linked Services policy arm.
Proof.
  intros i D c os A md ge w Entry Ready Build a m Eq Policy x l pc u Site Cut Reach Track Hit.
  destruct Entry as (_ & _ & _ & Honest & _).
  pose proof (family i os Build) as Family. fold A md in Family.
  pose proof (LocalRule.loader raw units relocate V providers i os x Words Build (proj1 Site) Hit) as Load.
  unfold arm,LocalRule.arm in Hit. apply andb_true_iff in Hit as [Hit _]. apply andb_true_iff in Hit as [Call Pick].
  pose proof (proj1 Gates i) as Built.
  eapply settle_by; [|refine
    (LocalFixedRow.row (extra:=extra) files locate units relocate V L i D c E true (fun _ => true)
      Built Linked Honest Family os a m Build Eq (f_equal SelectRun.leaves Policy) x l pc u eq_refl _ _ Pick Load Site Cut Reach Track)].
  - intros last j v _ [Point Done]. exists last. exact (conj (rt_refl _ _ _) (conj Point (or_introl Done))).
  - destruct Built as (_ & [Plain Reads] & _). rewrite SelectScope.all_functions in Family.
    destruct (proj2 (SelectScope.whole (family_with true true) md) (conj Plain (conj Reads Family))) as (_ & _ & Closed & _).
    exact (SelectScope.outgoing_at _ _ _ Closed (proj1 Site) eq_refl).
  - unfold fam_variadic,thunk_family,thunk_for,thunk_with in Call. unfold thunk_with.
    destruct (action x); try discriminate.
    destruct (decode_named _) as [[[[j dst] [n s|n tag]] args]|]; try discriminate.
    destruct (nth_error _ _); try discriminate. destruct (local_objects _); [exact Call|discriminate].
Qed.
Lemma segment i D c how os : let A := files i in let md := program A in let ge := env A in let w := active_world V i D in
  honest w (rt A) -> BufferedOrigin.buffered c = true -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a ge (table A) ->
    SelectRun.leaves (policy_of m) = ImagePolicy.leaves files locate relocate i ->
    forall x l pc u inner, SelectDriver.site os md x l pc -> reaches m c pc u -> item_start os md pc ->
    BufferedInvoke.indexed (how:=how) w md os a ge inner E m c l pc u -> arm i os x = true ->
    run_by m (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge (layout_of md) (cuts os md)
      (rep os md (BufferedInvoke.indexed (how:=how) w md os a ge inner E m)) c false l pc u.
Proof.
  intros A md ge w Honest Test Build a m Listing Policy x l pc u inner Site Reach Start Inv Hit.
  pose proof (family i os Build) as Family.
  destruct Gates as [Built Pass]. fold owner files in Built,Pass.
  pose proof (LocalRule.loader raw units relocate V providers i os x Words Build (proj1 Site) Hit) as Load.
  unfold arm,LocalRule.arm in Hit. apply andb_true_iff in Hit as [Hit _]. apply andb_true_iff in Hit as [Call Pick].
  destruct (Built i) as (_ & _ & (_ & _ & _ & Unique) & _). fold A in Unique. rewrite Listing in Unique.
  refine (LocalItem.item (how:=how) w md os a ge m x c inner l pc u (BufferedBase.local E w ge) Honest Build Unique Family _ Call Site Start Test Reach Inv).
  intros ord eb off op idx dest name sig args g Act Decode Direct.
    destruct (SameFileVariadic.binding files locate units relocate V i D x Pick Load _ _ _ _ _ _ _ _ _ _ Act Decode Direct) as
      ((p & Label & Size & Local & Inside) & (q & Get & Last & Here & Getter) & Link).
    split; [fold A in Link; rewrite Listing in Link; exact Link|]. split.
    + apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
      exact (ImageLibrary.direct_here files locate i units relocate _ p v Linked Local Inside Label Size).
    + split.
      * intro v. unfold stays. rewrite Policy.
        pose proof (ImageLibrary.direct_here files locate i units relocate _ q v Linked Here Getter Get Last) as At.
        unfold ImagePolicy.leaves,foreign,destination,file_decode,local_call,outside_call in At |- *.
        cbn [helper_form ins0 plt sym] in At |- *. unfold A in Get. now rewrite Get in At |- *.
      * split; intros v dst At; unfold stays; rewrite Policy; unfold ImagePolicy.leaves,foreign,destination; fold A; rewrite Listing; cbn [code].
        -- assert (D0 : file_decode (output_lines os) SelectAdapterCall.generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
           rewrite D0. assert (Found : line_at (addr A) (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst) by (rewrite Listing; exact At).
           unfold FunctionImage.lookup. fold A. rewrite Found.
           destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
        -- assert (D0 : file_decode (output_lines os) SelectFastCall.indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
           rewrite D0. unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
           assert (Found : line_at (addr A) (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst) by (rewrite Listing; exact At).
           unfold FunctionImage.lookup. fold A. rewrite Found.
           destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
Qed.

Lemma buffered_with : Rows.buffered_with (extra:=extra) (loader:=loader) pointer raw locate units relocate V providers root first Linked Services policy arm.
Proof.
  intros i D c how os A Entry Fixed Ready Build a m Listing Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
  destruct Entry as (_ & _ & _ & Honest & _).
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  pose proof (segment i D c how os Honest Test Build a m Listing (f_equal SelectRun.leaves Policy) x l pc u inner Site Reach Start
    (conj Current (conj Path Ledger)) Hit) as Run.
  apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ c _ _ _ l false l pc u (fun _ _ _ _ _ h => h) _ _ Run (rt_refl _ _ _)).
  - intros last j v _ [At State]. left. split; [reflexivity|]. split; [exact At|]. left. now exists inner.
  - intros last why v o _ Done. destruct loader; [unfold BufferedBase.result; rewrite Fixed|unfold SharedExit.at_label; rewrite Fixed];
    unfold BufferedBase.checked,BufferedBase.result in Done; rewrite Fixed in Done; destruct why; try exact Done; now left.
Qed.
Lemma adapter_with : Rows.adapter_with (extra:=extra) (loader:=loader) pointer raw locate units relocate V providers root first Linked Services policy arm.
Proof.
  intros i D c Test os A md ge w Entry Build a m Listing Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
  destruct Entry as (_ & _ & _ & Honest & _).
  assert (Buffer : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  pose proof (RootCut.ready _ _ _ _ _ _ _ _ _ _ _ _ _ Current) as Initial.
  pose proof (LocalBridge.bridge w md os a ge m c Test Initial) as Bridge.
  pose proof (segment i D c BufferedOrigin.ordinary os Honest Buffer Build a m Listing (f_equal SelectRun.leaves Policy) x l pc u inner Site Reach Start
    (conj (proj1 (Bridge _ _ _ _) Current) (conj Path Ledger)) Hit) as Run.
  apply AdapterExit.provider. apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ _ _ _ _ c _ _ _ l false l pc u (fun _ _ _ _ _ h => h) _ _ Run (rt_refl _ _ _)).
  - intros last j v _ [At [Next Rest]]. left. split; [reflexivity|]. split; [exact At|]. left. exists inner. split; [now apply Bridge|exact Rest].
  - intros last why v o _ Done. unfold BufferedBase.checked,BufferedBase.result,BufferedOrigin.fixed_buffer in Done.
    rewrite Test,andb_false_r in Done. exact Done.
Qed.
End Policy.
Let prior := JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers root first.
Definition fixed_by evidence := fixed_with (loader:=None) (prior evidence).
Definition buffered_by evidence := buffered_with (loader:=None) (prior evidence).
Definition adapter_by evidence := adapter_with (loader:=None) (prior evidence).
Definition fixed := fixed_by (PushPlan.actual (extra:=extra) raw V providers).
Definition adapter := adapter_by (PushPlan.actual (extra:=extra) raw V providers).
Definition buffered := buffered_by (PushPlan.actual (extra:=extra) raw V providers).
Theorem handles : Rows.handles (extra:=extra) pointer raw locate units relocate V providers root first Linked Services arm.
Proof.
  exact (conj fixed (conj adapter buffered)).
Qed.
End Image.

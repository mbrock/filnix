(** A converted caller must leave room for the child even when all
    arguments fit in registers. A strong label keeps the call local,
    and the child returns to the same converted [[frame]]. *)
From Stdlib Require Import List Bool String ZArith Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage SelectRouting
  Amd64Compiled Amd64Labels Amd64AuditCompiler SelectDriver Located SelectFamilies SelectInv.
From Backend Require BufferedStoreRetained BufferedCallRow BufferedBase RemoteRows RootBridge SelectRun RemoteLoad RemoteForward BufferedPlain
  SelectAdjust SelectAddress BufferedPositionRows SelectForwardForm SelectStoreForm ImageViews FixedActivation BufferedOrigin
  ImageExtended NativeEntry SelectClearForm
  ConvertedLocal ConvertedChild ConvertedInvoke ConvertedReturn ConvertedResume ConvertedScalar ConvertedBranch ConvertedCut
  ConvertedDelivery BufferEntry MissEntry ImageLibraryLines ImageLocalBindings ImagePolicy RemoteCursor RootProvider RemoteChild.
Import ListNotations.

Definition entry x := match action x with
  | Entry | PrivateEntry => variadic_func (fn x) || fam_entry x
  | _ => true end.

Definition accepts md listing x := RemoteRows.simple_row x ||
  (fam_call_for true md x && BufferedCallRow.call_space md x && forallb (ImageLocalBindings.local_line listing) (emitted x)).

Definition checked md listing f := forallb entry (items md) && RemoteRows.checked md f (accepts md listing).

(** A branch finishes the incoming assignments before it returns to
    the driver. A block label therefore needs no separate restart.
    Other rows must pass the check for the instruction they execute. *)
Definition child_row x := RemoteChild.accepts x || ConvertedScalar.accepts x || fam_flight x || fam_copy x || SelectAdjust.fam_adjust x || SelectAddress.fam_address x ||
  match action x with BlockEntry _ _ => true | _ => false end ||
  match local_objects (fn x) with
  | [] => (RemoteLoad.accepts_by true x || RemoteForward.accepts x) || ConvertedBranch.accepts x || fam_entry x ||
      (fam_return x && ImageLibraryLines.ordinary (emitted x) &&
       match fn_ret (fn x) with RClass W => true | _ => false end)
  | _ => false end.

(** The initial file and the active file interpret payload bytes in
    the same way. The lock also agrees when both calls use the same
    thread pointer. *)
Lemma initial_scalar {count : nat} (V : @ImageViews.views count) start A first i D c :
  FixedActivation.admission (ImageViews.at_file V start) A first ->
  tls (call_machine c) = tls (call_machine first) ->
  BufferedStoreRetained.scalar (ImageViews.active_world V i D) c.
Proof.
  intros Initial TLS. unfold BufferedStoreRetained.scalar. rewrite TLS.
  unfold FixedActivation.admission in Initial. destruct (BufferedOrigin.fixed_buffer first).
  - exact (BufferedOrigin.scalar _ _ _ (proj1 (proj2 Initial))).
  - exact (SelectRuntime.payload_stable _ _ _ Initial).
Qed.

(** A call saves the current thread pointer with its caller. The entry
    protocol gives the child the same pointer, even when an adapter
    changes the arguments. A return restores the saved caller. *)
Lemma history_tls_with {count : nat} {extra loader} (files : Fin.t count -> file) locate units relocate V L start first
    log rest i caller D c how :
  ImageExtended.explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest i caller D c how ->
  tls (call_machine c) = tls (call_machine first) /\
  Forall (fun fh => tls (call_machine (parent (fst fh))) = tls (call_machine first)) rest.
Proof.
  induction 1; cbn zeta in *.
  1: split; [reflexivity|constructor].
  all: destruct IHexplains_with as [Now Saved].
  all: try solve [split; [exact Now|constructor; [exact Now|exact Saved]]].
  all: try solve [apply Forall_cons_iff in Saved as [Top Rest]; exact (conj Top Rest)].
  all: split; [|constructor; [exact Now|exact Saved]].
  - destruct H1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & TLS & _) & (_ & _ & Base & _) & _).
    now rewrite Base,Now in TLS.
  - destruct H0 as [(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & TLS & _) & (_ & _ & Base & _)) _].
    now rewrite Base,Now in TLS.
  - destruct H0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Base & _) & (_ & _ & _ & _ & _ & TLS & _) & _).
    now rewrite Base,Now in TLS.
  - destruct H0 as [i D origin how p u j q site b xs ys m F thread d A B w k child Route Ask].
    destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & [(_ & _ & Base & _) _] & _ & _ & (_ & _ & _ & _ & _ & _ & TLS & _)) & _).
    now rewrite Base,Now in TLS.
  - destruct H0 as (raw & site & cfg & F & ys & words & fr & Ask & _ & -> & _).
    destruct Ask as (_ & _ & _ & _ & _ & xs & g & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _) _] & (_ & _ & _ & _ & _ & TLS & _) & _).
    now rewrite Base,Now in TLS.
  - destruct H0 as [i p u j q D o how site b xs m F thread d name A B w k child _ _ Ask _
      |i p u j q D o how site b xs m F thread d A B w k child _ Ask _ _
      |i p u j q D o how site b xs m F thread d r A B w k child _ Ask _ _ _].
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & TLS & _) & [(_ & _ & Base & _) _] & _).
      now rewrite Base,Now in TLS.
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & TLS & _) & [(_ & _ & Base & _) _] & _).
      now rewrite Base,Now in TLS.
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _) _] & (_ & _ & _ & _ & _ & TLS & _) & _).
      now rewrite Base,Now in TLS.
Qed.

Definition history_tls {count extra} := @history_tls_with count extra None.
Lemma linked_stores_with {count : nat} {extra loader} (files : Fin.t count -> file) locate units relocate V L start first i D c how :
  FixedActivation.admission (ImageViews.at_file V start) (files start) first ->
  NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first i D c how ->
  BufferedStoreRetained.scalar (ImageViews.active_world V i D) c /\
  BufferedStoreRetained.pointer (ImageViews.active_world V i D) c.
Proof.
  intros Initial (log & rest & p & _ & _ & Why).
  pose proof (proj1 (history_tls_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Why)) as TLS.
  split; [exact (initial_scalar _ _ _ _ _ _ _ Initial TLS)|].
  unfold BufferedStoreRetained.pointer. rewrite TLS.
  unfold FixedActivation.admission in Initial. destruct (BufferedOrigin.fixed_buffer first).
  - exact (BufferedOrigin.pointer _ _ _ (proj1 (proj2 Initial))).
  - exact (SelectRuntime.pointer_stable _ _ _ Initial).
Qed.

Definition linked_stores {count extra} := @linked_stores_with count extra None.
Definition child_with_stores x := child_row x || (SelectClearForm.fam_variable x || SelectClearForm.fam_clear x) ||
  match local_objects (fn x) with
  | [] => SelectForwardForm.fam_forward x || SelectStoreForm.fam_store x
  | _ => false end.

Lemma image {count : nat} (files : Fin.t count -> file) locate units relocate i ls {rt} (a : addresses rt ls) (m : routing a) :
  image_linked files locate units relocate -> code (files i) = ls ->
  SelectRun.leaves (policy_of m) = ImagePolicy.leaves files locate relocate i ->
  forall line, ImageLocalBindings.local_line ls line = true -> forall u, stays m line u.
Proof.
  intros Linked Code Policy line Local u. unfold stays. rewrite Policy. rewrite <- Code in Local.
  destruct line; try discriminate. exact (ConvertedLocal.stays files locate units relocate i _ _ _ u Linked Local).
Qed.

Section Restart.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (m : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site).
Let result := ConvertedDelivery.returned E w ge call.
Let combined := ConvertedChild.combined E w md os a m ge c ys call.
Let run := run_by m (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) combined c.
Let settled := RemoteChild.settled E w md os a m ge c ys call.
Let active := run_by m (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) settled c.

(** The original rules and the local call both return to the same
    driver. The call leaves its own continuation in the child's frame. *)
Lemma first K ro words rc : force_pieces (module_code_allocated md) = Some os -> program_ok md ge -> returns_outside a c ->
  honest w rt -> BufferedStoreRetained.pointer w c -> MissEntry.entry w md c K ro call ys words rc ->
  checked md (output_lines os) (call_function c) = true -> unique_labels (output_lines os) = true ->
  BufferedBase.support w md os a m c ->
  (forall line, ImageLocalBindings.local_line (output_lines os) line = true -> forall u, stays m line u) ->
  forall l p u, reaches m c p u -> ConvertedCut.first E w md os a ge c ys c l p u -> run false l p u.
Proof.
  intros Built Program Out Honest Stable Ready Check Labels Support Local l p u Reach First.
  apply andb_true_iff in Check as [Entries Rows].
  pose proof First as (_ & [x Site] & _ & _ & Name & _). pose proof Site as (X & Fn & _).
  pose proof (RemoteRows.current _ _ _ _ Rows X (eq_trans (eq_sym Fn) Name)) as Ok.
  unfold accepts in Ok. apply orb_true_iff in Ok as [Simple|LocalCall].
  - refine (ConvertedChild.inject E w md os a m ge c ys call _ (fun _ _ _ _ H => or_introl H) l p u
      (RemoteRows.simple_step E w md os rt a m ge c ys call K ro words rc Built Program Out Honest Stable Ready Labels Support x l p u Reach First Site Simple)).
  - apply andb_true_iff in LocalCall as [Pair Lines]. apply andb_true_iff in Pair as [Call Space].
    apply ConvertedChild.local_call.
    refine (ConvertedInvoke.call E w md os a ge c ys m x call K ro words rc l p u Honest Built Labels Program Ready _ Call Space Site _ First).
    + intros i f pl ctx act Hit Kind Fixed. pose proof (proj1 (forallb_forall _ _) Entries _ Hit) as Good.
      destruct Kind as [->| ->]; cbn [entry fam_entry action fn lowered context] in Good; now rewrite Fixed in Good.
    + intros line InLine. apply Local. exact (proj1 (forallb_forall _ _) Lines _ InLine).
Qed.

(** Each child step must reestablish the cut, even when its execution
    calls another file. The rule makes no assumption about call depth
    in the linked image or the order in which files call one another. *)
Definition remaining := forall x l p u, site os md x l p -> reaches m c p u -> cuts os md p = true ->
  ConvertedInvoke.nested E w md os a ge c ys c l p u -> child_row x = false -> run false l p u.

Definition remaining_with_stores := forall x l p u, site os md x l p -> reaches m c p u -> cuts os md p = true ->
  ConvertedInvoke.nested E w md os a ge c ys c l p u -> child_with_stores x = false -> run false l p u.

(** The initial call supplies both write guarantees. A pointer store
    can also call the collector, so it uses the same helper contract
    as the original body. *)
Lemma stores K ro words rc : force_pieces (module_code_allocated md) = Some os -> program_ok md ge ->
  honest w rt -> BufferedStoreRetained.scalar w c /\ BufferedStoreRetained.pointer w c ->
  returns_outside a c /\ BufferedBase.support w md os a m c -> MissEntry.entry w md c K ro call ys words rc ->
  unique_labels (output_lines os) = true -> remaining_with_stores -> remaining.
Proof.
  intros Built Program Honest [Stable Pointer] Outside Ready Labels Other x l p u Site Reach Cut Child Row.
  destruct (child_with_stores x) eqn:Test; [|exact (Other x l p u Site Reach Cut Child Test)].
  unfold child_with_stores in Test. rewrite Row in Test. cbn [orb] in Test.
  apply orb_true_iff in Test as [Write|Test].
  { exact (ConvertedScalar.pointer_store E w md os a m ge c ys call _ _ _ _ x l p u Honest Program Ready Built Labels Outside Pointer Write Site Reach Child). }
  refine (ConvertedScalar.access E w md os a m ge c ys call _ _ _ _ x l p u Honest Program Ready Built Labels _ Site Child).
  right. destruct (local_objects (fn x)) in Test; [|discriminate].
  apply orb_true_iff in Test as [Forward|Store].
  - left. split; [exact Forward|now right].
  - now right.
Qed.

(** The caller chooses how to restart the original body. The nested
    frames and pending results still use the same return contract. *)
Theorem restart_by K ro words rc : force_pieces (module_code_allocated md) = Some os -> program_ok md ge -> returns_outside a c ->
  honest w rt -> BufferedStoreRetained.pointer w c -> MissEntry.entry w md c K ro call ys words rc ->
  (forall l p u, reaches m c p u -> ConvertedCut.first E w md os a ge c ys c l p u -> run false l p u) ->
  unique_labels (output_lines os) = true ->
  BufferedBase.support w md os a m c ->
  (forall line, ImageLocalBindings.local_line (output_lines os) line = true -> forall u, stays m line u) -> remaining ->
  forall l p u, reaches m c p u -> active (cuts os md p) l p u -> active false l p u.
Proof.
  intros Built Program Out Honest Stable Ready Start Labels Support Local Other l p u Reach Steps.
  destruct (cuts os md p) eqn:Cut; [|exact Steps]. apply as_tree in Steps. inversion Steps; subst.
  eapply settle_by with (before:=combined).
  { intros last j v _. exact (RemoteChild.settle E w md os a m ge c ys call Built Program (linked_origins _ _ Honest) K ro words rc Ready last j v). }
  match goal with H : settled _ _ _ _ |- _ => destruct H as [[First|Saved]|[([x [Site Active]] & Child)|Pending]] end.
  - exact (Start l p u Reach First).
  - exact (ConvertedChild.inject E w md os a m ge c ys call _ (fun _ _ _ _ H => or_introl H) l p u
      (RootBridge.promote E md os a m ge c result _ l p u Saved)).
  - pose proof (linked_origins _ _ Honest) as Origins.
    destruct (ConvertedBranch.accepts x) eqn:Branch.
    { exact (ConvertedBranch.branch E w md os a m ge c ys call K Built Labels Honest Program (conj Out Support) ro words rc x l p u
        Ready Site Branch Reach Child). }
    destruct (child_row x) eqn:Row.
    2: exact (Other x l p u Site Reach Cut Child Row).
    unfold child_row in Row. apply orb_true_iff in Row as [Simple|Body].
    { rewrite !orb_true_iff in Simple. destruct Simple as [[[[[[New|Integer]|Flight]|Copy]|Adjust]|Address]|Block].
      - unfold RemoteChild.accepts in New. rewrite Active in New.
        exact (ConvertedScalar.step E w md os a m ge c ys call _ _ _ _ _ x l p u Origins Program Ready
          (RemoteChild.shift w md os a m ge Built Program) New Site Cut Child).
      - exact (ConvertedScalar.integer E w md os a m ge c ys call _ _ _ _ x l p u Origins Program Ready Built Integer Site Cut Child).
      - exact (ConvertedScalar.step E w md os a m ge c ys call _ _ _ _ _ x l p u Origins Program Ready
          (BufferedPlain.flight w md os a ge m Built (proj1 Program)) Flight Site Cut Child).
      - exact (ConvertedScalar.step E w md os a m ge c ys call _ _ _ _ _ x l p u Origins Program Ready
          (BufferedPlain.copy w md os a ge m Built (proj1 Program)) Copy Site Cut Child).
      - exact (ConvertedScalar.step E w md os a m ge c ys call _ _ _ _ _ x l p u Origins Program Ready
          (BufferedPositionRows.adjustment_row w md os a ge m Built (proj1 Program)) Adjust Site Cut Child).
      - pose proof Program as (V & Plain & Reads & _).
        exact (ConvertedScalar.step E w md os a m ge c ys call _ _ _ _ _ x l p u Origins Program Ready
          (BufferedPositionRows.address_row w md os a ge m Built V Plain Reads) Address Site Cut Child).
      - destruct Site as (_ & _ & _ & Match). unfold matches in Match.
        destruct (action x); try discriminate.
        destruct Child as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & root & _ & Phase & _).
        destruct Phase as [inner fr st cs fuel pc v Fr _ _ _ _|l pc v (_ & _ & _ & Exec) _ _|l pc v rc' d _ _ Exec|].
        + unfold call_frame in Fr. destruct (_ <? _)%nat in Fr; [discriminate|]. destruct (fn_blocks _) in Fr; [discriminate|].
          injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
        + destruct (lf_at (lc_frame l)) as [|name [pred|]|] eqn:At; try contradiction. now elim (Exec name (Some pred)).
        + destruct (lf_at (lc_frame l)) as [|name [pred|]|] eqn:At; try contradiction. now elim (Exec name (Some pred)).
        + contradiction. }
    destruct (RemoteLoad.accepts_by true x || RemoteForward.accepts x) eqn:Load.
    { exact (ConvertedScalar.load E w md os a m ge c ys call _ _ _ _ x l p u Honest Program Ready Built Labels Load Site Child). }
    destruct (local_objects (fn x)) as [|obj rest] eqn:Objects in Body; [|discriminate].
    rewrite Branch in Body. cbn [orb] in Body. apply orb_true_iff in Body as [Enter|End].
    { refine (ConvertedChild.enter E w md os a m ge c ys call _ _ _ _ x l p u Honest Built Program Ready Enter Site _ Child).
      now rewrite (proj1 (proj2 Site)). }
    rewrite !andb_true_iff in End. destruct End as [[Ret Lines] Word].
    destruct (fn_ret (fn x)) as [k| | |] eqn:Width; try destruct k; try discriminate.
    exact (ConvertedReturn.leave E w md os a m ge c ys call _ _ _ _ x l p u Built Origins Program Ready Site Ret
      (ImageLibraryLines.plain m _ Lines) Width Objects Child).
  - exact (ConvertedResume.resume E w md os a m ge c ys call _ _ _ _ l p u (linked_origins _ _ Honest) Program Ready Pending).
Qed.

Theorem restart K ro words rc : force_pieces (module_code_allocated md) = Some os -> program_ok md ge -> returns_outside a c ->
  honest w rt -> BufferedStoreRetained.pointer w c -> MissEntry.entry w md c K ro call ys words rc ->
  checked md (output_lines os) (call_function c) = true -> unique_labels (output_lines os) = true ->
  BufferedBase.support w md os a m c ->
  (forall line, ImageLocalBindings.local_line (output_lines os) line = true -> forall u, stays m line u) -> remaining ->
  forall l p u, reaches m c p u -> active (cuts os md p) l p u -> active false l p u.
Proof.
  intros Built Program Out Honest Stable Ready Check Labels Support Local.
  exact (restart_by K ro words rc Built Program Out Honest Stable Ready
    (first K ro words rc Built Program Out Honest Stable Ready Check Labels Support Local) Labels Support Local).
Qed.

(** The adapter enters at an original cut. The same cursor can then
    restart at a child instruction or at the caller's result move. *)
Theorem select dst x b bs im ws res address outside K ro words rc :
  SelectDriver.context x = rc -> RootProvider.rows w md os a m ge c dst x b bs im ws res address outside ->
  BufferedStoreRetained.pointer w c -> MissEntry.entry w md c K ro call ys words rc ->
  checked md (output_lines os) (call_function c) = true ->
  BufferedBase.support w md os a m c ->
  (forall line, ImageLocalBindings.local_line (output_lines os) line = true -> forall u, stays m line u) -> remaining ->
  RemoteCursor.selected E w md rt ge c ys call rc dst (output_lines os) a m.
Proof.
  intros C Rows Stable Ready Check Support Local Other.
  pose proof Rows as (Honest & Program & Built & Unique & _ & _ & Out & _).
  refine (RemoteCursor.select_by E w md rt ge c ys call rc dst os a m x b bs im ws res address outside settled C Rows
    (fun _ _ _ H => or_introl H) _).
  exact (restart K ro words rc Built Program Out Honest Stable Ready Check Unique Support Local Other).
Qed.
End Restart.

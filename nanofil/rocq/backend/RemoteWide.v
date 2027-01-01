(** A converted caller must leave room for the child even when all
    arguments fit in registers. A strong label keeps the call local,
    and the child returns to the same converted [[frame]]. *)
From Stdlib Require Import List Bool String ZArith Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage SelectRouting SelectArith
  Amd64Compiled Amd64Labels Amd64AuditCompiler SelectDriver Located SelectFamilies SelectInv.
From Backend Require BufferedStoreRetained BufferedCallRow BufferedBase RemoteRows RootBridge SelectRun
  ConvertedLocal ConvertedChild ConvertedInvoke ConvertedReturn ConvertedResume ConvertedScalar ConvertedBranch ConvertedCut
  ConvertedDelivery BufferEntry MissEntry ImageLibraryLines ImageLocalBindings ImagePolicy RemoteCursor RootProvider.
Import ListNotations.

Definition entry x := match action x with
  | Entry | PrivateEntry => variadic_func (fn x) || fam_entry x
  | _ => true end.

Definition accepts md listing x := RemoteRows.simple_row x ||
  (fam_call_for true md x && BufferedCallRow.call_space md x && forallb (ImageLocalBindings.local_line listing) (emitted x)).

Definition checked md listing f := forallb entry (items md) && RemoteRows.checked md f (accepts md listing).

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
  ConvertedInvoke.nested E w md os a ge c ys c l p u -> fam_add x = false ->
  ~ (ConvertedBranch.accepts x = true /\ local_objects (fn x) = []) ->
  ~ (fam_entry x = true /\ local_objects (fn x) = []) ->
  ~ (fam_return x = true /\ ImageLibraryLines.ordinary (emitted x) = true /\ fn_ret (fn x) = RClass W /\ local_objects (fn x) = []) ->
  run false l p u.

Theorem restart K ro words rc : force_pieces (module_code_allocated md) = Some os -> program_ok md ge -> returns_outside a c ->
  honest w rt -> BufferedStoreRetained.pointer w c -> MissEntry.entry w md c K ro call ys words rc ->
  checked md (output_lines os) (call_function c) = true -> unique_labels (output_lines os) = true ->
  BufferedBase.support w md os a m c ->
  (forall line, ImageLocalBindings.local_line (output_lines os) line = true -> forall u, stays m line u) -> remaining ->
  forall l p u, reaches m c p u -> run (cuts os md p) l p u -> run false l p u.
Proof.
  intros Built Program Out Honest Stable Ready Check Labels Support Local Other l p u Reach Steps.
  destruct (cuts os md p) eqn:Cut; [|exact Steps]. apply as_tree in Steps. inversion Steps; subst.
  match goal with H : combined _ _ _ _ |- _ => destruct H as [[First|Saved]|[([x Site] & Child)|Pending]] end.
  - exact (first _ _ _ _ Built Program Out Honest Stable Ready Check Labels Support Local l p u Reach First).
  - exact (ConvertedChild.inject E w md os a m ge c ys call _ (fun _ _ _ _ H => or_introl H) l p u
      (RootBridge.promote E md os a m ge c result _ l p u Saved)).
  - pose proof (linked_origins _ _ Honest) as Origins.
    destruct (fam_add x) eqn:Add.
    { exact (ConvertedScalar.add E w md os a m ge c ys call _ _ _ _ x l p u Origins Program Ready Built Add Site Cut Child). }
    destruct (local_objects (fn x)) as [|obj rest] eqn:Objects.
    2: { apply (Other x l p u Site Reach Cut Child Add); [intros [_ Bad]|intros [_ Bad]|intros (_ & _ & _ & Bad)]; congruence. }
    destruct (ConvertedBranch.accepts x) eqn:Branch.
    { exact (ConvertedBranch.branch E w md os a m ge c ys call K Built Labels Honest Program (conj Out Support) ro words rc x l p u
        Ready Site Branch Objects Reach Child). }
    specialize (Other x l p u Site Reach Cut Child Add ltac:(intros [Bad _]; congruence)).
    destruct (fam_entry x) eqn:Enter.
    { refine (ConvertedChild.enter E w md os a m ge c ys call _ _ _ _ x l p u Honest Built Program Ready Enter Site _ Child).
      now rewrite (proj1 (proj2 Site)). }
    destruct (fam_return x && ImageLibraryLines.ordinary (emitted x)) eqn:End.
    2: { apply Other; [intros [Bad _]; congruence|]. intros [Ret [Lines _]]. now rewrite Ret,Lines in End. }
    apply andb_true_iff in End as [Ret Lines].
    assert (Dec : fn_ret (fn x) = RClass W \/ fn_ret (fn x) <> RClass W).
    { destruct (fn_ret (fn x)) as [k| | |]; try destruct k; auto; right; discriminate. }
    destruct Dec as [Width|Bad].
    2: { apply Other; [intros [H _]; congruence|]. intros (_ & _ & H & _). exact (Bad H). }
    exact (ConvertedReturn.leave E w md os a m ge c ys call _ _ _ _ x l p u Built Origins Program Ready Site Ret
      (ImageLibraryLines.plain m _ Lines) Width Objects Child).
  - exact (ConvertedResume.resume E w md os a m ge c ys call _ _ _ _ l p u (linked_origins _ _ Honest) Program Ready Pending).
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
  refine (RemoteCursor.select_by E w md rt ge c ys call rc dst os a m x b bs im ws res address outside combined C Rows
    (fun _ _ _ H => or_introl H) _).
  exact (restart K ro words rc Built Program Out Honest Stable Ready Check Unique Support Local Other).
Qed.
End Restart.

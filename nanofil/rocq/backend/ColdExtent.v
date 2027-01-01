(** A table [[getter]] calls the runtime on the stack of a function
    from another file. The provider already grants loans for its own
    functions. We compare their incoming stack arguments with the
    caller's to find which loans the runtime still has to grant. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Layout Amd64Machine Gimso SelectTerms SelectRep
  SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require SelectHomes SelectCrossStack BufferedOrigin StackWindow
  DirectManifest NextChoice DirectGrants ColdLoan ColdLockLoan ColdGetter
  ColdRequest ColdImage NativeEntry ImageEnvironment Frozen ColdScan
  ImageFold Ownership LinkedLoans.
Local Open Scope Z_scope.

(** If the runtime ignores the lender's function, any function in the
    provider will do. If it tracks the loan's extent, we need a function
    with at least as many incoming stack words as the caller. *)
Inductive basis := machine_only | stack_extent.

Section Loans.
Variable rule : basis.
Definition covers A caller := existsb (fun it => match it with
  | IFunc f => match rule with
      | machine_only => true
      | stack_extent => SelectHomes.stack_words caller <=? SelectHomes.stack_words f end
  | _ => false end) (program A).

(** A packet supplies its arguments in a buffer. Even a function with
    no stack arguments of its own can cover the packet's loan. *)
Lemma packet A c : BufferedOrigin.buffered c = true -> ColdLoan.defines A ->
  covers A (call_function (BufferedOrigin.lender c)) = true.
Proof.
  intros Buffered [f Member]. unfold covers,BufferedOrigin.lender. rewrite Buffered.
  apply existsb_exists. exists (IFunc f). split; [exact Member|].
  destruct rule; [reflexivity|].
  change ((0 <=? SelectHomes.stack_words f) = true). apply Z.leb_le.
  unfold SelectHomes.stack_words,typed_locations.
  match goal with |- context [bank_locations ?ks ?rs 0 0] =>
    pose proof (SelectCrossStack.bank_span ks rs 0 0) as Span;
    destruct (bank_locations ks rs 0 0) as [[ls hi] last] end.
  exact (proj1 Span).
Qed.

(** The machine fixes the stack limit, thread record and argument
    buffer. Only the upper end of the stack interval can change. *)
Lemma contained a d : call_machine a = call_machine d ->
  SelectHomes.stack_words (call_function d) <= SelectHomes.stack_words (call_function a) ->
  forall x, lent d x -> lent a x.
Proof.
  intros Same Words x. unfold lent. rewrite Same. unfold SelectHomes.stack_words in Words.
  intros [Stack|Other]; [left; lia|now right].
Qed.

(** The provider grants the loan with one of its own functions in
    place of the lender's. For the three helpers we ask the runtime
    to accept the original lender too. It can still check the label,
    arguments, memory and machine, since none of those change. *)
Definition with_function d f :=
  mkFunctionCall (call_label d) f (call_arguments d) (call_memory d) (call_machine d).
Definition transfer w := forall key f d v, In key ColdGetter.helpers ->
  let a := with_function d f in
  (rule = stack_extent -> forall x, lent d x -> lent a x) ->
  borrows w a key v -> borrows w d key v.

Section Image.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Let past := NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let tables := ColdLockLoan.tables raw locate relocate V providers T data hs s frames gs.

(** A file that defines only data has no grant to reuse. If the runtime
    tracks the extent, a separate loan also covers callers whose stack
    arguments exceed those of every function in the provider. *)
Definition missing := ColdLockLoan.lends raw locate relocate V providers first past
  (fun i c j p q u => tables i c j p q u /\ covers (files j) (call_function (BufferedOrigin.lender c)) = false)
  ColdGetter.helpers.

(** The loader can check all functions in a file that calls a table
    getter. This conservative test can fail for a function that never
    makes the call. The runtime then owes only the reached loans above. *)
Definition check := forallb (fun i => forallb (fun n =>
  if ColdScan.calls raw V providers i n then
    match ColdGetter.check files locate relocate V T data hs s frames gs i n with
    | Some (j,_,_,_,_) => forallb (fun it => match it with
        | IFunc f => covers (files j) f | _ => true end) (program (files i))
    | None => true end
  else true) (ColdScan.names raw V providers)) (Ownership.enumerate count).

(** The checked declaration puts the table in the scan. The source of
    the current call identifies the function even after a packet entry. *)
Theorem checked : check = true -> missing.
Proof.
  intros Scan i D c how j p q u r key v (_ & _ & Source & (n & g & a & its & Test & Line & _) & Short).
  exfalso. unfold check in Scan. apply forallb_forall with (x:=i) in Scan; [|apply Ownership.full].
  apply forallb_forall with (x:=n) in Scan.
  2: { apply in_flat_map. exists j. split; [apply Ownership.full|]. apply in_flat_map.
       eexists. split; [exact (proj1 (ColdScan.declared raw locate relocate V providers T data hs s frames gs i n j q g a its Test))|now left]. }
  assert (Call : ColdScan.calls raw V providers i n = true).
  { apply existsb_exists. exists (ColdScan.line n). split; [exact (nth_error_In _ _ Line)|].
    destruct (ImageFold.line_dec (ColdScan.line n) (ColdScan.line n)); [reflexivity|contradiction]. }
  fold files in Test. rewrite Call,Test in Scan.
  apply forallb_forall with (x:=IFunc (call_function c)) in Scan;
    [|exact (LinkedLoans.member _ _ _ _ Source)].
  change (covers (files j) (call_function c) = true) in Scan.
  destruct (BufferedOrigin.buffered c) eqn:Buffered.
  - unfold covers in Scan. apply existsb_exists in Scan as (it & Member & Cover).
    destruct it as [f| | |]; try discriminate.
    rewrite (packet (files j) c Buffered (ex_intro _ f Member)) in Short. discriminate.
  - unfold BufferedOrigin.lender in Short. rewrite Buffered,Scan in Short. discriminate.
Qed.

(** We apply the ordinary grant at the actual helper instruction with
    the caller's machine. The compiler rules out a local definition,
    and the link rules out a transfer to a different file. *)
Theorem lends : DirectGrants.guarded_grants files V first locate relocate ->
  (forall j, built (files j)) -> image_linked files locate units relocate -> direct_services files locate V ->
  (forall j, transfer (at_file V j)) ->
  (missing <-> ColdImage.lends (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs).
Proof.
  intros Grants Build Linked Services Transfer. split.
  - intros Rest i D c how j p q u r key v (Called & Frame & Source & Table) Name Ask d Sound Guard.
    destruct (covers (files j) (call_function d)) eqn:Cover.
    2: { apply (Rest i D c how j p q u r key v); [|assumption|assumption|assumption|assumption].
         exact (conj Called (conj Frame (conj Source (conj Table Cover)))). }
    unfold covers in Cover. apply existsb_exists in Cover as (it & Member & Words).
    destruct it as [f| | |]; try discriminate.
    destruct Ask as (log & _ & _ & Line). destruct Sound as ((m & Memory) & Site & Lock).
    destruct (ColdLockLoan.outside raw locate units relocate V providers key j r v
      (Build j) Linked (Services j) Name Line) as [Local Stay].
    pose (a := with_function d f).
    rewrite <- (StackWindow.machine_of_lender c) in Frame.
    destruct (Grants j a key v m Local Stay (ColdLockLoan.listed _ _ _ _ Name Line) Frame Member Memory
      (or_introl Site) Lock Guard) as [Valid Loan].
    split; [intros _; exact Valid|intros _].
    refine (Transfer j key f d v Name _ Loan).
    intro Extent. rewrite Extent in Words. apply Z.leb_le in Words. exact (contained a d eq_refl Words).
  - intros All i D c how j p q u r key v (Called & Frame & Source & Table & _).
    exact (All i D c how j p q u r key v (conj Called (conj Frame (conj Source Table)))).
Qed.
End Image.
End Loans.

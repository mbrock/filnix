(** A program can call an ordinary [[getter]] and later ask another
    file to relocate a table. The route check must recognize both
    calls. The library supplies the ordinary getter contract, while
    the loader supplies the table's initial contents and permissions.
    We keep one loader snapshot throughout the linked execution. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require ColdHandlers ColdPublic ColdCrossing ColdRequest ColdEntryHistory ColdLockLoan ColdGetter
  ColdAlternative Frozen ImageEnvironment DirectManifest NextChoice DirectGetter LibraryOffer
  Joint JointFamilies JointAdapter JointStart NativeEntry SendCut PointerPlan
  RemoteMiss FixedActivation BufferedOrigin LinkedStack DirectGrants StackWindow
  SelectReturn PacketRoot PrivateHeap.
Import ListNotations.

Section Image.
Context {extra : list Values.ptr} {count : nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Variable read : Z -> option Z.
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
Let plain := DirectGetter.provided files locate relocate V.
Let provide := ColdAlternative.provided files locate relocate V T data hs s frames gs.
Let ptr := JointFamilies.ptr arms.
Let w := at_file V start.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.

(** On a cache miss the provider's helpers borrow the requesting
    function's stack. The promise covers the two lock calls and the
    relocation call at the same reached table visit. *)
Definition lends := ColdLockLoan.lends raw locate relocate V providers first
  (NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first)
  (ColdLockLoan.tables raw locate relocate V providers T data hs s frames gs) ColdGetter.helpers.

(** At the entry label the machine has made no calls. We reuse the
    ordinary entry facts and explain the empty log with the snapshot
    that later visits will use. *)
Theorem safe :
  FixedActivation.admission w (files start) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  globals files V (call_memory first) -> PacketRoot.stack_space w (BufferedOrigin.lender first) ->
  PrivateHeap.registered extra (call_memory first) -> Joint.LocalRoot raw V providers start first ->
  ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s frames gs start BufferedOrigin.ordinary first ->
  SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  PointerPlan.named_only (JointFamilies.local arms) ->
  ColdHandlers.routes (extra:=extra) (arms:=arms) raw locate units relocate V providers start first T data hs s frames gs read Linked Services ->
  RemoteMiss.sites raw V providers locate marks read ptr ->
  LinkedStack.on_stack raw V providers start first ->
  (forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))) ->
  DirectGrants.guarded_grants files V first locate relocate -> lends ->
  Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first ->
  ColdCrossing.select (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs ptr Linked Services ->
  ColdPublic.memory_safe (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Proof.
  intros Admission Outside Globals Space Roots Reserve Tables Named Local Scan Sites Stack Keeps Grants Lend Supply Select.
  pose proof Named as (Good & Placed & _ & Targets & _).
  pose proof (ColdLockLoan.loans_with (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs
    Grants Good Linked Services loader Lend) as Loans.
  apply (ColdPublic.framed raw locate units relocate V providers start first).
  refine (ColdHandlers.safe (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks
    start first T data hs s frames gs Named Local read Linked Services Scan Admission Select Stack Sites Grants Supply
    Loans (fun ge n dst f Hit => proj2 (Targets ge n dst f Hit)) Keeps
    (StackWindow.physical_initial _ _ _ Admission) Outside _ Tables).
  intros p Label. assert (Returns : returns_outside (addr (files start)) first).
  { change (line_at (addr (files start)) (SelectReturn.caller_pc (call_machine first)) = None).
    destruct (line_at _ _) as [q|] eqn:At; [|reflexivity].
    destruct (proj2 Placed _ start q At) as [Hit|(j & r & Hit & _)]; rewrite Outside in Hit; discriminate. }
  pose proof (JointAdapter.initial (extra:=extra) raw locate units relocate V providers start first Reserve Admission Globals p Label) as Init.
  destruct (JointStart.enter (extra:=extra) raw locate units relocate V providers start first Admission
    (Stack start (registered_frame w) (fun x H => or_introl H)) Outside Returns Space Roots p Init) as [[_ Facts] _].
  split; [|exact Facts]. exists [],[],p. split; [now apply begin_at|]. split; [exact Label|apply start_at].
Qed.
End Image.

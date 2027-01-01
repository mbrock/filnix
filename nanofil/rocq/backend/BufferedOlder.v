(** The callee and the caller must agree on which return took place.
    The callee supplies one memory after releasing its local objects.
    We use that memory both to recover the saved [[root]] words and
    to advance the caller's IR. *)
From Backend Require BufferedAccess BufferedBase BufferedPins BufferedScan SelectRuntime SelectStubRoots.
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots SelectThunkExit
  SelectImportFrame SelectImport SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane.
Import ListNotations.
Local Open Scope Z_scope.
Lemma adapter_older_access w md c inner cs ls link v K ro arrays m' K' ro' arrays' (loan : Z -> Prop) :
  let s := call_machine c in let t := call_machine inner in
  let D := SelectStubRoots.snapshot md cs (link::ls) c inner (SelectRuntime.registered_frame w) loan K in
  BufferedAccess.ready w md c -> stack t <= stack s -> SelectRuntime.metadata_kept w s t ->
  holds (SelectRuntime.registered_frame w) w c (call_memory inner) t K ro arrays ->
  linked_prefix t (SelectRuntime.top s) (SelectRuntime.top t) (link::ls) ->
  holds D (SelectRuntime.rebind w D) inner m' v K' ro' arrays' ->
  holds (SelectRuntime.registered_frame w) w c m' v K' ro' arrays'.
Proof.
  intros s t D Ready Low Meta [Old _ _ Links Held _ Handles] [Eq [NZ Tail]] [Bytes Slots Space Survive Returned Rows ReturnedH].
  destruct (BufferedAccess.callers _ _ _ Ready) as (k0 & Roots).
  assert (Lift : forall i, SelectRuntime.frozen (SelectRuntime.private (SelectRuntime.registered_frame w)) s (Values.addr i) ->
    SelectRuntime.frozen (SelectRuntime.private D) t (Values.addr i)).
  { intros i Word. change (SelectRuntime.top t = link) in Eq. subst link.
    pose proof (proj2 (frozen_source _ _ _ _ _ (SelectRuntime.saved_origin t) _ i Roots Meta Links Old
      (surviving_chain _ _ _ _ _ Links NZ Tail) Word) eq_refl) as (p & o & L & j & Item).
    exists p,o. split; [exact L|]. exists j. destruct Item as [(I & Span & Read)|A]; [left|now right].
    split; [exact I|]. split; [intros x X; left; now apply Span|exact Read]. }
  constructor.
  - intros x X. destruct (Old x X) as [A B], (Bytes x (or_introl X)) as [C E].
    exact (conj (eq_trans C A) (eq_trans E B)).
  - intros p cap Root. exact (Slots p cap (or_introl Root)).
  - intros x X. exact (Space x (or_introl X)).
  - intros p o Frame. change (SelectRuntime.top t = link) in Eq. subst link.
    pose proof (surviving_chain _ _ _ (SelectRuntime.saved_origin t) _ Links NZ Tail p o Frame) as Seen.
    destruct (Survive _ _ Seen) as (A & B & After), (Links _ _ Frame) as (C & E & Before).
    split; [exact (eq_trans A C)|]. split; [exact (eq_trans B E)|]. intros q Q.
    destruct (proj2 (proj1 (proj1 (proj1 (SelectMap.import_map _ _ _ _) Roots))) _ _ Frame) as (_ & _ & _ & _ & _ & _ & List & _).
    destruct (Before q Q) as [W M], (After q (surviving_storage w s t p o q (stack t+8) Links Meta Frame List ltac:(lia) Q)) as [W' M'].
    exact (conj (eq_trans W' W) (eq_trans M' M)).
  - intros i Pin. apply Returned. split; [exact (Lift i (BufferedPins.frozen_at_access _ _ _ Ready i Pin))|exact (Held i Pin)].
  - intros b B. exact (Rows b (or_introl B)).
  - intros k i Pin. apply ReturnedH. split; [exact (Lift i (BufferedScan.frozen_handles_access _ _ _ Ready k i Pin))|exact (Handles k i Pin)].
Qed.

Definition adapter_older_holds w md c inner cs ls link v K ro arrays m' K' ro' arrays' loan ready :=
  adapter_older_access w md c inner cs ls link v K ro arrays m' K' ro' arrays' loan (BufferedAccess.ordinary _ _ _ ready).

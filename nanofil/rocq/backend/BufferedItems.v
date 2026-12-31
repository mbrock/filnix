(** Each instruction in a private body must preserve the public caller’s
    arguments and stack until the adapter returns. We use the same cut
    for ordinary instructions, local calls and both kinds of return. *)
From Backend Require Dispatch BufferedOrigin BufferEntry OpenLocated Ledger BufferedBase BufferedSegment
  BufferedRows BufferedArrivalSetup BufferedArrival BufferedBody BufferedUnreachable BufferedLoad
  BufferedPointerLoad BufferedStore BufferedCas BufferedNullLoad BufferedTouch BufferedSnapshotRow
  BufferedConsume BufferedJump BufferedBranch BufferedPhi BufferedLocalAccess BufferedClear
  SelectClearForm BufferedForward BufferedPolling BufferedAllocation BufferedDeclaration BufferedCallRow
  BufferedFixed SelectRun SelectScope.
From Stdlib Require Import List Bool Relations.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Amd64Labels Located LocatedAllocation Gimso SelectTerms SelectRuntime SelectDriver SelectRouting SelectFamilies.
Import ListNotations.
Section Body.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (m : routing a)
  (how : BufferedOrigin.binding) (c : function_call).
Let now_at := BufferedBase.current w md os a how ge (BufferedBase.support w md os a m) [] c.
Let either := BufferedBase.either w md os a how E ge m c.
Let run := run_by m (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge (layout_of md) (cuts os md) either c false.
Definition row (P : plan_item -> Prop) := forall x l p u inner,
  site os md x l p -> cuts os md p = true -> reaches m c p u -> item_start os md p ->
  now_at inner l p u -> OpenLocated.open_reached E md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) -> P x -> run l p u.
Let handles (test : plan_item -> bool) := row (fun x => test x = true).
Hypothesis Honest : honest w rt.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Test : BufferedOrigin.buffered c = true.

Lemma arrival fam : BufferedArrivalSetup.handler (OutsideStep:=E) (how:=how) w md os a ge m fam -> handles fam.
Proof.
  intros Step x l p u inner Site Cut _ _ Now Path Bank Ok. apply BufferedSegment.provider.
  refine (Step Honest Built x c inner _ l p u either Test Ok Site Cut Now Path Bank _).
  intros next j v At Current Reach Account. split; [reflexivity|]. split; [exact At|].
  left. exists inner. exact (conj Current (conj Reach Account)).
Qed.

(** The checker groups register operations with instructions that can
    call a helper. We use the shared register proof at each of its three
    positions in the list and discharge the other tests individually. *)
Lemma dispatch : validated md -> plain_module md -> no_dropped_reads md -> handles (Dispatch.handles md).
Proof.
  intros Valid Plain Keep.
  assert (Shared : Forall handles BufferedRows.shared).
  { apply Forall_forall. intros fam Member x l p u inner Site Cut _ _ Now Path Bank Ok.
    refine (BufferedRows.run E w md os a ge m _ how c inner _ either Honest Valid Plain Keep Built Unique Test
      _ x l p u _ Site Cut Now Path Bank).
    - intros next j v At Current Reach Account. split; [reflexivity|]. split; [exact At|]. left. now exists inner.
    - apply existsb_exists. now exists fam. }
  unfold BufferedRows.shared in Shared. rewrite !Forall_app in Shared. destruct Shared as (Words & Copies & Casts).
  assert (Rows : Forall handles Dispatch.plain).
  { constructor; [apply arrival; apply BufferedArrival.entry|].
    constructor; [apply arrival; apply BufferedBody.body|].
    refine (proj2 (Forall_app _ _ _) (conj Words (_ : Forall handles (skipn 22 Dispatch.plain)))).
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedUnreachable.row w md os a ge m Unique Built x c b l p u Test O S N)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedLoad.load w md os a ge m Unique Honest Built x c b l p u Test O S N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedPointerLoad.pointer_load w md os a ge m Unique Honest Built x c b l p u Test O S R N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedStore.store_run_by w md os a ge m Honest Valid Built Unique x c b l p u Test O S N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedCas.cas_run_by w md os a ge m Honest Valid Built Unique x c b l p u Test O S N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedNullLoad.null_load w md os a ge m Unique Built x c b l p u Test O S N)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedTouch.touch w md os a ge m Unique Honest Built x c b l p u Test O S N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedSnapshotRow.row w md os a ge m c Test Honest Built x l p u b S O N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedConsume.row w md os a ge m c Test Honest Built Unique x l p u b S R O N P B)|].
    refine (proj2 (Forall_app _ _ _) (conj Copies (_ : Forall handles (skipn 33 Dispatch.plain)))).
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedJump.row E w md os a ge m how c Built Unique Honest Test x l p u b S O N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedBranch.branch E w md os a ge m how c Built Unique Honest Test x l p u b S R O N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedPhi.row E w md os a ge m how c Built Unique Honest Test x l p u b S O N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedPhi.scheduled E w md os a ge m how c Built Unique Honest Test x l p u b S O N P B)|].
    refine (proj2 (Forall_app _ _ _) (conj Casts (_ : Forall handles (skipn 40 Dispatch.plain)))).
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedBranch.fused E w md os a ge m how c Built Unique Honest Test x l p u b S R O N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedBranch.pair E w md os a ge m how c Built Unique Honest Test x l p u b S R O N P B)|].
    constructor; [apply arrival; exact (BufferedLocalAccess.local_access w md os a ge m Unique)|].
    constructor; [intros x l p u b S K R A N P B O; refine (BufferedClear.row w md os a ge m c false (fun _ v => match v with Const _ => true | _ => false end) _ Test Honest Built Unique x l p u b S R O N P B); intros y [| |]; easy|].
    constructor; [intros x l p u b S K R A N P B O; refine (BufferedClear.row w md os a ge m c false (fun y v => match v with Tmp n => SelectClearForm.saved_source y n | _ => false end) _ Test Honest Built Unique x l p u b S R O N P B); intros y [| |]; easy|].
    constructor; [intros x l p u b S K R A N P B O; refine (BufferedClear.row w md os a ge m c true (fun y v => match v with Tmp n => SelectClearForm.saved_source y n | Const _ => true | _ => false end) _ Test Honest Built Unique x l p u b S R O N P B); intros y [| |]; easy|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedForward.forward_run_by w md os a ge m Honest Valid Built Unique x c b l p u Test O S N P B)|].
    constructor; [intros x l p u b S K R A N P B O; exact (BufferedPolling.row E w md os a ge m how c Built Unique Honest Test x l p u b S R O N P B)|].
    constructor. }
  intros x l p u b S K R A N P B O. unfold Dispatch.handles in O. rewrite !orb_true_iff in O.
  destruct O as [[O|O]|O].
  - exact (BufferedAllocation.run E w md os a ge m x c b l p u Honest Built Unique Test O S A R N P B).
  - exact (BufferedDeclaration.run E w md os a ge m Built (linked_origins _ _ Honest) x c b l p u Test O S R N P B).
  - apply existsb_exists in O as (fam & InFam & Ok). apply Forall_forall with (x:=fam) in Rows; [|exact InFam].
    exact (Rows x l p u b S K R A N P B Ok).
Qed.

Lemma call : SelectScope.all_on (family_with true false) md (fun _ => true) = true ->
  row (fun x => fam_call_for true md x = true /\ stays_on m (emitted x)).
Proof.
  intros All x l p u b Site Cut Reach Start Now Path Bank [Ok Stay].
  pose proof (BufferedCallRow.call_preserving (OutsideStep:=E) (how:=how) w md os a ge
    (result:=fun _ _ _ _ _ => False) ltac:(split; intros; contradiction) m Honest Built Unique All
    x c l p u b Test Ok Site Start (conj Now (conj Path Bank)) Stay) as Run.
  apply as_tree in Run. apply as_tree. eapply SelectRun.carry_path with (root:=l); [| | |exact Run|apply rt_refl].
  - auto.
  - intros last j v _ [At Facts]. split; [reflexivity|]. split; [exact At|]. left. now exists b.
  - contradiction.
Qed.

Lemma exit : BufferedOrigin.fixed_buffer c = true -> row (fun x => fam_return x = true /\ stays_on m (emitted x)).
Proof.
  intros Fixed x l p u inner Site _ _ Start Now Path Bank [Ok Stay].
  exact (BufferedFixed.handle E w md os a ge m c inner x l p u Fixed Built Unique (linked_origins _ _ Honest)
    Site Start (conj Now (conj Path Bank)) Ok Stay).
Qed.
End Body.

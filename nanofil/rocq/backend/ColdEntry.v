(** The loader gives the IR a table of pointers while the machine still
    holds zeros. Another file can call the [[getter]] after earlier calls
    have changed the heap. We follow the table from the first frame to
    each new body and save the caller's proof until it resumes. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Validate ExternalMachine.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64ProcedureLoop
  Located LocatedAllocation LocatedLive LocatedBindings OpenIR Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage ImageViews ImageExtended SelectDriver.
From Backend Require ColdCarry ColdTable ColdWalk ColdPermission ColdContents ColdPublication ColdExclusive
  ColdLinked ColdAddress Frozen FrozenCold PrivateHeap Marked LinkedRows DirectManifest NextChoice
  NativeEntry LiveCut BufferedOrigin PacketRun SelectImportLive SelectLiveness LocalNested.
Import ListNotations.
Local Open Scope Z_scope.

(** The first slot already distinguishes the two memories. The loader
    checks a live target address and requires a zero in the machine. *)
Theorem unpatched data hs s frames gs md resolve table n its p :
  let m := FrozenCold.logical data hs s (Some (p,map (FrozenCold.target resolve) its)) in
  FrozenCold.start data hs s frames gs md resolve table n its p = true ->
  ColdExclusive.check (map Frozen.region_of data) p (p + 8 * Z.of_nat (List.length its)) = true ->
  ~ ColdContents.preserves p m (Frozen.memory data hs s).
Proof.
  intros m Test Scan Keep. destruct its as [|x its].
  { unfold FrozenCold.start,FrozenCold.test_array in Test. rewrite !andb_true_iff in Test.
    destruct Test as [[Check _] _]. unfold GetterRelocProbe.checked in Check.
    rewrite !andb_true_iff in Check. destruct Check as [[[_ Bad] _] _]. discriminate. }
  destruct (ColdTable.carried _ _ _ _ _ _ _ _ _ _ _ _ Test Scan Keep O x eq_refl) as (_ & Value & _).
  destruct (FrozenCold.represented _ _ _ _ _ _ _ _ _ O x Test eq_refl) as (_ & Leaf & _ & _ & [_ Zero] & _).
  unfold FrozenCold.global_ok in Leaf. rewrite !andb_true_iff in Leaf.
  destruct Leaf as [[[[[[[Low _] _] _] _] _] _] _]. apply Z.leb_le in Low.
  change (read_at S64 (Frozen.byte_at s) (p + 8 * Z.of_nat O) = 0) in Zero.
  cbn [Frozen.memory m_bytes] in Value. lia.
Qed.

Section Image.
Context {count : nat} (extra : list ptr) (raw : Fin.t count -> file) (V : @views count)
  (providers : list (name * Fin.t count)).
Let owner_of := DirectManifest.owner providers.
Let files := NextChoice.image raw owner_of V.
Let L := NextChoice.links files owner_of.
Let ge i := env (files i).
Let md i := program (files i).
Let entry := ColdCarry.entry extra raw V providers.

(** The root can contain several relocated tables. Only the protected
    cells of this table must agree with its individual loader patch.
    The other shadow words must respect the table's read-only permission. *)
Theorem root i first data hs s frames gs body resolve table n its p :
  let m := FrozenCold.logical data hs s (Some (p,map (FrozenCold.target resolve) its)) in
  let t := call_memory first in
  built (files i) -> BufferedOrigin.source (at_file V i) (md i) first BufferedOrigin.ordinary ->
  PrivateHeap.registered extra t -> FrozenCold.start data hs s frames gs body resolve table n its p = true ->
  ColdTable.aliases data p (ge i) (call_arguments first) = true ->
  (forall src key dst f, L src key = Some (dst,f) -> ColdTable.aliases data p dst [] = true) ->
  m_regions t = m_regions m -> Marked.clean_aux (ColdPermission.mark p) t ->
  (forall x, ColdContents.cell m p x -> ColdContents.same m t x) ->
  In (IFunc (call_function first)) (md i) /\ entry i BufferedOrigin.ordinary first p m.
Proof.
  intros m t (Valid & _ & _ & Env) Source Roots Test Main Files Rows Aux Cells.
  pose proof (proj1 (environment_base _ _ _ Env)) as Module.
  destruct (LiveCut.inputs _ _ _ _ Valid Source) as (Member & Canon & Empty & Forms).
  split; [exact Member|].
  assert (Checked : valid (ge_module (ge i)) = Some true) by (unfold ge; now rewrite Module).
  assert (Here : In (IFunc (call_function first)) (ge_module (ge i))) by (unfold ge; now rewrite Module).
  assert (Later : Identity.persists m t) by (intros b r At; left; now rewrite Rows).
  assert (G : ColdWalk.catalog p L t).
  { apply (ColdWalk.later p L m t); [|exact Later]. split.
    - destruct (FrozenCold.retained_heap _ _ _ _ _ _ _ _ _ Test) as (_ & _ & Ok).
      destruct (ColdPublication.bounds _ _ _ Ok) as (_ & r & At & Kind & _). now exists r.
    - intros src key dst f Link. exact (proj1 (ColdTable.sources data hs s
        (Some (p,map (FrozenCold.target resolve) its)) p dst [] f (Files _ _ _ _ Link))). }
  split; [exact (ColdContents.write p m t Rows Cells)|]. split; [exact G|].
  intros fr fuel _ Frame.
  destruct (ColdTable.sources data hs s (Some (p,map (FrozenCold.target resolve) its)) p (ge i)
    (call_arguments first) (call_function first) Main) as (Globals & _ & Args).
  split.
  - split; [exact Canon|]. split.
    + split; [exact I|]. exact (entry_form _ _ (LiveCut.args_of BufferedOrigin.ordinary first) _ Checked Here Forms Frame).
    + split; [|exact (ColdPermission.private p _ _ Roots (proj1 G))].
      split; [|constructor]. split.
      * split; [intros q InG; exact (Marked.transport _ _ _ _ _ Later (Globals q InG))|].
        split; [exact Aux|intros q []].
      * split; [|constructor]. assert (Clean : Forall (Marked.clean (ColdPermission.mark p) t) (call_arguments first)).
        { apply Forall_forall. intros [a|q|a b] InX; [exact I| |exact I].
          exact (Marked.transport _ _ _ _ _ Later (Args q InX)). }
        exact (Marked.clean_packet _ _ _ _ _ _ Clean Clean Frame).
  - split; [split; [exact (ColdAddress.packet p _ _ (call_arguments first,call_arguments first) _ Checked Here Frame)|constructor]|].
    split; [|apply ColdContents.refl]. eapply (LinkedRows.enter_book t t [] (call_function first)
      (call_arguments first,call_arguments first) fr); [|exact Frame].
    apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)].
Qed.

(** A body push needs the original words, before the adapter converts
    them. The call instruction and the memory must come from the same
    point on the caller's framed path. *)
Definition sent i how c site xs m := exists l,
  ColdCarry.path extra raw V providers i how c l /\
  open_site (ge i) (config_of (layout_of (md i)) l) site /\
  map_option (arg_x (ge i) (fr_env (c_frame (config_of (layout_of (md i)) l)))) (site_args site) = Some xs /\
  lc_mem l = m.

(** The linker chooses the body. The adapter must construct exactly
    the frame that the child's binding describes, including the original
    packet when a variadic function takes a [[snapshot]]. *)
Definition handoff i how c j bound child := exists site xs ys cv,
  let f := call_function child in
  sent i how c site xs (call_memory child) /\
  L (ge i) (site_name site) = Some (ge j,f) /\
  indirect_call_conv f (site_result site) (site_args site) xs = Some (Converted ys cv) /\
  packet_frame f (ys,xs) = BufferedOrigin.entry_frame bound f (call_arguments child).

Hypothesis Good : forall i, built (files i).
Hypothesis Free : forall i, ge_free (ge i) = free_res.

(** Liveness identifies the words that the IR passed at this call.
    The linked path keeps earlier library returns framed as it carries
    the table to the child's memory. *)
Theorem child_entry p initial i how c j bound child :
  In (IFunc (call_function c)) (md i) -> entry i how c p initial ->
  handoff i how c j bound child ->
  In (IFunc (call_function child)) (md j) /\ entry j bound child p initial.
Proof.
  intros Member (Before & Catalog & Cursor)
    (site & xs & ys & cv & (l & (first & (fr & st & fuel & Neg & Frame & Load & ->) & Path) & Site & Args & Mem)
      & Link & Conv & Binding).
  destruct (Good i) as (Valid & [Plain Reads] & _ & Env).
  destruct (environment_base _ _ _ Env) as [Module Canon].
  assert (Checked : valid (ge_module (ge i)) = Some true) by (unfold ge; now rewrite Module).
  assert (Targets : ColdLinked.targets L).
  { intros src n dst f Hit. exact (proj2 (LocalNested.next_targets files owner_of Good Free _ _ _ _ Hit)). }
  assert (F : packet_frame (call_function c) (LiveCut.args_of how c) = Some fr) by (destruct how; exact Frame).
  destruct (PacketRun.packet_run (ColdLinked.framed extra L) _ Valid Plain Reads (ge i) _ _ _ _ _ _
    Module Member F Load l Path) as (ir & Run & Inv & _).
  pose proof (ColdWalk.path p extra L _ (ge i) _ _ _ Checked (Free i) Canon
    (ColdLinked.returns extra L p Targets) Catalog Run (Cursor fr fuel Neg Frame)) as End.
  assert (Input : ColdWalk.input p extra L (ge i) site xs (c_mem ir)).
  { apply (ColdWalk.arguments p extra L _ _ _ _ _ Checked Catalog End
      (SelectImportLive.source_site _ _ _ _ _ Valid Plain Reads Inv Site)).
    destruct (site_instruction _ _ _ Site) as (_ & op & At & Kind).
    destruct Inv as [f e store ls why pt cs ds m ticks D M Stack R Cov Agree].
    cbn [config_of frame_of c_frame fr_at lc_frame lf_at] in At. subst pt.
    pose proof (SelectLiveness.needed_layout _ Valid Plain Reads) as Layout. rewrite <- Args.
    destruct Kind as [->|[q ->]].
    - apply (LocatedLive.arguments _ _ _ (Global (site_name site))).
      intros n U. apply Agree. split; [exact (operands _ _ _ _ Valid M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)].
    - apply (LocatedLive.arguments _ _ _ (Tmp q)).
      intros n U. apply Agree. split; [exact (operands _ _ _ _ Valid M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)]. }
  assert (Same : c_mem ir = call_memory child) by (destruct Inv; exact Mem).
  destruct End as (_ & _ & _ & Keep). rewrite Same in Input,Keep.
  split.
  - unfold md. rewrite <- (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j)))))).
    exact (proj1 (proj2 (Targets _ _ _ _ Link))).
  - split; [exact (ColdContents.compose _ _ _ _ Before Keep)|]. split; [exact (proj1 (proj2 (proj2 Input)))|].
    intros next z _ Init. rewrite <- Binding in Init.
    exact (proj1 (ColdLinked.enter extra L p _ _ _ _ _ _ _ _ next z Targets Link Input Conv Init)).
Qed.

Section History.
Context {loader : option ColdRequest.snapshot}.
Variable locate : Z -> option (Fin.t count * nat).
Variable units : Fin.t count -> nat.
Variable relocate : Fin.t count -> string -> option Z.
Variable start : Fin.t count.
Variable first : function_call.
Let why := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let run := reaches files locate relocate start first.

(** A body can have several explanations at the same instruction.
    Each new binding needs a framed call from the parent saved on that
    push. A visit that keeps the parent's binding needs no such call. *)
Definition pushes := forall log i pc u op suf args h j q v rest D c how receive d child bound,
  run log i pc u -> nth_error (code (files i)) pc = Some (Ins op suf args) ->
  step files locate relocate i pc h (Ins op suf args) u = Some (next j q (Some (into i pc u j q)),v) ->
  why log rest i i D c how ->
  why (into i pc u j q::log) ((Suspend i (S pc) D c receive,how)::rest) j j d child bound ->
  (j = i /\ child = c /\ bound = how) \/ handoff i how c j bound child.

Variables (p : Z) (initial : Memory.mem).
Let held i c how := In (IFunc (call_function c)) (md i) /\ entry i how c p initial.

(** The machine log records crossings but omits steps within a file.
    Induction on the executed steps lets us ask for a handoff only
    at an instruction the machine actually executed. *)
Theorem history : held start first BufferedOrigin.ordinary -> pushes ->
  forall log j pc u, run log j pc u -> forall rest i D c how, why log rest j i D c how ->
  held i c how /\ Forall (fun pair => held (owner (fst pair)) (parent (fst pair)) (snd pair)) rest.
Proof.
  intros Root Push log j pc u Run. induction Run as
    [pc Label|log i pc u name Run IH Label|log i pc u op suf args h j q change v Run IH At Step].
  - intros rest i D c how Why. inversion Why; subst. split; [exact Root|constructor].
  - exact IH.
  - destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ Step) as [[-> ->]|[-> | ->]]; [exact IH| |].
    + intros rest who d child bound Why. inversion Why; subst.
      all: match goal with Parent : @explains_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (IH _ _ _ _ _ Parent) as [Here Tail] end.
      all: split; [|constructor; [exact Here|exact Tail]]; try exact Here.
      all: match goal with Parent : @explains_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (Push _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run At Step Parent Why)
          as [(Eq & Call & Mode)|Pass] end.
      all: first [rewrite Eq,Call,Mode; exact Here | exact (child_entry _ _ _ _ _ _ _ _ (proj1 Here) (proj2 Here) Pass)].
    + intros rest who d child bound Why. inversion Why; subst.
      match goal with Parent : @explains_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (IH _ _ _ _ _ Parent) as [_ Tail] end.
      now apply Forall_cons_iff in Tail.
Qed.

(** A later call may follow any number of returns from a relocated
    getter. Its explanation still refers to the same loader snapshot. *)
Theorem reached i D c how : held start first BufferedOrigin.ordinary -> pushes ->
  NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first i D c how ->
  entry i how c p initial.
Proof.
  intros Root Push (log & rest & pc & Run & _ & Why).
  exact (proj2 (proj1 (history Root Push _ _ _ _ Run _ _ _ _ _ Why))).
Qed.
End History.
End Image.

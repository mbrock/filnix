(** A packet caller need not satisfy the fixed calling convention.
    Its preserved [[origin]] tables and the loader's checked inventory
    suffice to install the provider's view of the same machine.
    No top-level theorem uses this provider proof yet. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Abi EmitData Layout Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  Amd64Word Amd64Memory Amd64NativeHeap Amd64AuditWorld Amd64AuditInterface SelectHeap SelectFootprint
  SelectStack SelectRebind SelectRuntime SelectRetained SelectContext SelectAdmission SelectMap SelectMapKeep Amd64Checks
  SelectCrossHeap SelectCrossStack SelectCrossMap SelectRebase SelectLocalSpace
  Regs SelectPacket SelectWire SelectImportPacket SelectFramedSafety.
From Backend Require Import SelectCrossEntry ImageViews ViewTransport PacketTransfer SelectIndirectLink.
From Backend Require SelectImport BufferEntry BufferBody BufferedOrigin DirectInventory.
From Backend Require Import MissScan MissHeap BackingStep.
Local Open Scope Z_scope.

Section Views.
Context {count:nat} (V : @views count) (D E : footprint) (i j : Fin.t count).
Let src := active_world V i D.
Let dst := active_world V j E.

(** The child inherits the root's stack limit and metadata. These facts
    justify its own loader checks and those of any later child. *)
Lemma body md m o how F c args root :
  BufferedOrigin.provenance src m o how F c -> entered_generic F src c args ->
  DirectInventory.check dst md (call_machine root) = true -> DirectInventory.anchor src root o ->
  local_requirements dst md c -> BufferEntry.label (call_function c) = Some (call_label c) ->
  BackingStep.stack_backed c -> heap_at V E j c F ->
  DirectInventory.anchor dst root c /\ BufferBody.body dst md c /\ preservation dst md c.
Proof.
  intros (_ & Source & Base & _ & _) Start Checked [Lim Agree] Locals Label (_ & _ & Map)
    (_ & Roots & _ & _ & _ & Reg).
  pose proof (preserve _ _ _ _ Source) as Prev.
  destruct (entry_origins _ _ _ Prev) as [_ [Listed Outer]].
  pose proof (received V D E i j _ _ _ Start) as Entry.
  pose proof Start as (_ & _ & _ & _ & Limit & TLS & _ & State & Free & _ & _ & _ & Bytes & Fit & Empty & Inline & _).
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Limit,TLS.
  assert (Transfer : forall x, metadata dst x -> metadata src x) by exact (ViewTransport.meta V D j i).
  assert (Anchor : DirectInventory.anchor dst root c).
  { split; [congruence|]. intros x X. specialize (Agree x (Transfer x X)). specialize (Meta x (Transfer x X)).
    destruct Agree,Meta. split; congruence. }
  split; [exact Anchor|].
  assert (Static : static_link dst md (call_machine c) (limit (call_machine c))).
  { apply (DirectInventory.static dst md root c Checked Anchor).
      intros p info L. pose proof (ViewTransport.origin V D j i p info L) as Old.
      destruct (Listed p info Old) as [NZ Read]. split; [exact NZ|]. rewrite <- Read at 1.
      unfold word_at. apply read_at_agree. intros k K. change (0 <= k < 8) in K.
      apply Meta. right. left. exists p,info. split; [exact Old|lia]. }
  assert (Sub : forall x, reserved (call_machine c) x -> reserved (call_machine o) x).
  { rewrite <- Base. exact (subreserved _ _ _ Entry). }
  assert (Origins : origin_tables dst md (call_machine c)).
  { split; [exact (records _ _ _ _ Static)|]. split; [exact (listed_records _ _ _ _ Static)|].
    intros x X. destruct (Outer x (Transfer x X)) as [M Away]. split.
    - now rewrite (proj2 (Meta x (Transfer x X))).
    - intro R. exact (Away (Sub x R)). }
  assert (Caches : forall n g flag, data_cache dst n = Some (g,flag) -> forall x,
    address g <= x < address g + 16 -> ~ reserved (call_machine c) x).
  { intros n g flag Row x X R. destruct (row V D j i n _ Row) as [k Old].
    exact (entry_cache _ _ _ Prev k g flag Old x X (Sub x R)). }
  pose proof (BufferEntry.buffer_loan c Label) as Loan.
  split.
  - constructor.
    + exact (history _ _ _ _ _ _ _ State).
    + exact Bytes.
    + exact (conj Fit Empty).
    + exact Free.
    + intros n b x Pin X L. apply (proj2 (Outer x (or_intror (or_intror (or_introl (ex_intro _ n (ex_intro _ b (conj Pin X)))))))).
      exact (Sub x (proj1 (Loan x) L)).
    + split.
      * intros n lk al items l flags Item Flag. destruct (definitions _ _ _ _ Static _ _ _ _ _ _ Item Flag) as [g G].
        exists g. split; [exact G|exact (DirectInventory.own dst md root Checked _ _ _ _ Item)].
      * intros n g flag R x X. rewrite Loan. split; exact (Caches n g flag R x X).
    + exact Origins.
    + eexists _,_. exact Reg.
    + exact Locals.
    + exact Inline.
    + intros x X. apply Map. now left.
  - constructor.
    + eexists. exact Roots.
    + exact (proj1 (proj2 Reg)).
    + intros x X R. exact (proj1 (proj1 Reg x X) (proj2 (Loan x) R)).
    + exact Origins.
    + exact Caches.
    + intros v t mem Hist Change. pose proof (private_inside _ _ _ _ _ Entry Change) as Inside.
      change (private_change (outer F) v t) in Inside. rewrite Base in Inside. rewrite TLS.
      exact (entry_stable _ _ _ Prev v t mem Hist Inside).
Qed.
End Views.
